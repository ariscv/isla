use std::sync::Arc;

use ahash::AHashMap;

use super::guards::{GuardChainId, GuardChains, GuardId};
use super::Entry;
use crate::bitvector::BV;
use crate::executor::program_control::stopping;
use crate::ir::{Name, Val};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct CallKeyId(u32);

struct WriteRecord {
    serial: u64,
    key_id: CallKeyId,
    guard_chain: GuardChainId,
}

struct CallKeyBucket<B> {
    hash: u64,
    function: Name,
    args: Vec<Val<B>>,
    root: TrieNode<B>,
}

pub(super) struct CallKeys<B> {
    hash_to_keys: AHashMap<u64, Vec<CallKeyId>>,
    keys: Vec<Option<CallKeyBucket<B>>>,
    free_keys: Vec<CallKeyId>,
    writes: Vec<WriteRecord>,
}

impl<B> Default for CallKeys<B> {
    fn default() -> Self {
        Self { hash_to_keys: AHashMap::new(), keys: Vec::new(), free_keys: Vec::new(), writes: Vec::new() }
    }
}

impl<B: BV> CallKeys<B> {
    fn key_id(&self, hash: u64, function: Name, args: &[Val<B>]) -> Option<CallKeyId> {
        self.hash_to_keys.get(&hash)?.iter().copied().find(|id| {
            let bucket = self.keys[id.0 as usize].as_ref().expect("哈希索引必须指向活动调用键");
            bucket.function == function && bucket.args == args
        })
    }

    pub(super) fn lookup(
        &self,
        hash: u64,
        function: Name,
        args: &[Val<B>],
        covered: &AHashMap<GuardId, u32>,
        valid: impl Fn(&Entry<B>) -> bool,
    ) -> Option<Arc<Entry<B>>> {
        #[cfg(test)]
        LOOKUP_COUNTS.set((0, 0));
        let key = self.key_id(hash, function, args)?;
        let bucket = self.keys[key.0 as usize].as_ref().unwrap();
        bucket.root.lookup(covered, valid).cloned()
    }

    pub(super) fn insert(
        &mut self,
        hash: u64,
        function: Name,
        args: &[Val<B>],
        chains: &GuardChains,
        guard_chain: GuardChainId,
        entry: Entry<B>,
        track_rollback: bool,
    ) {
        let key_id = self.key_id(hash, function, args).unwrap_or_else(|| {
            let bucket = CallKeyBucket { hash, function, args: args.to_vec(), root: TrieNode::default() };
            let key_id = if let Some(id) = self.free_keys.pop() {
                assert!(self.keys[id.0 as usize].replace(bucket).is_none(), "回收的调用键槽位必须为空");
                id
            } else {
                let id = CallKeyId(self.keys.len().try_into().expect("调用键 ID 溢出"));
                self.keys.push(Some(bucket));
                id
            };
            self.hash_to_keys.entry(hash).or_default().push(key_id);
            key_id
        });
        let mut node = &mut self.keys[key_id.0 as usize].as_mut().unwrap().root;
        for guard in chains.path(guard_chain) {
            node = node.children.entry(guard).or_default();
        }
        if track_rollback {
            self.writes.push(WriteRecord { serial: entry.serial, key_id, guard_chain });
        }
        node.entry = Some(Arc::new(entry));
    }
}

impl<B> CallKeys<B> {
    pub(super) fn clear_writes(&mut self) {
        self.writes.clear();
    }

    pub(super) fn rollback(&mut self, serial: u64, chains: &GuardChains) {
        while self.writes.last().is_some_and(|write| write.serial > serial) {
            let write = self.writes.pop().unwrap();
            let slot = &mut self.keys[write.key_id.0 as usize];
            // 被覆盖的旧版本可能已释放或复用其槽位。只有版本仍相等时才删除条目。
            let Some(bucket) = slot else { continue };
            bucket.root.remove(&chains.path(write.guard_chain), write.serial);
            if bucket.root.is_empty() {
                let hash = bucket.hash;
                *slot = None;
                self.free_keys.push(write.key_id);
                let ids = self.hash_to_keys.get_mut(&hash).expect("活动调用键必须位于哈希索引");
                let position = ids.iter().position(|&id| id == write.key_id).expect("哈希索引缺少活动调用键");
                ids.swap_remove(position);
                if ids.is_empty() {
                    self.hash_to_keys.remove(&hash);
                }
            }
        }
    }
}

struct TrieNode<B> {
    entry: Option<Arc<Entry<B>>>,
    children: AHashMap<GuardId, TrieNode<B>>,
}

impl<B> Default for TrieNode<B> {
    fn default() -> Self {
        Self { entry: None, children: AHashMap::new() }
    }
}

impl<B> TrieNode<B> {
    fn is_empty(&self) -> bool {
        self.entry.is_none() && self.children.is_empty()
    }

    fn lookup(&self, covered: &AHashMap<GuardId, u32>, valid: impl Fn(&Entry<B>) -> bool) -> Option<&Arc<Entry<B>>> {
        let mut pending = Vec::new();
        let mut node = self;
        let mut best: Option<&Arc<Entry<B>>> = None;
        #[cfg(test)]
        let (mut edges, mut entries) = (0, 0);
        loop {
            if stopping() {
                return None;
            }
            if let Some(entry) = &node.entry {
                #[cfg(test)]
                {
                    entries += 1;
                }
                if best.is_none_or(|best| entry.serial > best.serial) && valid(entry) {
                    best = Some(entry);
                }
            }
            if node.children.len() <= covered.len() {
                for (guard, child) in &node.children {
                    if stopping() {
                        return None;
                    }
                    #[cfg(test)]
                    {
                        edges += 1;
                    }
                    if covered.contains_key(guard) {
                        pending.push(child);
                    }
                }
            } else {
                for guard in covered.keys() {
                    if stopping() {
                        return None;
                    }
                    #[cfg(test)]
                    {
                        edges += 1;
                    }
                    if let Some(child) = node.children.get(guard) {
                        pending.push(child);
                    }
                }
            }
            let Some(next) = pending.pop() else { break };
            node = next;
        }
        #[cfg(test)]
        LOOKUP_COUNTS.set((edges, entries));
        best.filter(|_| !stopping())
    }

    fn remove(&mut self, path: &[GuardId], serial: u64) {
        let mut node = std::mem::take(self);
        let mut parents = Vec::with_capacity(path.len());
        for &guard in path {
            let Some(child) = node.children.remove(&guard) else { break };
            parents.push((node, guard));
            node = child;
        }
        if parents.len() == path.len() && node.entry.as_ref().is_some_and(|entry| entry.serial == serial) {
            node.entry = None;
        }
        while let Some((mut parent, guard)) = parents.pop() {
            if !node.is_empty() {
                parent.children.insert(guard, node);
            }
            node = parent;
        }
        *self = node;
    }
}

impl<B> Drop for TrieNode<B> {
    fn drop(&mut self) {
        if !self.children.is_empty() {
            let mut pending: Vec<_> = self.children.drain().map(|(_, child)| child).collect();
            while let Some(mut node) = pending.pop() {
                pending.extend(node.children.drain().map(|(_, child)| child));
            }
        }
    }
}

#[cfg(test)]
impl<B: BV> CallKeys<B> {
    pub(super) fn writes_len(&self) -> usize {
        self.writes.len()
    }

    pub(super) fn root_children(&self, hash: u64, function: Name, args: &[Val<B>]) -> usize {
        let id = self.key_id(hash, function, args).unwrap();
        self.keys[id.0 as usize].as_ref().unwrap().root.children.len()
    }
}

#[cfg(test)]
thread_local! {
    // 每次查找实际检查的子边和条目数。
    pub(super) static LOOKUP_COUNTS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::executor::program_control::{interrupted, stop_after_checks};
    use crate::smt::call_memo::guards::GuardInterner;
    use crate::smt::smtlib::Exp;
    use crate::smt::Sym;

    #[test]
    fn call_memo_interrupted_lookup_discards_the_old_entry() {
        let entry = |serial| Entry::<B64> {
            serial,
            registers: Vec::new(),
            lets: Vec::new(),
            symbols: Vec::new(),
            guarded_without_occurrences: false,
            reads: Vec::new(),
            has_relative_occurrences: false,
            value: Val::Bool(false),
        };
        let mut guards = GuardInterner::default();
        let [child, sibling, other, third, fourth] =
            [0, 1, 2, 3, 4].map(|id| guards.intern(&Exp::Var(Sym::from_u32(id))));
        let root = TrieNode {
            entry: Some(Arc::new(entry(1))),
            children: AHashMap::from([
                (child, TrieNode { entry: Some(Arc::new(entry(2))), children: AHashMap::new() }),
                (sibling, TrieNode::default()),
            ]),
        };
        let visible = AHashMap::from([(child, 1)]);
        assert_eq!(root.lookup(&visible, |_| true).unwrap().serial, 2);
        let smaller_covered = AHashMap::from([(other, 1)]);
        let smaller_children = AHashMap::from([(other, 1), (third, 1), (fourth, 1)]);
        for (covered, checks) in [(&visible, 0), (&visible, 2), (&smaller_covered, 1), (&smaller_children, 1)] {
            let (serial, stopped) =
                stop_after_checks(checks, || (root.lookup(covered, |_| true).map(|entry| entry.serial), interrupted()));
            assert_eq!((serial, stopped), (None, true));
        }
    }
}
