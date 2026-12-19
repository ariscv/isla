//! 候选索引只供生成，不能缩小完整检查点上的反例搜索域。
use super::*;
use isla_lib::{executor::samples::equal, primop::eq_anything, smt::Config};

pub(super) fn val_must_retire<B: BV>(val: &Val<B>, decode: &impl Fn(Name) -> String, isa: &dyn Isa) -> bool {
    match val {
        Val::Ctor(name, payload) => isa.outcome_ctor_must_retire(&decode(*name)) && matches!(**payload, Val::Unit),
        Val::Guarded(_, pair) => val_must_retire(&pair.0, decode, isa) && val_must_retire(&pair.1, decode, isa),
        Val::SymbolicCtor(_, choices) => {
            !choices.is_empty()
                && choices
                    .iter()
                    .all(|(name, payload)| isa.outcome_ctor_must_retire(&decode(*name)) && matches!(payload, Val::Unit))
        }
        _ => false,
    }
}

pub(super) struct LivePrefixProfile {
    must_retire: bool,
    complete_effects: bool,
    writes: Vec<Exp<Sym>>,
}

impl LivePrefixProfile {
    pub(super) fn new<B: BV>(resident: &ResidentPath<B>, shared: &SharedState<B>, isa: &dyn Isa) -> Self {
        let path = &resident.path;
        let decode = |name| zencode::decode(shared.symtab.to_str(name));
        let must_retire = path.terminal == Terminal::Normal && val_must_retire(&path.result, &decode, isa);
        let mut complete_effects = path.memory.is_empty()
            && path.memory_guards.is_empty()
            && shared.untraced_registers.is_empty()
            && path.post.keys().all(|name| path.pre.contains_key(name))
            && path
                .pre
                .keys()
                .all(|name| matches!(name.as_str(), "$instruction" | "$encoding") || path.post.contains_key(name));
        let mut writes =
            path.register_write_guards.values().filter(|g| **g != Exp::Bool(false)).cloned().collect::<Vec<_>>();
        if let Some(trace) = resident.checkpoint.trace() {
            let events: Vec<_> = trace.events_with_guards_rev().collect();
            complete_effects &= resident.coverage.entry_events <= events.len();
            for (event, guard) in events.into_iter().rev().skip(resident.coverage.entry_events) {
                match event {
                    Event::WriteReg(..) => writes.push(guard.cloned().unwrap_or(Exp::Bool(true))),
                    Event::ReadReg(name, ..) | Event::AssumeReg(name, ..)
                        if isa.is_program_counter_register(&decode(*name)) =>
                    {
                        complete_effects = false
                    }
                    Event::Branch { .. }
                    | Event::Cycle
                    | Event::AddressAnnounce { .. }
                    | Event::ReadMem { .. }
                    | Event::WriteMem { .. }
                    | Event::Guarded(..)
                    | Event::Abstract { .. }
                    | Event::UseFunAssumption { .. } => complete_effects = false,
                    _ => (),
                }
            }
        } else {
            complete_effects = false;
        }
        Self { must_retire, complete_effects, writes }
    }
    pub(super) fn candidate(&self, sig: &ClauseIoSignature, isa: &dyn Isa) -> bool {
        let [dst] = sig.dsts.as_slice() else { return false };
        let Some((zero, bits)) = isa.zero_register_encoding(dst.bank, dst.width, &dst.domain) else { return false };
        self.must_retire
            && self.complete_effects
            && !self.writes.contains(&Exp::Bool(true))
            && sig.encoding_bits.is_some_and(|width| {
                isa.is_valid_shadow_encoding_width(width) && !isa.is_compressed_encoding_width(width)
            })
            && dst.bank == RegBank::Gpr
            && !sig.uses_float
            && !sig.uses_vector
            && !sig.is_control_flow
            && isa.zero_register_name() == Some(zero)
            && dst.domain.get(zero) == Some(&bits)
    }
}

// 子句的覆盖凭据必须整体成立。不能靠编码不匹配把来源不明的路径排除在核验之外。
pub(super) fn complete_clauses<B: BV>(paths: &[ResidentPath<B>]) -> BTreeSet<&str> {
    let mut groups = BTreeMap::<&str, Vec<_>>::new();
    for path in paths {
        groups.entry(&path.clause_id).or_default().push(path);
    }
    groups
        .into_iter()
        .filter_map(|(name, group)| {
            let mut seen = BTreeSet::new();
            group.iter().all(|p| p.coverage.permits(group.len()) && seen.insert(p.signature)).then_some(name)
        })
        .collect()
}

// 各路径有独立符号空间。逐路径求析取的可满足性，遇到任何可达反例立即拒绝。
pub(in crate::isarch::fuzz) fn prove_live_prefix<B: BV>(
    sample: &Sample,
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    isa: &dyn Isa,
) -> bool {
    let Some(spec) = &sample.shadow else { return false };
    let Some(focal) = isa.live_prefix_pc(sample) else { return false };
    let Some((pc_name, next_name)) = isa.live_prefix_entry_registers() else { return false };
    if !(2..=6).contains(&spec.live_prefix.len())
        || !spec.prelude.is_empty()
        || !spec.live_prefix.iter().all(|bytes| isa.live_prefix_encoding_allowed(sample, bytes))
    {
        return false;
    }
    let complete = complete_clauses(paths);
    let mut ctx = ManagedContext::new(Config::for_model());
    let info = SourceLoc::unknown();
    let total = spec.live_prefix.iter().map(|bytes| bytes.len() as u64).sum();
    let Some(mut pc) = focal.checked_sub(total) else { return false };
    for bytes in &spec.live_prefix {
        let Some(next) = pc.checked_add(bytes.len() as u64) else { return false };
        let Some(bits) = isa.encoding_le_bytes_to_bitstring(bytes) else { return false };
        let encoding = serde_json::json!({"bits":bits});
        let mut reachable = false;
        for resident in paths {
            if isla_lib::executor::program_control::stopping() {
                return false;
            }
            let path = &resident.path;
            let outcome = ctx.with_solver(&resident.checkpoint, |solver| -> Option<bool> {
                let enc = equal(path.pre.get("$encoding")?, &encoding, shared, solver).ok()?;
                solver.assert(enc);
                for (name, value) in &path.pre {
                    if matches!(name.as_str(), "$instruction" | "$encoding") || isa.is_program_counter_register(name) {
                        continue;
                    }
                    if let Some(input) = sample.pre_registers.get(name) {
                        if !super::super::corpus::value_shape(input, Some(value), shared) {
                            return None;
                        }
                        let binding = equal(value, input, shared, solver).ok()?;
                        solver.assert(binding);
                    }
                }
                match solver.check_sat(info) {
                    SmtResult::Unsat => return Some(false),
                    SmtResult::Sat => (),
                    _ => return None,
                }
                if !complete.contains(resident.clause_id.as_str()) {
                    return None;
                }
                let profile = LivePrefixProfile::new(resident, shared, isa);
                if !profile.must_retire || !profile.complete_effects {
                    return None;
                }
                // 执行入口已预置顺序落点。只有完整迹证明未读 PC，且下方证明没有写入、
                // 前后态相同，才可将两个入口常量同时平移到本条指令的安装地址。
                let (Val::Bits(old_pc), Val::Bits(old_next)) = (path.pre.get(pc_name)?, path.pre.get(next_name)?)
                else {
                    return None;
                };
                if old_pc.len() != old_next.len()
                    || old_next.lower_u64().checked_sub(old_pc.lower_u64())? != next.checked_sub(pc)?
                    || old_pc.len() < 64 && next >> old_pc.len() != 0
                {
                    return None;
                }
                let mut unsafe_conditions = profile.writes;
                for (name, after) in &path.post {
                    let before = path.pre.get(name)?;
                    if before != after {
                        let same = eq_anything(before.clone(), after.clone(), solver, info).ok()?;
                        unsafe_conditions.push(Exp::Not(Box::new(smt_value(&same, info).ok()?)));
                    }
                }
                let bad = unsafe_conditions
                    .into_iter()
                    .reduce(|a, b| Exp::Or(Box::new(a), Box::new(b)))
                    .unwrap_or(Exp::Bool(false));
                (solver.check_sat_with(&bad, info) == SmtResult::Unsat).then_some(true)
            });
            match outcome {
                None => return false,
                Some(hit) => reachable |= hit,
            }
        }
        if !reachable {
            return false;
        }
        pc = next;
    }
    pc == focal && !isla_lib::executor::program_control::stopping()
}

impl<B: BV> ShadowCatalog<B> {
    pub(in crate::isarch::fuzz) fn synthesize_live_prefix(
        &self,
        parent: &Sample,
        credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &mut ManagedContext,
    ) -> ShadowSynthesizeOutcome {
        let Some(zero) = isa.zero_register_name() else { return ShadowSynthesizeOutcome::NoCandidate };
        if isa.live_prefix_pc(parent).is_none() {
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        let mut prefix = Vec::new();
        if let Some(previous) = &parent.shadow {
            if !previous.prelude.is_empty() {
                return ShadowSynthesizeOutcome::NoCandidate;
            }
            if previous.is_live_prefix() {
                if !previous.live_prefix_is_certified() || !config.allow_incremental_grow || credit == 0 {
                    return ShadowSynthesizeOutcome::NoCandidate;
                }
                prefix.clone_from(&previous.live_prefix);
            }
        }
        let inherited = prefix.len();
        let target = if inherited == 0 {
            config.initial_live_prefix_len
        } else {
            (inherited + 1 + (rng.next_u64() & 1) as usize).min(config.max_live_prefix_len)
        };
        if target <= inherited || !(2..=6).contains(&target) {
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        let strategy =
            if rng.next_u64() & 1 == 0 { WindowStrategy::SameClusterBurst } else { WindowStrategy::CrossClusterMix };
        let mut window = Window::new(strategy, None);
        let mut order = self.live_candidates.clone();
        while prefix.len() < target {
            // 纯整数窗口常有相同的寄存器堆、访存和控制流属性。
            // 用模型构造子细分该簇，让混排能优先覆盖不同运算族。
            order.shuffle(rng);
            order.sort_by_key(|&idx| {
                let sig = &self.signatures[idx];
                let cluster = sig.cluster_key(isa);
                let mismatch = match strategy {
                    WindowStrategy::SameClusterBurst => window.burst.is_some_and(|first| first != cluster),
                    WindowStrategy::CrossClusterMix => window.paths.iter().any(|&i| {
                        let other = &self.signatures[i];
                        other.cluster_key(isa) == cluster && other.ctor_name == sig.ctor_name
                    }),
                };
                (
                    mismatch,
                    window.paths.iter().any(|&i| self.signatures[i].clause_id == sig.clause_id),
                    window.paths.contains(&idx),
                )
            });
            let mut selected = None;
            let mut saw_unknown = false;
            for &index in &order {
                let variant = rng.next_u32() as u8;
                match self.materialize_node(index, &[], Some(zero), &[], variant, isa, rng, paths, context) {
                    NodeOutcome::Ready((bytes, _)) => {
                        if isa.live_prefix_encoding_allowed(parent, &bytes) {
                            selected = Some((index, bytes));
                            break;
                        }
                    }
                    NodeOutcome::Unsat => (),
                    NodeOutcome::Unknown => saw_unknown = true,
                    NodeOutcome::Cancelled => return ShadowSynthesizeOutcome::Cancelled,
                    NodeOutcome::SolverError(err) => return ShadowSynthesizeOutcome::SolverError(err),
                }
            }
            let Some((index, bytes)) = selected else {
                return if saw_unknown {
                    ShadowSynthesizeOutcome::Unknown
                } else {
                    ShadowSynthesizeOutcome::NoCandidate
                };
            };
            let key = self.signatures[index].cluster_key(isa);
            window.burst.get_or_insert(key);
            window.paths.push(index);
            window.clusters.push(key);
            window.roles.push("zero_sink");
            prefix.push(bytes);
        }
        let mut stats = window.stats(inherited, prefix.len());
        stats["novelty_credit"] = serde_json::json!(credit);
        stats["paths"] = serde_json::json!(window
            .paths
            .iter()
            .map(|&i| {
                let sig = &self.signatures[i];
                serde_json::json!({"clause_id":sig.clause_id,"path_signature":sig.path_signature})
            })
            .collect::<Vec<_>>());
        let mut child = parent.clone();
        child.shadow = None;
        ShadowSynthesizeOutcome::Synthesized(
            child,
            ShadowSpec { topology: "live_prefix".into(), live_prefix: prefix, ..Default::default() },
            false,
            stats,
        )
    }
}
