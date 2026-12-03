//! 按守卫记录树结构计算展开路径数，不求解、不逐条枚举。
//!
//! 同一臂内的多条记录先后发生，路径数相乘；一条记录的两臂互斥，路径数相加。
//! 计数不检查条件之间能否同时成立。
use super::{BoundCount, RegionMergeRecord};
use num_bigint::BigUint;
use std::collections::HashMap;

/// 一份记录历史展开出的路径数。两臂都死亡的记录不对应分叉。
pub fn structural_path_count<'a, B: 'a>(records: impl IntoIterator<Item = &'a RegionMergeRecord<B>>) -> BigUint {
    let mut children: HashMap<Option<(usize, &str)>, Vec<usize>> = HashMap::new();
    let mut total_records = 0;
    for record in records {
        if record.outcome == super::RegionRecordOutcome::Dead {
            continue;
        }
        total_records += 1;
        children.entry(record.parent_record.map(|parent| (parent, record.arm))).or_default().push(record.record_id);
    }
    // 后序遍历用显式栈，记录链可能很深。
    let mut counts: HashMap<usize, BigUint> = HashMap::new();
    let mut pending: Vec<(usize, bool)> = children.get(&None).into_iter().flatten().map(|id| (*id, false)).collect();
    let product = |key, counts: &HashMap<usize, BigUint>| {
        children.get(&key).into_iter().flatten().fold(BigUint::from(1u8), |product, id| product * &counts[id])
    };
    while let Some((id, expanded)) = pending.pop() {
        if expanded {
            let count = product(Some((id, "then")), &counts) + product(Some((id, "else")), &counts);
            assert!(counts.insert(id, count).is_none(), "帧内记录编号必须唯一");
        } else {
            pending.push((id, true));
            for arm in ["then", "else"] {
                pending.extend(children.get(&Some((id, arm))).into_iter().flatten().map(|child| (*child, false)));
            }
        }
    }
    assert_eq!(counts.len(), total_records, "每条守卫记录都必须能从根到达");
    product(None, &counts)
}

/// 一批终态路径的两个计数。
#[derive(Clone, Debug, Default)]
pub struct PathCount {
    /// 终态路径条数。不合并时即路径数，合并时即合并后的路径数。
    pub terminal_paths: u64,
    /// 各终态按守卫结构展开后的路径数之和。
    pub expanded_paths: BigUint,
    bound: Option<BoundCount>,
    bound_paths: u64,
}

impl PathCount {
    pub fn add_path<'a, B: 'a>(&mut self, records: impl IntoIterator<Item = &'a RegionMergeRecord<B>>) {
        self.terminal_paths += 1;
        self.expanded_paths += structural_path_count(records);
    }

    pub fn merge(&mut self, other: &Self) {
        self.terminal_paths += other.terminal_paths;
        self.expanded_paths += &other.expanded_paths;
        if let Some(bound) = &other.bound {
            self.bound.get_or_insert_with(Default::default).merge(bound);
            self.bound_paths += other.bound_paths;
        }
    }

    pub fn enable_bound(&mut self) {
        self.bound.get_or_insert_with(Default::default);
    }

    pub fn add_bound(&mut self, bound: &BoundCount) {
        self.bound.as_mut().expect("必须先启用路径数上界统计").merge(bound);
        self.bound_paths += 1;
    }

    /// 展开数可能超出机器整数，用十进制字符串。
    pub fn json(&self) -> serde_json::Value {
        let mut json = serde_json::json!({"terminal-paths": self.terminal_paths, "expanded-paths": self.expanded_paths.to_string()});
        if let Some(bound) = &self.bound {
            if self.bound_paths == self.terminal_paths {
                json["upper-paths"] = bound.upper_paths.to_string().into();
            }
            json["peak-classes"] = bound.peak_classes.into();
            json["queries"] = bound.queries.into();
            json["capped"] = bound.capped.into();
        }
        json
    }
}

#[cfg(test)]
mod tests {
    use super::super::RegionRecordOutcome;
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::ir::regions::RegionPoint;
    use crate::source_loc::SourceLoc;

    fn record(record_id: usize, parent_record: Option<usize>, arm: &'static str) -> RegionMergeRecord<B64> {
        RegionMergeRecord {
            record_id,
            parent_record,
            arm,
            function: crate::ir::Name::from_u32(0),
            branch_pc: 0,
            join: RegionPoint::Instruction(0),
            condition: crate::smt::Sym::from_u32(0),
            source_loc: SourceLoc::unknown(),
            depth: 0,
            outcome: RegionRecordOutcome::Merged,
            value_symbols: Default::default(),
            input_symbols: Default::default(),
            single_arm_reads: Vec::new().into(),
            memory_reads: Vec::new().into(),
        }
    }

    #[test]
    fn 串行相乘_分支相加() {
        assert_eq!(structural_path_count::<B64>(&[]), BigUint::from(1u8));
        let serial = [record(1, None, "root"), record(2, None, "root")];
        assert_eq!(structural_path_count(&serial), BigUint::from(4u8));
        // 根的 then 臂里串行两个分叉：2*2 + 1 = 5。子记录排在父记录之前。
        let nested = [record(2, Some(1), "then"), record(3, Some(1), "then"), record(1, None, "root")];
        assert_eq!(structural_path_count(&nested), BigUint::from(5u8));
        let long: Vec<_> = (0..200).map(|id| record(id, None, "root")).collect();
        assert_eq!(structural_path_count(&long), BigUint::from(1u8) << 200usize);
    }
}
