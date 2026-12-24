//! 名字编号保持原样；不做编号重定位或 IR 函数语义复核。
use crate::{
    bitvector::BV,
    ir::{IRTypeInfo, Name, SharedState, Symtab},
};
use serde::{Deserialize, Serialize};

use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NameEnvironment {
    pub symbols: Vec<String>,
    pub mangled_names: Vec<(Name, String)>,
    pub enums: Vec<(Name, Vec<(Name, String)>)>,
    pub files: Vec<String>,
    /// 创建缓存时的 `SharedState::untraced_registers` 快照；旧 JSON 缓存缺失此字段时反序列化为 `None`。
    /// 不使用 `skip_serializing_if`，保证 bincode 固定字段数往返编解码一致。
    #[serde(default)]
    pub untraced_registers: Option<Vec<Name>>,
}

impl NameEnvironment {
    /// 是否保存了完整的 `untraced_registers` 跟踪配置快照。
    pub fn has_verified_untraced_registers(&self) -> bool {
        self.untraced_registers.is_some()
    }

    /// 恢复缓存导出所需的符号表、枚举类型与寄存器跟踪配置。
    pub fn restore<B: BV>(&self) -> SharedState<'_, B> {
        let mut shared = SharedState::empty(Symtab::from_raw_table(&self.symbols, &self.files));
        for (name, text) in &self.mangled_names {
            assert!(shared.symtab.mangled_names.insert(*name, text.as_str()).is_none());
        }
        for (name, members) in &self.enums {
            let values = members.iter().map(|(member, _)| *member).collect();
            assert!(shared.type_info.enums.insert(*name, values).is_none());
            for (index, (member, _)) in members.iter().enumerate() {
                assert!(shared.type_info.enum_members.insert(*member, (index, members.len(), *name)).is_none());
            }
        }
        if let Some(untraced) = &self.untraced_registers {
            shared.untraced_registers.extend(untraced.iter().copied());
        }
        self.validate(&shared.symtab, &shared.type_info);
        shared
    }

    pub fn capture(symtab: &Symtab, types: &IRTypeInfo) -> Self {
        Self::capture_inner(symtab, types, None)
    }

    pub fn capture_with_untraced(symtab: &Symtab, types: &IRTypeInfo, untraced: &HashSet<Name>) -> Self {
        let mut sorted: Vec<Name> = untraced.iter().copied().collect();
        sorted.sort_unstable();
        Self::capture_inner(symtab, types, Some(sorted))
    }

    fn capture_inner(symtab: &Symtab, types: &IRTypeInfo, untraced_registers: Option<Vec<Name>>) -> Self {
        let (symbols, files) = symtab.to_raw_table();
        let mut mangled_names = symtab.mangled_names.iter().map(|(n, s)| (*n, s.to_string())).collect::<Vec<_>>();
        mangled_names.sort_by_key(|(n, _)| *n);
        let mut enums = types
            .enums
            .iter()
            .map(|(n, members)| (*n, members.iter().map(|m| (*m, symbols[m.as_u32() as usize].clone())).collect()))
            .collect::<Vec<_>>();
        enums.sort_by_key(|(n, _)| *n);
        let environment = Self { symbols, mangled_names, enums, files, untraced_registers };
        environment.validate(symtab, types);
        environment
    }

    pub fn validate(&self, symtab: &Symtab, types: &IRTypeInfo) {
        let (symbols, files) = symtab.to_raw_table();
        for (i, symbol) in self.symbols.iter().enumerate() {
            assert_eq!(symbols.get(i), Some(symbol), "缓存符号表编号 {i} 不一致");
        }
        let current = symtab
            .mangled_names
            .iter()
            .filter(|(n, _)| (n.as_u32() as usize) < self.symbols.len())
            .map(|(n, s)| (*n, s.to_string()))
            .collect::<std::collections::BTreeMap<_, _>>();
        let expected = self.mangled_names.iter().cloned().collect::<std::collections::BTreeMap<_, _>>();
        assert_eq!(expected.len(), self.mangled_names.len(), "缓存反混淆编号重复");
        let names = current.keys().chain(expected.keys()).copied().collect::<std::collections::BTreeSet<_>>();
        for name in names {
            assert_eq!(expected.get(&name), current.get(&name), "缓存反混淆映射编号 {name} 不一致");
        }
        let expected_enums = self.enums.iter().map(|(name, _)| *name).collect::<std::collections::BTreeSet<_>>();
        assert_eq!(expected_enums.len(), self.enums.len(), "缓存枚举编号重复");
        let current_enums = types
            .enums
            .keys()
            .filter(|name| (name.as_u32() as usize) < self.symbols.len())
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        for name in current_enums.symmetric_difference(&expected_enums) {
            panic!("缓存枚举表编号 {name} 缺失或多出");
        }
        for (name, members) in &self.enums {
            let actual = types.enums.get(name).expect("缓存枚举类型缺失");
            assert_eq!(members.len(), actual.len(), "缓存枚举大小不一致：{name}");
            for (i, ((member, text), actual)) in members.iter().zip(actual).enumerate() {
                assert_eq!(member, actual, "缓存枚举成员顺序不一致：{name} 位置 {i}");
                assert_eq!(symbols.get(member.as_u32() as usize), Some(text), "缓存枚举名字不一致");
                assert_eq!(
                    types.enum_members.get(member),
                    Some(&(i, members.len(), *name)),
                    "缓存枚举反向表不一致：{member}"
                );
            }
        }
        for (i, file) in self.files.iter().enumerate() {
            assert_eq!(files.get(i), Some(file), "缓存源文件索引 {i} 不一致");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn from_raw_table_and_name_environment_preserve_multiple_gensyms() {
        let mut symtab = Symtab::new();
        let before = symtab.intern("zbefore");
        let g1 = symtab.gensym();
        let middle = symtab.intern("zmiddle");
        let g2 = symtab.gensym();
        let g3 = symtab.gensym();
        let after = symtab.intern("zafter");

        assert_ne!(g1, g2);
        assert_ne!(g2, g3);
        assert_eq!(g1.as_u32() + 1, middle.as_u32());
        assert_eq!(middle.as_u32() + 1, g2.as_u32());
        assert_eq!(g2.as_u32() + 1, g3.as_u32());
        assert_eq!(g3.as_u32() + 1, after.as_u32());

        let (raw, files) = symtab.to_raw_table();
        let rebuilt = Symtab::from_raw_table(&raw, &files);
        assert_eq!(rebuilt.to_raw_table(), (raw.clone(), files.clone()));
        assert_eq!(rebuilt.to_str(before), "zbefore");
        assert_eq!(rebuilt.to_str(g1), "zzUGENSYMzU");
        assert_eq!(rebuilt.to_str(middle), "zmiddle");
        assert_eq!(rebuilt.to_str(g2), "zzUGENSYMzU");
        assert_eq!(rebuilt.to_str(g3), "zzUGENSYMzU");
        assert_eq!(rebuilt.to_str(after), "zafter");
        assert_eq!(rebuilt.get("zafter"), Some(after));

        let types = IRTypeInfo::new::<B64>(&[]);
        let env = NameEnvironment::capture(&symtab, &types);
        let restored = env.restore::<B64>();
        env.validate(&restored.symtab, &restored.type_info);
        assert_eq!(restored.symtab.to_raw_table(), symtab.to_raw_table());
        assert_eq!(restored.symtab.get("zafter"), Some(after));
    }
}
