//! 各调用方共用的模型配置加载入口。
use std::path::Path;

use isla_lib::bitvector::BV;
use isla_lib::config::{ISAConfig, LoadedConfig};
use isla_lib::ir::{Def, IRTypeInfo, Name, Symtab};
use sha2::Sha256;

use crate::isarch::target::riscv::vector_primops::{legacy_vector_primops, vector_primops};
use crate::isarch::target::ARM;

#[cfg(test)]
mod tests;

pub fn load<B: BV>(
    hasher: &mut Sha256,
    file: impl AsRef<Path>,
    toolchain: Option<&str>,
    symtab: &Symtab,
    type_info: &IRTypeInfo,
    defs: &[Def<Name, B>],
) -> Result<LoadedConfig<B>, String> {
    let file = file.as_ref();
    let loaded = ISAConfig::from_file_with_merged(hasher, file, toolchain, symtab, type_info)?;
    configure(loaded, symtab, defs).map_err(|error| format!("{}：{error}", file.display()))
}

fn configure<B: BV>(
    mut loaded: LoadedConfig<B>,
    symtab: &Symtab,
    defs: &[Def<Name, B>],
) -> Result<LoadedConfig<B>, String> {
    if let Some(providers) = loaded.merged.get("model_primops") {
        let providers = providers.as_array().ok_or("model_primops 必须是模型原语提供方名称数组")?;
        for provider in providers {
            match provider.as_str() {
                Some("riscv_vector") => loaded.isa.model_primops.extend(vector_primops::<B>()),
                _ => return Err(format!("未知的模型原语提供方 {provider}")),
            }
        }
    } else {
        loaded.isa.model_primops = legacy_vector_primops(defs);
    }
    if loaded.merged.get("system_register_write_events").is_none() {
        // 旧 ARM 配置由模型中的事件身份恢复声明，显式空数组保留调用方的选择。
        loaded.isa.system_register_write_events.extend(ARM::<B>::legacy_system_register_write(symtab));
    }
    Ok(loaded)
}
