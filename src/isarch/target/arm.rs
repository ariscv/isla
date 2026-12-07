//! AArch64 目标与旧版模型事件配置。
use super::*;

pub struct ARM<B: BV> {
    pub pre_state: PreStateCtx<B>,
}

impl<B: BV> ARM<B> {
    pub(crate) fn legacy_system_register_write(symtab: &Symtab) -> Option<Name> {
        symtab.get("zsail_system_register_write")
    }
}

impl<B: BV> Target<B> for ARM<B> {
    fn arch_name(&self) -> &'static str {
        "aarch64"
    }
    fn xlen_name(&self) -> &'static str {
        "aarch64"
    }
    fn xlen(&self) -> &'static str {
        "64"
    }
    fn arch_pretty_name(&self) -> &'static str {
        "AArch64"
    }
    fn configure_model(
        &mut self,
        merged: &toml::Value,
        _: &Symtab,
        _: &IRTypeInfo,
        _: &mut HashMap<Name, Val<B>>,
    ) -> Result<(), String> {
        if merged.get("page_table_config").is_some() {
            return Err("AArch64 不接受 page_table_config 配置".to_string());
        }
        riscv::reject_platform_config(merged, self.arch_pretty_name())
    }
    fn reg_list(&self) -> Vec<String> {
        let mut regs: Vec<String> = (0..31).map(|r| format!("R{}", r)).collect();
        regs.push("PC".to_string());
        regs
    }
    fn pre_state(&self) -> &PreStateCtx<B> {
        &self.pre_state
    }
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B> {
        &mut self.pre_state
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;

    #[test]
    fn aarch64_rejects_page_table_config() {
        let mut target = ARM::<B64> { pre_state: PreStateCtx::new() };
        let shared = SharedState::<B64>::empty(Symtab::new());
        let config = "[page_table_config]".parse::<toml::Value>().unwrap();
        let error =
            target.configure_model(&config, &shared.symtab, &shared.type_info, &mut HashMap::new()).unwrap_err();
        assert!(error.contains("AArch64") && error.contains("page_table_config"));
    }
}
