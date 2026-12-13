use super::{sample, Riscv64Isa};
use isla_lib::config::parse_u64_value;
use serde::Deserialize;

/// 同一套配置决定 Sail 的扩展支持、重放能力和 Spike 参数。
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
pub(crate) enum Cva6Profile {
    #[serde(rename = "cv64a6_imafdc_sv39")]
    Original,
    #[serde(rename = "profile_rva20s64")]
    Rva20s64,
}

impl Cva6Profile {
    pub(crate) fn from_config(architecture: &toml::Value, harness: &toml::Value) -> Result<Self, String> {
        let profile: Self = harness
            .get("profile")
            .ok_or("缺少 CVA6 profile")?
            .clone()
            .try_into()
            .map_err(|error| format!("CVA6 profile 无效：{error}"))?;
        let replay = Riscv64Isa::replay_config(architecture, harness)?;
        let pmp = replay.pmp.ok_or("CVA6 缺少 PMP 配置")?;
        if !pmp.strict || (pmp.entries, pmp.usable_entries, pmp.grain, pmp.address_bits) != (64, 8, 1, 54) {
            return Err("CVA6 要求 64 个 PMP 槽位、8 个有效项、8 字节粒度和 54 位 pmpaddr".into());
        }
        let paging = replay.paging.ok_or("CVA6 缺少分页配置")?;
        let napot = paging.svnapot.ok_or("CVA6 缺少 Svnapot 声明")?;
        if !paging.standard_paging || napot.model != napot.platform || napot.platform != (profile == Self::Original) {
            return Err("CVA6 的 Svnapot 配置与 RTL 或模型不一致".into());
        }
        let misa = &replay.csr_init["misa"];
        let pins = &architecture["symbolic_registers"]["misa"];
        if parse_u64_value(&pins["pin_mask"], "misa.pin_mask")? != u64::MAX
            || sample::integer(&misa["dut"])? != profile.misa()
            || sample::integer(&misa["reference"])? != profile.misa()
            || parse_u64_value(&pins["pin_value"], "misa.pin_value")? != profile.misa()
            || architecture["const_primops"]["sys_enable_writable_misa"].as_bool() != Some(false)
        {
            return Err("CVA6 的 misa 配置与 RTL 或 Spike 不一致".into());
        }
        Ok(profile)
    }

    pub(crate) fn misa(self) -> u64 {
        match self {
            Self::Original => 0x8000_0000_0014_112f,
            Self::Rva20s64 => 0x8000_0000_0014_112d,
        }
    }
}
