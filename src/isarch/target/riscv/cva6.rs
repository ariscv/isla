//! 配置冻结的 RV64D 模型中没有对应常量原语的 CVA6 硬件属性。
use super::platform::override_hart_supports;
use crate::isarch::isa::riscv::Cva6Profile;
use isla_lib::{
    bitvector::BV,
    config::ISAConfig,
    ir::{Def, Name, Symtab},
    smt_parser::ExpParser,
};

pub fn configure<B: BV>(
    merged: &toml::Value,
    symtab: &Symtab,
    arch: &mut [Def<Name, B>],
    config: &mut ISAConfig<B>,
) -> Result<(), String> {
    let Some(platform) =
        merged.get("platform").filter(|p| p.get("runner").and_then(toml::Value::as_str) == Some("cva6"))
    else {
        return Ok(());
    };
    let profile = Cva6Profile::from_config(merged, &platform["harness"])?;
    let original = profile == Cva6Profile::Original;
    override_hart_supports(
        symtab,
        arch,
        &[
            (original, &["Svnapot", "B", "Zba", "Zbb", "Zbc", "Zbs", "Zbkb", "Zbkc", "Zbkx", "Zknd", "Zkne", "Zknh"]),
            (!original, &["Zicbom"]),
            (false, &["Svpbmt", "Svrsw60t59b", "Sv48", "Sv57", "Zicboz"]),
        ],
    )?;

    // Sail 的向量覆盖 64 个 CSR 槽位。两版均只实现前 8 项，G=1，PLEN=56。
    let parser = ExpParser::new();
    for i in 0..64 {
        let cfg = format!("pmpcfg_n[{i}].bits");
        let addr = format!("pmpaddr_n[{i}]");
        let constraints = if i < 8 {
            vec![
                format!("not (= ((_ extract 4 3) {cfg}) #b10)"),
                format!("= (bvand {cfg} #x60) #x00"),
                format!("not (= ((_ extract 1 0) {cfg}) #b10)"),
                format!("= (bvand {addr} #xffc0000000000000) #x0000000000000000"),
            ]
        } else {
            vec![format!("= {cfg} #x00"), format!("= {addr} #x0000000000000000")]
        };
        for constraint in constraints {
            config.initial_constraints.push(parser.parse(&constraint).expect("CVA6 PMP 初态约束语法错误"));
        }
    }
    Ok(())
}
