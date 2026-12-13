//! 配置冻结的 RV64D 模型中没有对应常量原语的 CVA6 硬件属性。
use crate::isarch::isa::riscv::Cva6Profile;
use isla_lib::{
    bitvector::BV,
    config::ISAConfig,
    ir::{
        label_instrs, unlabel_instrs, Def, Exp, Instr,
        LabeledInstr::{Labeled, Unlabeled},
        Loc, Name, Op, Symtab, RETURN,
    },
    smt_parser::ExpParser,
    source_loc::SourceLoc,
    zencode,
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
    // hartSupports 在 IR 生成时已将这些能力折叠为常量。在函数入口按枚举匹配，
    // 不依赖分支编号，也覆盖通过变量查询能力的调用。其余扩展走原有 Sail 逻辑。
    let hart = symtab.get("zhartSupports").ok_or("CVA6 模型缺少 hartSupports")?;
    let (arg, body) = arch
        .iter_mut()
        .find_map(|def| match def {
            Def::Fn(name, args, body) if *name == hart && args.len() == 1 => Some((args[0], body)),
            _ => None,
        })
        .ok_or("CVA6 模型缺少单参数 hartSupports 函数体")?;
    let mut instructions = label_instrs(std::mem::take(body));
    let mut prefix = Vec::new();
    let info = SourceLoc::command_line();
    for (enabled, names) in [
        (original, &["Svnapot", "B", "Zba", "Zbb", "Zbc", "Zbs", "Zbkb", "Zbkc", "Zbkx", "Zknd", "Zkne", "Zknh"][..]),
        (!original, &["Zicbom"][..]),
        (false, &["Svpbmt", "Svrsw60t59b", "Sv48", "Sv57", "Zicboz"][..]),
    ] {
        let mut tests = Vec::new();
        for name in names {
            let member = symtab
                .get(&zencode::encode(&format!("Ext_{name}")))
                .ok_or_else(|| format!("CVA6 模型缺少 Ext_{name}"))?;
            tests.push(Exp::Call(Op::Eq, vec![Exp::Id(arg), Exp::Id(member)]));
        }
        let matches = tests.into_iter().reduce(|a, b| Exp::Call(Op::Or, vec![a, b])).unwrap();
        let label = instructions.len();
        prefix.push(Unlabeled(Instr::Jump(matches, label, info)));
        instructions.push(Labeled(label, Instr::Copy(Loc::Id(RETURN), Exp::Bool(enabled), info)));
        instructions.push(Unlabeled(Instr::End));
    }
    prefix.extend(instructions);
    *body = unlabel_instrs(prefix);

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
