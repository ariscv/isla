//! 导出交付路径的实际控制边、续接位置和双臂选择条件。
use isla_lib::bitvector::BV;
use isla_lib::executor::{stats::instr_source_loc, ControlNode, LocalFrame};
use isla_lib::ir::{Instr, Name, SharedState};
use isla_lib::smt::Sym;
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use serde::Serialize;

#[derive(Serialize)]
pub(super) struct ControlEvent {
    #[serde(flatten)]
    node: ControlNode,
    function: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    choose_left: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resume: Option<ResumeSite>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unknown_fork_ordinal: Option<usize>,
}

#[derive(Serialize)]
struct ResumeSite {
    pc: usize,
    location: Option<SourceLoc>,
    function_end: bool,
}

fn resume_site<B>(instructions: &[Instr<Name, B>], mut pc: usize) -> ResumeSite {
    // 纯跳转和无位置的拷贝属于编译器布置的入口。保留第一条有位置的实际语句。
    for _ in 0..instructions.len() {
        match &instructions[pc] {
            Instr::Goto(target) => pc = *target,
            Instr::Copy(_, _, location) if location.is_unknown() => pc += 1,
            instruction => {
                return ResumeSite {
                    pc,
                    location: instr_source_loc(instruction),
                    function_end: matches!(instruction, Instr::End),
                };
            }
        }
    }
    panic!("实际汇合的续接必须终止在一条指令");
}

fn unlocated_branch<B>(instruction: &Instr<Name, B>) -> bool {
    matches!(instruction, Instr::Jump(..) | Instr::Monomorphize(..))
        && instr_source_loc(instruction).is_some_and(|location| location.is_unknown())
}

pub(super) fn collect<B: BV>(
    frame: &LocalFrame<B>,
    shared: &SharedState<B>,
    mut expression: impl FnMut(Sym) -> String,
) -> Option<Vec<ControlEvent>> {
    let nodes = frame.control_nodes()?;
    Some(
        nodes
            .into_iter()
            .map(|(node, selector)| {
                let (_, _, instructions) = &shared.functions[&node.function];
                let unknown_fork_ordinal =
                    instructions.get(node.pc).filter(|instruction| unlocated_branch(instruction)).map(|_| {
                        instructions[..=node.pc].iter().filter(|instruction| unlocated_branch(instruction)).count()
                    });
                ControlEvent {
                    node,
                    function: zencode::decode(shared.symtab.to_str(node.function)),
                    choose_left: selector.map(&mut expression),
                    resume: (node.kind == "join").then(|| resume_site(instructions, node.pc)),
                    unknown_fork_ordinal,
                }
            })
            .collect(),
    )
}
