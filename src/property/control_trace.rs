//! 交付路径的控制边及实际双臂汇合所用的选择条件。
use isla_lib::bitvector::BV;
use isla_lib::executor::{ControlNode, LocalFrame};
use isla_lib::ir::SharedState;
use isla_lib::smt::Sym;
use isla_lib::zencode;
use serde::Serialize;
use std::collections::HashMap;

#[derive(Serialize)]
pub(super) struct ControlEvent {
    #[serde(flatten)]
    node: ControlNode,
    function: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    choose_left: Option<String>,
}

pub(super) fn collect<B: BV>(
    frame: &LocalFrame<B>,
    shared: &SharedState<B>,
    mut expression: impl FnMut(Sym) -> String,
) -> Option<Vec<ControlEvent>> {
    let nodes = frame.control_nodes()?;
    let conditions: HashMap<_, _> = frame
        .region_merge_records()
        .iter()
        .filter_map(|record| Some((record.control_node?, record.condition)))
        .collect();
    Some(
        nodes
            .into_iter()
            .map(|node| ControlEvent {
                node,
                function: zencode::decode(shared.symtab.to_str(node.function)),
                choose_left: (node.kind == "join").then(|| expression(conditions[&node.id])),
            })
            .collect(),
    )
}
