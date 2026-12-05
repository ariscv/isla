//! RISC-V 编码分片的载荷布局和前态值域提示。

use super::pma::{PmaRegionConfig, PmaSize};
use super::InstructionCodec;
use crate::isarch::encoding_slices::{EncodingField, EncodingFieldKind, EncodingLayout};
use crate::isarch::exec::FixedInstruction;
use crate::isarch::value_hints::ValueHintRegisters;
use isla_lib::config::ValueHintTarget;

pub(crate) const INSTRUCTION_CODECS: &[InstructionCodec] = &[
    InstructionCodec { width: 32, encoder: "zencdec_forwards", decoder: "zext_decode" },
    InstructionCodec { width: 16, encoder: "zencdec_compressed_forwards", decoder: "zext_decode_compressed" },
];

const NF: EncodingField =
    EncodingField { name: "nf", kind: EncodingFieldKind::I64, values: Some(&[2, 3, 4, 5, 6, 7, 8]), default: None };
const VM: EncodingField =
    EncodingField { name: "vm", kind: EncodingFieldKind::Bits(1), values: Some(&[0, 1]), default: Some(1) };
const EEW: EncodingField = EncodingField {
    name: "eew",
    kind: EncodingFieldKind::Enum("zvlewidth"),
    values: Some(&[8, 16, 32, 64]),
    default: None,
};
const MOP: EncodingField =
    EncodingField { name: "mop", kind: EncodingFieldKind::Enum("zindexed_mop"), values: None, default: None };

// 各操作数使用不同的非零寄存器号，使寄存器选错时仍能区分来源。
const RS1: EncodingField =
    EncodingField { name: "rs1", kind: EncodingFieldKind::Bits(5), values: None, default: Some(6) };
const VS2: EncodingField =
    EncodingField { name: "vs2", kind: EncodingFieldKind::Bits(5), values: None, default: Some(7) };
const VS3: EncodingField =
    EncodingField { name: "vs3", kind: EncodingFieldKind::Bits(5), values: None, default: Some(8) };

pub(super) fn clause_layout(clause: &str) -> Option<EncodingLayout> {
    const SEGMENT: &[EncodingField] = &[NF, VM, RS1, EEW, VS3];
    const INDEXED_SEGMENT: &[EncodingField] = &[NF, VM, RS1, VS2, EEW, VS3, MOP];
    let fields = match clause {
        "zVSSEGTYPE" | "zVLSEGFFTYPE" => SEGMENT,
        "zVLXSEGTYPE" | "zVSXSEGTYPE" => INDEXED_SEGMENT,
        _ => return None,
    };
    Some(EncodingLayout { instruction_union: "zinstruction", width: 32, fields })
}

pub(crate) fn instruction_width_matches(FixedInstruction { bits, width }: FixedInstruction) -> bool {
    match width {
        16 => bits & 3 != 3,
        32 => bits & 3 == 3,
        _ => true,
    }
}

pub(super) fn validate_slice_encoding(instruction: FixedInstruction) -> Result<(), String> {
    if instruction_width_matches(instruction) {
        Ok(())
    } else {
        Err(format!("产出的编码 {:#x} 与宽度 {} 不符", instruction.bits, instruction.width))
    }
}

pub(super) fn value_hint_registers(dimension: ValueHintTarget) -> ValueHintRegisters {
    match dimension {
        // x0 恒零。标量源数据与基址共用通用寄存器组。
        ValueHintTarget::Base => ValueHintRegisters::Uniform((1..32).map(|r| format!("x{r}")).collect()),
        ValueHintTarget::Data => ValueHintRegisters::Distinct(
            (0..32).map(|r| format!("vr{r}")).chain((0..32).map(|r| format!("f{r}"))).collect(),
        ),
        ValueHintTarget::VectorCtx => ValueHintRegisters::Context {
            explicit: "vl",
            // VLMAX 依赖 vtype，此处为固定值提示选取常见边界。
            bounds: &[("vl", &[0, 1, 8, 16, 128]), ("vstart", &[0, 1])],
        },
    }
}

pub(super) fn pma_hint_regions(pma_regions: Option<&[PmaRegionConfig]>) -> Vec<(u64, u64)> {
    pma_regions
        .into_iter()
        .flatten()
        .filter_map(|region| match region.size {
            PmaSize::Concrete(size) => Some((region.base, region.base + size)),
            PmaSize::Symbolic { .. } => None,
        })
        .collect()
}
