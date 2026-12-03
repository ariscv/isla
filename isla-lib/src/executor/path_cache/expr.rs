//! 缓存的外部标签镜像；保留所有变体与字段，不改变核心执行类型。
use crate::{bitvector::b64::B64, ir::Name};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Ty {
    Bool,
    BitVec(u32),
    Enum(Name),
    Array(Box<Ty>, Box<Ty>),
    Float(u32, u32),
    RoundingMode,
}
impl From<crate::smt::smtlib::Ty> for Ty {
    fn from(value: crate::smt::smtlib::Ty) -> Self {
        match value {
            crate::smt::smtlib::Ty::Bool => Ty::Bool,
            crate::smt::smtlib::Ty::BitVec(field0) => Ty::BitVec(field0),
            crate::smt::smtlib::Ty::Enum(field0) => Ty::Enum(field0.to_name()),
            crate::smt::smtlib::Ty::Array(field0, field1) => {
                Ty::Array(Box::new((*field0).into()), Box::new((*field1).into()))
            }
            crate::smt::smtlib::Ty::Float(field0, field1) => Ty::Float(field0, field1),
            crate::smt::smtlib::Ty::RoundingMode => Ty::RoundingMode,
        }
    }
}
impl From<Ty> for crate::smt::smtlib::Ty {
    fn from(value: Ty) -> Self {
        match value {
            Ty::Bool => crate::smt::smtlib::Ty::Bool,
            Ty::BitVec(field0) => crate::smt::smtlib::Ty::BitVec(field0),
            Ty::Enum(field0) => crate::smt::smtlib::Ty::Enum(crate::smt::EnumId::from_name(field0)),
            Ty::Array(field0, field1) => {
                crate::smt::smtlib::Ty::Array(Box::new((*field0).into()), Box::new((*field1).into()))
            }
            Ty::Float(field0, field1) => crate::smt::smtlib::Ty::Float(field0, field1),
            Ty::RoundingMode => crate::smt::smtlib::Ty::RoundingMode,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FPRoundingMode {
    RoundNearestTiesToEven,
    RoundNearestTiesToAway,
    RoundTowardPositive,
    RoundTowardNegative,
    RoundTowardZero,
}
impl From<crate::smt::smtlib::FPRoundingMode> for FPRoundingMode {
    fn from(value: crate::smt::smtlib::FPRoundingMode) -> Self {
        match value {
            crate::smt::smtlib::FPRoundingMode::RoundNearestTiesToEven => FPRoundingMode::RoundNearestTiesToEven,
            crate::smt::smtlib::FPRoundingMode::RoundNearestTiesToAway => FPRoundingMode::RoundNearestTiesToAway,
            crate::smt::smtlib::FPRoundingMode::RoundTowardPositive => FPRoundingMode::RoundTowardPositive,
            crate::smt::smtlib::FPRoundingMode::RoundTowardNegative => FPRoundingMode::RoundTowardNegative,
            crate::smt::smtlib::FPRoundingMode::RoundTowardZero => FPRoundingMode::RoundTowardZero,
        }
    }
}
impl From<FPRoundingMode> for crate::smt::smtlib::FPRoundingMode {
    fn from(value: FPRoundingMode) -> Self {
        match value {
            FPRoundingMode::RoundNearestTiesToEven => crate::smt::smtlib::FPRoundingMode::RoundNearestTiesToEven,
            FPRoundingMode::RoundNearestTiesToAway => crate::smt::smtlib::FPRoundingMode::RoundNearestTiesToAway,
            FPRoundingMode::RoundTowardPositive => crate::smt::smtlib::FPRoundingMode::RoundTowardPositive,
            FPRoundingMode::RoundTowardNegative => crate::smt::smtlib::FPRoundingMode::RoundTowardNegative,
            FPRoundingMode::RoundTowardZero => crate::smt::smtlib::FPRoundingMode::RoundTowardZero,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FPConstant {
    NaN,
    Inf { negative: bool },
    Zero { negative: bool },
}
impl From<crate::smt::smtlib::FPConstant> for FPConstant {
    fn from(value: crate::smt::smtlib::FPConstant) -> Self {
        match value {
            crate::smt::smtlib::FPConstant::NaN => FPConstant::NaN,
            crate::smt::smtlib::FPConstant::Inf { negative } => FPConstant::Inf { negative: negative },
            crate::smt::smtlib::FPConstant::Zero { negative } => FPConstant::Zero { negative: negative },
        }
    }
}
impl From<FPConstant> for crate::smt::smtlib::FPConstant {
    fn from(value: FPConstant) -> Self {
        match value {
            FPConstant::NaN => crate::smt::smtlib::FPConstant::NaN,
            FPConstant::Inf { negative } => crate::smt::smtlib::FPConstant::Inf { negative: negative },
            FPConstant::Zero { negative } => crate::smt::smtlib::FPConstant::Zero { negative: negative },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FPUnary {
    Abs,
    Neg,
    IsNormal,
    IsSubnormal,
    IsZero,
    IsInfinite,
    IsNaN,
    IsNegative,
    IsPositive,
    FromIEEE(u32, u32),
    ToIEEE(u32, u32),
}
impl From<crate::smt::smtlib::FPUnary> for FPUnary {
    fn from(value: crate::smt::smtlib::FPUnary) -> Self {
        match value {
            crate::smt::smtlib::FPUnary::Abs => FPUnary::Abs,
            crate::smt::smtlib::FPUnary::Neg => FPUnary::Neg,
            crate::smt::smtlib::FPUnary::IsNormal => FPUnary::IsNormal,
            crate::smt::smtlib::FPUnary::IsSubnormal => FPUnary::IsSubnormal,
            crate::smt::smtlib::FPUnary::IsZero => FPUnary::IsZero,
            crate::smt::smtlib::FPUnary::IsInfinite => FPUnary::IsInfinite,
            crate::smt::smtlib::FPUnary::IsNaN => FPUnary::IsNaN,
            crate::smt::smtlib::FPUnary::IsNegative => FPUnary::IsNegative,
            crate::smt::smtlib::FPUnary::IsPositive => FPUnary::IsPositive,
            crate::smt::smtlib::FPUnary::FromIEEE(field0, field1) => FPUnary::FromIEEE(field0, field1),
            crate::smt::smtlib::FPUnary::ToIEEE(field0, field1) => FPUnary::ToIEEE(field0, field1),
        }
    }
}
impl From<FPUnary> for crate::smt::smtlib::FPUnary {
    fn from(value: FPUnary) -> Self {
        match value {
            FPUnary::Abs => crate::smt::smtlib::FPUnary::Abs,
            FPUnary::Neg => crate::smt::smtlib::FPUnary::Neg,
            FPUnary::IsNormal => crate::smt::smtlib::FPUnary::IsNormal,
            FPUnary::IsSubnormal => crate::smt::smtlib::FPUnary::IsSubnormal,
            FPUnary::IsZero => crate::smt::smtlib::FPUnary::IsZero,
            FPUnary::IsInfinite => crate::smt::smtlib::FPUnary::IsInfinite,
            FPUnary::IsNaN => crate::smt::smtlib::FPUnary::IsNaN,
            FPUnary::IsNegative => crate::smt::smtlib::FPUnary::IsNegative,
            FPUnary::IsPositive => crate::smt::smtlib::FPUnary::IsPositive,
            FPUnary::FromIEEE(field0, field1) => crate::smt::smtlib::FPUnary::FromIEEE(field0, field1),
            FPUnary::ToIEEE(field0, field1) => crate::smt::smtlib::FPUnary::ToIEEE(field0, field1),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FPRoundingUnary {
    Sqrt,
    RoundToIntegral,
    Convert(u32, u32),
    FromSigned(u32, u32),
    FromUnsigned(u32, u32),
    ToSigned(u32),
    ToUnsigned(u32),
}
impl From<crate::smt::smtlib::FPRoundingUnary> for FPRoundingUnary {
    fn from(value: crate::smt::smtlib::FPRoundingUnary) -> Self {
        match value {
            crate::smt::smtlib::FPRoundingUnary::Sqrt => FPRoundingUnary::Sqrt,
            crate::smt::smtlib::FPRoundingUnary::RoundToIntegral => FPRoundingUnary::RoundToIntegral,
            crate::smt::smtlib::FPRoundingUnary::Convert(field0, field1) => FPRoundingUnary::Convert(field0, field1),
            crate::smt::smtlib::FPRoundingUnary::FromSigned(field0, field1) => {
                FPRoundingUnary::FromSigned(field0, field1)
            }
            crate::smt::smtlib::FPRoundingUnary::FromUnsigned(field0, field1) => {
                FPRoundingUnary::FromUnsigned(field0, field1)
            }
            crate::smt::smtlib::FPRoundingUnary::ToSigned(field0) => FPRoundingUnary::ToSigned(field0),
            crate::smt::smtlib::FPRoundingUnary::ToUnsigned(field0) => FPRoundingUnary::ToUnsigned(field0),
        }
    }
}
impl From<FPRoundingUnary> for crate::smt::smtlib::FPRoundingUnary {
    fn from(value: FPRoundingUnary) -> Self {
        match value {
            FPRoundingUnary::Sqrt => crate::smt::smtlib::FPRoundingUnary::Sqrt,
            FPRoundingUnary::RoundToIntegral => crate::smt::smtlib::FPRoundingUnary::RoundToIntegral,
            FPRoundingUnary::Convert(field0, field1) => crate::smt::smtlib::FPRoundingUnary::Convert(field0, field1),
            FPRoundingUnary::FromSigned(field0, field1) => {
                crate::smt::smtlib::FPRoundingUnary::FromSigned(field0, field1)
            }
            FPRoundingUnary::FromUnsigned(field0, field1) => {
                crate::smt::smtlib::FPRoundingUnary::FromUnsigned(field0, field1)
            }
            FPRoundingUnary::ToSigned(field0) => crate::smt::smtlib::FPRoundingUnary::ToSigned(field0),
            FPRoundingUnary::ToUnsigned(field0) => crate::smt::smtlib::FPRoundingUnary::ToUnsigned(field0),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FPBinary {
    Rem,
    Min,
    Max,
    Leq,
    Lt,
    Geq,
    Gt,
    Eq,
}
impl From<crate::smt::smtlib::FPBinary> for FPBinary {
    fn from(value: crate::smt::smtlib::FPBinary) -> Self {
        match value {
            crate::smt::smtlib::FPBinary::Rem => FPBinary::Rem,
            crate::smt::smtlib::FPBinary::Min => FPBinary::Min,
            crate::smt::smtlib::FPBinary::Max => FPBinary::Max,
            crate::smt::smtlib::FPBinary::Leq => FPBinary::Leq,
            crate::smt::smtlib::FPBinary::Lt => FPBinary::Lt,
            crate::smt::smtlib::FPBinary::Geq => FPBinary::Geq,
            crate::smt::smtlib::FPBinary::Gt => FPBinary::Gt,
            crate::smt::smtlib::FPBinary::Eq => FPBinary::Eq,
        }
    }
}
impl From<FPBinary> for crate::smt::smtlib::FPBinary {
    fn from(value: FPBinary) -> Self {
        match value {
            FPBinary::Rem => crate::smt::smtlib::FPBinary::Rem,
            FPBinary::Min => crate::smt::smtlib::FPBinary::Min,
            FPBinary::Max => crate::smt::smtlib::FPBinary::Max,
            FPBinary::Leq => crate::smt::smtlib::FPBinary::Leq,
            FPBinary::Lt => crate::smt::smtlib::FPBinary::Lt,
            FPBinary::Geq => crate::smt::smtlib::FPBinary::Geq,
            FPBinary::Gt => crate::smt::smtlib::FPBinary::Gt,
            FPBinary::Eq => crate::smt::smtlib::FPBinary::Eq,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FPRoundingBinary {
    Add,
    Sub,
    Mul,
    Div,
}
impl From<crate::smt::smtlib::FPRoundingBinary> for FPRoundingBinary {
    fn from(value: crate::smt::smtlib::FPRoundingBinary) -> Self {
        match value {
            crate::smt::smtlib::FPRoundingBinary::Add => FPRoundingBinary::Add,
            crate::smt::smtlib::FPRoundingBinary::Sub => FPRoundingBinary::Sub,
            crate::smt::smtlib::FPRoundingBinary::Mul => FPRoundingBinary::Mul,
            crate::smt::smtlib::FPRoundingBinary::Div => FPRoundingBinary::Div,
        }
    }
}
impl From<FPRoundingBinary> for crate::smt::smtlib::FPRoundingBinary {
    fn from(value: FPRoundingBinary) -> Self {
        match value {
            FPRoundingBinary::Add => crate::smt::smtlib::FPRoundingBinary::Add,
            FPRoundingBinary::Sub => crate::smt::smtlib::FPRoundingBinary::Sub,
            FPRoundingBinary::Mul => crate::smt::smtlib::FPRoundingBinary::Mul,
            FPRoundingBinary::Div => crate::smt::smtlib::FPRoundingBinary::Div,
        }
    }
}

mod tree;
pub use tree::{AssumeExp, Exp};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Def {
    DeclareConst(u32, Ty),
    DeclareFun(u32, Vec<Ty>, Ty),
    DefineConst(u32, Exp),
    DefineEnum(Name, u64),
    Assert(Exp),
}
impl From<crate::smt::smtlib::Def> for Def {
    fn from(value: crate::smt::smtlib::Def) -> Self {
        match value {
            crate::smt::smtlib::Def::DeclareConst(field0, field1) => Def::DeclareConst(field0.id, (field1).into()),
            crate::smt::smtlib::Def::DeclareFun(field0, field1, field2) => {
                Def::DeclareFun(field0.id, field1.into_iter().map(|item| (item).into()).collect(), (field2).into())
            }
            crate::smt::smtlib::Def::DefineConst(field0, field1) => Def::DefineConst(field0.id, (field1).into()),
            crate::smt::smtlib::Def::DefineEnum(field0, field1) => {
                Def::DefineEnum(field0, field1.try_into().expect("缓存索引越界"))
            }
            crate::smt::smtlib::Def::Assert(field0) => Def::Assert((field0).into()),
        }
    }
}
impl From<&crate::smt::smtlib::Def> for Def {
    fn from(value: &crate::smt::smtlib::Def) -> Self {
        use crate::smt::smtlib::Def as CoreDef;
        match value {
            CoreDef::DefineConst(symbol, exp) => Self::DefineConst(symbol.id, exp.into()),
            CoreDef::Assert(exp) => Self::Assert(exp.into()),
            CoreDef::DeclareConst(..) | CoreDef::DeclareFun(..) | CoreDef::DefineEnum(..) => value.clone().into(),
        }
    }
}
impl From<Def> for crate::smt::smtlib::Def {
    fn from(value: Def) -> Self {
        match value {
            Def::DeclareConst(field0, field1) => {
                crate::smt::smtlib::Def::DeclareConst(crate::smt::Sym::from_u32(field0), (field1).into())
            }
            Def::DeclareFun(field0, field1, field2) => crate::smt::smtlib::Def::DeclareFun(
                crate::smt::Sym::from_u32(field0),
                field1.into_iter().map(|item| (item).into()).collect(),
                (field2).into(),
            ),
            Def::DefineConst(field0, field1) => {
                crate::smt::smtlib::Def::DefineConst(crate::smt::Sym::from_u32(field0), (field1).into())
            }
            Def::DefineEnum(field0, field1) => {
                crate::smt::smtlib::Def::DefineEnum(field0, field1.try_into().expect("缓存索引越界"))
            }
            Def::Assert(field0) => crate::smt::smtlib::Def::Assert((field0).into()),
        }
    }
}

impl From<&Def> for crate::smt::smtlib::Def {
    fn from(value: &Def) -> Self {
        match value {
            Def::DefineConst(symbol, exp) => Self::DefineConst(crate::smt::Sym::from_u32(*symbol), exp.into()),
            Def::Assert(exp) => Self::Assert(exp.into()),
            Def::DeclareConst(..) | Def::DeclareFun(..) | Def::DefineEnum(..) => value.clone().into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Member {
    pub enum_id: Name,
    pub member: u64,
}
impl From<crate::smt::EnumMember> for Member {
    fn from(value: crate::smt::EnumMember) -> Self {
        Self { enum_id: value.enum_id.to_name(), member: value.member.try_into().unwrap() }
    }
}
impl From<Member> for crate::smt::EnumMember {
    fn from(value: Member) -> Self {
        Self {
            enum_id: crate::smt::EnumId::from_name(value.enum_id),
            member: value.member.try_into().expect("缓存枚举索引越界"),
        }
    }
}

#[cfg(test)]
mod depth_tests;
