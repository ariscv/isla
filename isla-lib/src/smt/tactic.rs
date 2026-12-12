use std::ffi::CStr;
use std::str::FromStr;

/// Isla 支持的 Z3 求解策略。
/// Default 使用 Z3 原生求解器与默认参数；显式种子仍须通过运行时能力校验。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Tactic {
    #[default]
    Default,
    Qfaufbv,
    Qffp,
    Smt,
}

impl FromStr for Tactic {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, Self::Err> {
        match name {
            "default" => Ok(Self::Default),
            "qfaufbv" => Ok(Self::Qfaufbv),
            "qffp" => Ok(Self::Qffp),
            "smt" => Ok(Self::Smt),
            _ => Err(format!("不支持的 tactic {name:?}，可选值：default、qfaufbv、qffp、smt")),
        }
    }
}

impl Tactic {
    pub(super) fn as_c_str(self) -> &'static CStr {
        CStr::from_bytes_with_nul(match self {
            Self::Default => b"default\0",
            Self::Qfaufbv => b"qfaufbv\0",
            Self::Qffp => b"qffp\0",
            Self::Smt => b"smt\0",
        })
        .unwrap()
    }
}

/// 选择 sat_lowering 的求解后端。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Z3Backend {
    #[default]
    Cadical,
    Kissat,
    Bitwuzla,
    Z3,
}

impl Z3Backend {
    pub const BITWUZLA_AVAILABLE: bool = cfg!(has_bitwuzla);
}

impl FromStr for Z3Backend {
    type Err = String;
    fn from_str(name: &str) -> Result<Self, Self::Err> {
        match name {
            "cadical" => Ok(Self::Cadical),
            "kissat" => Ok(Self::Kissat),
            "bitwuzla" => Ok(Self::Bitwuzla),
            "z3" => Ok(Self::Z3),
            _ => Err(format!("不支持的 SAT 后端 {name:?}，可选值为 cadical、kissat、bitwuzla、z3")),
        }
    }
}

#[test]
fn sat_backend_names_and_default() {
    assert_eq!(Z3Backend::default(), Z3Backend::Cadical);
    assert_eq!("cadical".parse(), Ok(Z3Backend::Cadical));
    assert_eq!("kissat".parse(), Ok(Z3Backend::Kissat));
    assert_eq!("bitwuzla".parse(), Ok(Z3Backend::Bitwuzla));
    assert_eq!("z3".parse(), Ok(Z3Backend::Z3));
    assert!("auto".parse::<Z3Backend>().is_err());
}
