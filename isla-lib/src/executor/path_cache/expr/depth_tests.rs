use super::{AssumeExp, Exp};
use crate::{
    ir::Loc,
    smt::{smtlib, Sym},
};

const DEPTH: usize = 10_001;
const DROP_STRESS_DEPTH: usize = 65_537;

macro_rules! cache_depth_cases {
    ($module:ident, $exp:ident, $ty:ty) => {
        mod $module {
            use super::*;

            fn deep() -> $exp {
                (0..DEPTH).fold($exp::Bool(true), |node, _| $exp::Not(Box::new(node)))
            }

            #[test]
            fn rec94_readback() {
                let core: smtlib::Exp<$ty> = deep().into();
                check_core(&core);
            }

            #[test]
            fn rec94_borrowed_readback() {
                let source = deep();
                let core: smtlib::Exp<$ty> = (&source).into();
                check_core(&core);
                assert!(matches!(source, $exp::Not(..)));
            }

            fn check_core(mut node: &smtlib::Exp<$ty>) {
                for _ in 0..DEPTH {
                    let smtlib::Exp::Not(child) = node else { panic!("缺少 Not") };
                    node = child;
                }
                assert!(matches!(node, smtlib::Exp::Bool(true)));
            }

            #[test]
            fn rec94_clone() {
                let source = Box::leak(Box::new(deep()));
                let cloned = std::mem::ManuallyDrop::new(source.clone());
                let mut node = &*cloned;
                for _ in 0..DEPTH {
                    let $exp::Not(child) = node else { panic!("缺少 Not") };
                    node = child;
                }
                assert!(matches!(node, $exp::Bool(true)));
            }

            #[test]
            fn rec94_equal() {
                let left = Box::leak(Box::new(deep()));
                let right = Box::leak(Box::new(deep()));
                assert!(*left == *right);
            }

            #[test]
            fn rec94_debug() {
                let node = Box::leak(Box::new(deep()));
                assert_eq!(format!("{node:?}"), "Not(".repeat(DEPTH) + "Bool(true)" + &")".repeat(DEPTH));
            }

            #[test]
            fn rec94_drop() {
                for depth in [DEPTH, DROP_STRESS_DEPTH] {
                    drop((0..depth).fold($exp::Bool(true), |node, level| {
                        if level % 2 == 0 {
                            $exp::Not(Box::new(node))
                        } else {
                            $exp::App(7, vec![$exp::Bool(false), node])
                        }
                    }));
                }
            }

            fn deep_bin() -> Vec<u8> {
                let mut bytes = 9u32.to_le_bytes().repeat(DEPTH);
                bytes.extend([4, 0, 0, 0, 1]);
                bytes
            }

            fn deep_json() -> String {
                r#"{"Not":"#.repeat(DEPTH) + r#"{"Bool":true}"# + &"}".repeat(DEPTH)
            }

            #[test]
            fn rec94_binary_encode() {
                let node = Box::leak(Box::new(deep()));
                assert_eq!(bincode::serialize(node).unwrap(), deep_bin());
            }

            #[test]
            fn rec94_binary_decode() {
                let node: $exp = bincode::deserialize(&deep_bin()).unwrap();
                std::mem::forget(node);
            }

            #[test]
            fn rec94_json_encode() {
                let node = Box::leak(Box::new(deep()));
                assert_eq!(serde_json::to_string(node).unwrap(), deep_json());
            }

            #[test]
            fn rec94_json_decode() {
                let node: $exp = serde_json::from_str(&deep_json()).unwrap();
                std::mem::forget(node);
            }
        }
    };
}

cache_depth_cases!(symbol, Exp, Sym);
cache_depth_cases!(location, AssumeExp, Loc<String>);

#[test]
fn rec94_cache_wire_golden() {
    let expr = Exp::App(7, vec![Exp::Var(3), Exp::Not(Box::new(Exp::Bool(true)))]);
    let json = r#"{"App":[7,[{"Var":3},{"Not":{"Bool":true}}]]}"#;
    let bin = [42, 0, 0, 0, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 9, 0, 0, 0, 4, 0, 0, 0, 1];
    assert_eq!(serde_json::to_string(&expr).unwrap(), json);
    assert_eq!(bincode::serialize(&expr).unwrap(), bin);
    assert_eq!(serde_json::from_str::<Exp>(json).unwrap(), expr);
    assert_eq!(bincode::deserialize::<Exp>(&bin).unwrap(), expr);
    assert_eq!(serde_json::from_value::<Exp>(serde_json::to_value(&expr).unwrap()).unwrap(), expr);
}

#[test]
#[allow(dead_code)]
fn rec94_cache_shallow_debug() {
    #[derive(Debug)]
    enum Derived<V> {
        Var(V),
        Bool(bool),
        Extract(u32, u32, Box<Derived<V>>),
        App(u32, Vec<Derived<V>>),
        Distinct(Vec<Derived<V>>),
    }
    let expected = Derived::App(
        7,
        vec![Derived::Extract(11, 3, Box::new(Derived::Var(0xa3))), Derived::Distinct(vec![]), Derived::Bool(true)],
    );
    let expr = Exp::App(7, vec![Exp::Extract(11, 3, Box::new(Exp::Var(0xa3))), Exp::Distinct(vec![]), Exp::Bool(true)]);
    assert_eq!(format!("{expr:?}"), format!("{expected:?}"));
    assert_eq!(format!("{expr:#?}"), format!("{expected:#?}"));
    assert_eq!(format!("{expr:#08x?}"), format!("{expected:#08x?}"));

    let loc = Loc::Field(Box::new(Loc::Id("x".to_owned())), "field".to_owned());
    let expected = Derived::App(7, vec![Derived::Var(loc.clone()), Derived::Bool(true)]);
    let expr = AssumeExp::App(7, vec![AssumeExp::Var(loc), AssumeExp::Bool(true)]);
    assert_eq!(format!("{expr:?}"), format!("{expected:?}"));
    assert_eq!(format!("{expr:#?}"), format!("{expected:#?}"));
}
