use super::{FPBinary, FPConstant, FPRoundingBinary, FPRoundingMode, FPRoundingUnary, FPUnary, Member, B64};
use crate::ir::Loc;
use crate::smt::smtlib::{self, tree as expr_tree};
use crate::smt::Sym;
use expr_tree::{child_type, debug_tree, expression_variants, DebugField};
use std::convert::Infallible;
use std::fmt;

mod wire;

macro_rules! ignored {
    ($field:ident) => {
        _
    };
}

macro_rules! core_field {
    (Var, $value:expr, $var:expr) => {
        ($var)($value)
    };
    (App, $value:expr, $var:expr) => {
        Sym::from_u32(*$value)
    };
    ($variant:ident, $value:expr, $var:expr) => {
        $value.clone().into()
    };
}

macro_rules! cache_field {
    (Var, $value:expr, $var:expr) => {
        ($var)($value)
    };
    (App, $value:expr, $var:expr) => {
        $value.id
    };
    ($variant:ident, $value:expr, $var:expr) => {
        $value.clone().into()
    };
}

macro_rules! define_cache_exp {
    ([$name:ident, $core_var:ty, $from_core:expr, $to_core:expr]
        $($tag:literal $variant:ident ($($field:ident: $ty:ty),*) [$($child:ident),*] $(($list:ident))?;)*
    ) => {
        pub enum $name {
            $($variant($($ty,)* $(child_type!($child, Box<$name>),)* $(child_type!($list, Vec<$name>),)?),)*
        }

        impl $name {
            fn for_each_child_rev<'a>(&'a self, mut visit: impl FnMut(&'a Self)) {
                match self {
                    $(Self::$variant($(ignored!($field),)* $($child,)* $($list,)?) => {
                        [$($child.as_ref()),*].into_iter().rev().for_each(&mut visit);
                        $($list.iter().rev().for_each(&mut visit);)?
                    })*
                }
            }

            fn for_each_child_mut_rev<'a>(&'a mut self, mut visit: impl FnMut(&'a mut Self)) {
                match self {
                    $(Self::$variant($(ignored!($field),)* $($child,)* $($list,)?) => {
                        [$($child.as_mut()),*].into_iter().rev().for_each(&mut visit);
                        $($list.iter_mut().rev().for_each(&mut visit);)?
                    })*
                }
            }

            pub(crate) fn subexpressions(&self) -> impl Iterator<Item = &Self> {
                let mut next = Some(self);
                let mut pending = Vec::new();
                std::iter::from_fn(move || {
                    let node = next.take().or_else(|| pending.pop())?;
                    node.for_each_child_rev(|child| {
                        if let Some(sibling) = next.replace(child) {
                            pending.push(sibling);
                        }
                    });
                    Some(node)
                })
            }
        }

        impl From<smtlib::Exp<$core_var>> for $name {
            fn from(expr: smtlib::Exp<$core_var>) -> Self {
                Self::from(&expr)
            }
        }

        impl From<&smtlib::Exp<$core_var>> for $name {
            fn from(expr: &smtlib::Exp<$core_var>) -> Self {
                expr.try_fold(|node, mut children| {
                    Ok::<_, Infallible>(match node {
                        $(smtlib::Exp::$variant($($field,)* $(ignored!($child),)* $(ignored!($list),)?) =>
                            Self::$variant(
                                $(cache_field!($variant, $field, $from_core),)*
                                $(Box::new(child_type!(@value $child, children.next().unwrap())),)*
                                $(child_type!(@value $list, children.collect()),)?
                            ),)*
                    })
                }).unwrap()
            }
        }

        impl From<$name> for smtlib::Exp<$core_var> {
            fn from(expr: $name) -> Self {
                Self::from(&expr)
            }
        }

        impl From<&$name> for smtlib::Exp<$core_var> {
            fn from(expr: &$name) -> Self {
                expr_tree::try_fold(expr, |node| node, |node, visit| node.for_each_child_rev(|child| visit.push(child)), |node, mut children| {
                    Ok::<_, Infallible>(match node {
                        $($name::$variant($($field,)* $(ignored!($child),)* $(ignored!($list),)?) =>
                            Self::$variant(
                                $(core_field!($variant, $field, $to_core),)*
                                $(Box::new(child_type!(@value $child, children.next().unwrap())),)*
                                $(child_type!(@value $list, children.collect()),)?
                            ),)*
                    })
                }).unwrap()
            }
        }

        impl Clone for $name {
            fn clone(&self) -> Self {
                expr_tree::try_fold(self, |node| node, |node, visit| node.for_each_child_rev(|child| visit.push(child)), |node, mut children| {
                    Ok::<_, Infallible>(match node {
                        $(Self::$variant($($field,)* $(ignored!($child),)* $(ignored!($list),)?) =>
                            Self::$variant(
                                $($field.clone(),)*
                                $(Box::new(child_type!(@value $child, children.next().unwrap())),)*
                                $(child_type!(@value $list, children.collect()),)?
                            ),)*
                    })
                }).unwrap()
            }
        }

        impl PartialEq for $name {
            fn eq(&self, other: &Self) -> bool {
                let mut right = other.subexpressions();
                for node in self.subexpressions() {
                    let other = right.next().expect("已比较的表达式必须有相同的子项数量");
                    let same = match node {
                        $(Self::$variant($($field,)* $(ignored!($child),)* $($list,)?) => {
                            let left = ($($field,)* $($list.len(),)?);
                            match other {
                                Self::$variant($($field,)* $(ignored!($child),)* $($list,)?) =>
                                    left == ($($field,)* $($list.len(),)?),
                                _ => false,
                            }
                        })*
                    };
                    if !same {
                        return false;
                    }
                }
                debug_assert!(right.next().is_none());
                true
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                debug_tree(self, f, |node, fields| match node {
                    $(Self::$variant($($field,)* $($child,)* $($list,)?) => {
                        $(fields.push(DebugField::Value($field));)*
                        $(fields.push(DebugField::Node($child.as_ref()));)*
                        $(fields.push(DebugField::List($list));)?
                        stringify!($variant)
                    })*
                })
            }
        }

        impl Drop for $name {
            fn drop(&mut self) {
                fn detach(node: &mut $name, pending: &mut Vec<$name>) {
                    let mut nested = false;
                    node.for_each_child_rev(|child| {
                        child.for_each_child_rev(|_| nested = true);
                    });
                    if nested {
                        node.for_each_child_mut_rev(|child| pending.push(std::mem::replace(child, $name::Bool(false))));
                    }
                }
                let mut pending = Vec::new();
                detach(self, &mut pending);
                while let Some(mut node) = pending.pop() {
                    detach(&mut node, &mut pending);
                }
            }
        }
    };
}

expression_variants!(define_cache_exp [Exp, Sym, |value: &Sym| value.id, |value: &u32| Sym::from_u32(*value)], u32, u32, Member);
expression_variants!(define_cache_exp [AssumeExp, Loc<String>, Loc::clone, Loc::clone], Loc<String>, u32, Member);
