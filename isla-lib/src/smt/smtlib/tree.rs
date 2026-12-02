use std::fmt::{self, Debug, Write};

// 缓存 bincode 变体索引与 JSON 名称是线上格式的一部分。
// 括号内为普通负载，方括号内为固定子项，最后的括号标记可变参数列表。
macro_rules! expression_variants {
    ($expand:ident [$($context:tt)*], $var:ty, $function:ty, $member:ty) => {
        $expand! {
            [$($context)*]
            0 Var (value: $var) [];
            1 Bits (bits: Vec<bool>) [];
            2 Bits64 (bits: B64) [];
            3 Enum (member: $member) [];
            4 Bool (value: bool) [];
            5 Eq () [a, b];
            6 Neq () [a, b];
            7 And () [a, b];
            8 Or () [a, b];
            9 Not () [a];
            10 Bvnot () [a];
            11 Bvand () [a, b];
            12 Bvor () [a, b];
            13 Bvxor () [a, b];
            14 Bvnand () [a, b];
            15 Bvnor () [a, b];
            16 Bvxnor () [a, b];
            17 Bvneg () [a];
            18 Bvadd () [a, b];
            19 Bvsub () [a, b];
            20 Bvmul () [a, b];
            21 Bvudiv () [a, b];
            22 Bvsdiv () [a, b];
            23 Bvurem () [a, b];
            24 Bvsrem () [a, b];
            25 Bvsmod () [a, b];
            26 Bvult () [a, b];
            27 Bvslt () [a, b];
            28 Bvule () [a, b];
            29 Bvsle () [a, b];
            30 Bvuge () [a, b];
            31 Bvsge () [a, b];
            32 Bvugt () [a, b];
            33 Bvsgt () [a, b];
            34 Extract (high: u32, low: u32) [a];
            35 ZeroExtend (count: u32) [a];
            36 SignExtend (count: u32) [a];
            37 Bvshl () [a, b];
            38 Bvlshr () [a, b];
            39 Bvashr () [a, b];
            40 Concat () [a, b];
            41 Ite () [guard, a, b];
            42 App (function: $function) [] (args);
            43 Select () [array, index];
            44 Store () [array, index, value];
            45 Distinct () [] (args);
            46 FPConstant (value: FPConstant, exponent: u32, significand: u32) [];
            47 FPRoundingMode (mode: FPRoundingMode) [];
            48 FPUnary (op: FPUnary) [a];
            49 FPRoundingUnary (op: FPRoundingUnary) [mode, a];
            50 FPBinary (op: FPBinary) [a, b];
            51 FPRoundingBinary (op: FPRoundingBinary) [mode, a, b];
            52 FPfma () [mode, a, b, c];
        }
    };
}
pub(crate) use expression_variants;

enum FoldWork<'a, N> {
    Visit(&'a N),
    Finish(&'a N, usize),
}

pub(crate) struct FoldChildren<'work, 'a, N>(&'work mut Vec<FoldWork<'a, N>>);

impl<'a, N> FoldChildren<'_, 'a, N> {
    #[inline]
    pub(crate) fn push(&mut self, child: &'a N) {
        self.0.push(FoldWork::Visit(child));
    }
}

/// 子项结果依次放在同一结果栈的末尾，父节点按操作数次序取走这些值。
pub(crate) fn try_fold<'a, N, T, E>(
    node: &'a N,
    resolve: impl Fn(&'a N) -> &'a N,
    visit_children_rev: impl Fn(&'a N, &mut FoldChildren<'_, 'a, N>),
    mut finish: impl FnMut(&'a N, std::vec::Drain<'_, T>) -> Result<T, E>,
) -> Result<T, E> {
    let mut pending = Vec::new();
    let mut results = Vec::new();
    let mut work = FoldWork::Visit(node);
    loop {
        let (node, base) = match work {
            FoldWork::Visit(node) => {
                let node = resolve(node);
                let start = pending.len();
                visit_children_rev(node, &mut FoldChildren(&mut pending));
                if pending.len() > start {
                    let last = pending.pop().unwrap();
                    pending.insert(start, FoldWork::Finish(node, results.len()));
                    work = last;
                    continue;
                }
                (node, results.len())
            }
            FoldWork::Finish(node, base) => (node, base),
        };
        let result = finish(node, results.drain(base..))?;
        match pending.pop() {
            Some(next) => {
                results.push(result);
                work = next;
            }
            None => return Ok(result),
        }
    }
}

macro_rules! child_type {
    ($field:ident, $ty:ty) => {
        $ty
    };
    (@value $field:ident, $value:expr) => {
        $value
    };
}
pub(crate) use child_type;

pub(crate) enum DebugField<'a, N> {
    Value(&'a dyn Debug),
    Node(&'a N),
    List(&'a [N]),
}

pub(crate) fn debug_tree<'a, N>(
    root: &'a N,
    f: &mut fmt::Formatter<'_>,
    fields: impl Fn(&'a N, &mut Vec<DebugField<'a, N>>) -> &'static str,
) -> fmt::Result {
    enum Work<'a, N> {
        Field(DebugField<'a, N>),
        Comma(bool),
        Close(char),
    }

    let pretty = f.alternate();
    let mut pending = vec![(Work::Field(DebugField::Node(root)), 0)];
    let mut arguments = Vec::new();
    while let Some((work, depth)) = pending.pop() {
        let (open, close) = match work {
            Work::Field(DebugField::Node(node)) => {
                if pretty {
                    indent(f, depth)?;
                }
                f.write_str(fields(node, &mut arguments))?;
                ('(', ')')
            }
            Work::Field(DebugField::List(nodes)) => {
                if pretty {
                    indent(f, depth)?;
                }
                arguments.extend(nodes.iter().map(DebugField::Node));
                ('[', ']')
            }
            Work::Field(DebugField::Value(value)) => {
                if pretty {
                    debug_indented(value, f, depth)?;
                } else {
                    value.fmt(f)?;
                }
                continue;
            }
            Work::Comma(last) => {
                if pretty {
                    f.write_str(",\n")?;
                } else if !last {
                    f.write_str(", ")?;
                }
                continue;
            }
            Work::Close(close) => {
                if pretty {
                    indent(f, depth)?;
                }
                f.write_char(close)?;
                continue;
            }
        };
        f.write_char(open)?;
        if arguments.is_empty() {
            f.write_char(close)?;
            continue;
        }
        if pretty {
            f.write_char('\n')?;
        }
        pending.push((Work::Close(close), depth));
        for (index, argument) in arguments.drain(..).rev().enumerate() {
            if !pretty || !matches!(argument, DebugField::Value(_)) {
                pending.push((Work::Comma(index == 0), depth + 1));
            }
            pending.push((Work::Field(argument), depth + 1));
        }
    }
    Ok(())
}

fn indent(out: &mut impl Write, depth: usize) -> fmt::Result {
    const SPACES: &str = "                                                                ";
    for _ in 0..depth / 16 {
        out.write_str(SPACES)?;
    }
    out.write_str(&SPACES[..4 * (depth % 16)])
}

fn debug_indented(value: &dyn Debug, f: &mut fmt::Formatter<'_>, depth: usize) -> fmt::Result {
    struct Indented<'a, 'b> {
        formatter: &'a mut fmt::Formatter<'b>,
        depth: usize,
        line_start: bool,
    }
    impl Write for Indented<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            for line in text.split_inclusive('\n') {
                if self.line_start {
                    indent(self.formatter, self.depth)?;
                }
                self.formatter.write_str(line)?;
                self.line_start = line.ends_with('\n');
            }
            Ok(())
        }
    }

    // Formatter 没有单独公开 Debug 的十六进制标志。
    #[allow(deprecated)]
    let flags = f.flags();
    let width = f.width();
    let precision = f.precision();
    let mut out = Indented { formatter: f, depth, line_start: true };
    macro_rules! format_value {
        ($sign:literal, $zero:literal, $hex:literal) => {
            match (width, precision) {
                (Some(width), Some(precision)) => write!(
                    out,
                    concat!("{:", $sign, "#", $zero, "width$.precision$", $hex, "?}"),
                    value,
                    width = width,
                    precision = precision
                ),
                (Some(width), None) => {
                    write!(out, concat!("{:", $sign, "#", $zero, "width$", $hex, "?}"), value, width = width)
                }
                (None, Some(precision)) => write!(
                    out,
                    concat!("{:", $sign, "#", $zero, ".precision$", $hex, "?}"),
                    value,
                    precision = precision
                ),
                (None, None) => write!(out, concat!("{:", $sign, "#", $zero, $hex, "?}"), value),
            }
        };
    }
    macro_rules! format_radix {
        ($sign:literal, $zero:literal) => {
            match flags & 0b11_0000 {
                0b01_0000 => format_value!($sign, $zero, "x"),
                0b10_0000 => format_value!($sign, $zero, "X"),
                _ => format_value!($sign, $zero, ""),
            }
        };
    }
    match flags & 0b1011 {
        0b0001 => format_radix!("+", ""),
        0b0010 => format_radix!("-", ""),
        0b1000 => format_radix!("", "0"),
        0b1001 => format_radix!("+", "0"),
        0b1010 => format_radix!("-", "0"),
        _ => format_radix!("", ""),
    }?;
    out.write_str(",\n")
}
