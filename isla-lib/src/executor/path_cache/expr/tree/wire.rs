//! 路径缓存表达式的 JSON 与 bincode 布局。只在表达式节点之间使用工作栈，
//! 普通负载继续由各自的 Serde 实现处理。

use super::*;
use serde::de::{self, DeserializeOwned, SeqAccess, Visitor};
use serde::ser::{self, SerializeTuple};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::value::RawValue;

macro_rules! define_tag {
    ([] $($index:literal $variant:ident ($($field:ident: $ty:ty),*) [$($child:ident),*] $(($list:ident))?;)*) => {
        #[derive(Clone, Copy)]
        #[repr(u32)]
        enum Tag {
            $($variant = $index,)*
        }

        impl Tag {
            fn from_index(index: u32) -> Option<Self> {
                match index {
                    $($index => Some(Self::$variant),)*
                    _ => None,
                }
            }

            fn from_name(name: &str) -> Option<Self> {
                match name {
                    $(stringify!($variant) => Some(Self::$variant),)*
                    _ => None,
                }
            }

            fn json_prefix(self) -> &'static str {
                match self {
                    $(Self::$variant => concat!("{\"", stringify!($variant), "\":"),)*
                }
            }
        }
    }
}
expression_variants!(define_tag [], (), (), ());

trait Input {
    type Error: de::Error;
    fn tag(&mut self) -> Result<Tag, Self::Error>;
    fn field<T: DeserializeOwned>(&mut self) -> Result<T, Self::Error>;
    fn punctuation(&mut self, token: u8) -> Result<(), Self::Error>;
    fn begin_list(&mut self) -> Result<Option<usize>, Self::Error>;
    fn at_list_end(&mut self) -> bool;
}

struct JsonInput<'a>(&'a str);

impl Input for JsonInput<'_> {
    type Error = StringError;

    fn tag(&mut self) -> Result<Tag, Self::Error> {
        self.punctuation(b'{')?;
        let name: String = self.field()?;
        self.punctuation(b':')?;
        Tag::from_name(&name).ok_or_else(|| de::Error::custom(format_args!("未知表达式变体 {name}")))
    }

    fn field<T: DeserializeOwned>(&mut self) -> Result<T, Self::Error> {
        let mut values = serde_json::Deserializer::from_str(self.0).into_iter::<T>();
        let value = values.next().ok_or_else(|| de::Error::custom("表达式字段提前结束"))??;
        self.0 = &self.0[values.byte_offset()..];
        Ok(value)
    }

    fn punctuation(&mut self, token: u8) -> Result<(), Self::Error> {
        self.0 = self.0.trim_start_matches([' ', '\n', '\r', '\t']);
        self.0 = self
            .0
            .strip_prefix(char::from(token))
            .ok_or_else(|| de::Error::custom(format_args!("表达式缺少分隔符 {}", char::from(token))))?;
        Ok(())
    }

    fn begin_list(&mut self) -> Result<Option<usize>, Self::Error> {
        self.punctuation(b'[')?;
        Ok(None)
    }

    fn at_list_end(&mut self) -> bool {
        self.0 = self.0.trim_start_matches([' ', '\n', '\r', '\t']);
        self.0.starts_with(']')
    }
}

#[derive(Debug)]
struct StringError(String);

impl fmt::Display for StringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for StringError {}
impl de::Error for StringError {
    fn custom<T: fmt::Display>(message: T) -> Self {
        Self(message.to_string())
    }
}
impl From<serde_json::Error> for StringError {
    fn from(error: serde_json::Error) -> Self {
        Self(error.to_string())
    }
}

struct BinaryInput<A>(A);
impl<'de, A: SeqAccess<'de>> Input for BinaryInput<A> {
    type Error = A::Error;

    fn tag(&mut self) -> Result<Tag, Self::Error> {
        let index = self.field()?;
        Tag::from_index(index).ok_or_else(|| de::Error::custom(format_args!("未知表达式变体索引 {index}")))
    }

    fn field<T: DeserializeOwned>(&mut self) -> Result<T, Self::Error> {
        self.0.next_element()?.ok_or_else(|| de::Error::custom("表达式字段提前结束"))
    }

    fn punctuation(&mut self, _: u8) -> Result<(), Self::Error> {
        Ok(())
    }

    fn begin_list(&mut self) -> Result<Option<usize>, Self::Error> {
        self.field().map(Some)
    }

    fn at_list_end(&mut self) -> bool {
        unreachable!("bincode 的参数列表具有长度字段")
    }
}

trait Output {
    type Error: ser::Error;
    const DELIMITERS: bool;
    fn tag(&mut self, tag: Tag) -> Result<(), Self::Error>;
    fn field<T: Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
    fn punctuation(&mut self, token: u8);
    fn begin_list(&mut self, len: usize) -> Result<(), Self::Error>;
}

#[derive(Default)]
struct JsonOutput(Vec<u8>);
impl Output for JsonOutput {
    type Error = serde_json::Error;
    const DELIMITERS: bool = true;

    fn tag(&mut self, tag: Tag) -> Result<(), Self::Error> {
        self.0.extend_from_slice(tag.json_prefix().as_bytes());
        Ok(())
    }

    fn field<T: Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        serde_json::to_writer(&mut self.0, value)
    }

    fn punctuation(&mut self, token: u8) {
        self.0.push(token);
    }

    fn begin_list(&mut self, _: usize) -> Result<(), Self::Error> {
        self.punctuation(b'[');
        Ok(())
    }
}

struct BinaryOutput<T>(T);
impl<T: SerializeTuple> Output for BinaryOutput<T> {
    type Error = T::Error;
    const DELIMITERS: bool = false;

    fn tag(&mut self, tag: Tag) -> Result<(), Self::Error> {
        self.field(&(tag as u32))
    }

    fn field<U: Serialize>(&mut self, value: &U) -> Result<(), Self::Error> {
        self.0.serialize_element(value)
    }

    fn punctuation(&mut self, _: u8) {}

    fn begin_list(&mut self, len: usize) -> Result<(), Self::Error> {
        self.field(&len)
    }
}

struct Arguments {
    tuple: bool,
    listed: bool,
    remaining: Option<usize>,
    comma: bool,
}

impl Arguments {
    fn next<I: Input>(&mut self, input: &mut I) -> Result<bool, I::Error> {
        let has_child = match &mut self.remaining {
            Some(left) if *left == 0 => false,
            Some(left) => {
                *left -= 1;
                true
            }
            None => !input.at_list_end(),
        };
        if has_child {
            if self.comma {
                input.punctuation(b',')?;
            }
            self.comma = true;
        } else {
            if self.listed {
                input.punctuation(b']')?;
            }
            if self.tuple {
                input.punctuation(b']')?;
            }
            input.punctuation(b'}')?;
        }
        Ok(has_child)
    }
}

enum WriteWork<'a, N> {
    Node(&'a N),
    Punctuation(u8),
}

macro_rules! define_wire {
    ([$name:ident, $header:ident]
        $($index:literal $variant:ident ($($field:ident: $ty:ty),*) [$($child:ident),*] $(($list:ident))?;)*
    ) => {
        enum $header {
            $($variant($($ty,)*),)*
        }

        impl $header {
            fn read<I: Input>(input: &mut I) -> Result<(Self, Arguments), I::Error> {
                match input.tag()? {
                    $(Tag::$variant => {
                        let fields = [$(stringify!($field),)* $(stringify!($child),)* $(stringify!($list),)?].len();
                        let tuple = fields > 1;
                        if tuple {
                            input.punctuation(b'[')?;
                        }
                        let mut comma = false;
                        let header = Self::$variant($({
                            if comma {
                                input.punctuation(b',')?;
                            }
                            comma = true;
                            input.field::<$ty>()?
                        },)*);
                        let listed = false $(|| child_type!(@value $list, true))?;
                        let mut remaining = Some(0usize $(+ child_type!(@value $child, 1))*);
                        $(
                            let _ = stringify!($list);
                            if comma {
                                input.punctuation(b',')?;
                            }
                            remaining = input.begin_list()?;
                            comma = false;
                        )?
                        Ok((header, Arguments { tuple, listed, remaining, comma }))
                    })*
                }
            }

            fn build(self, mut children: std::vec::Drain<'_, $name>) -> $name {
                match self {
                    $(Self::$variant($($field,)*) => $name::$variant(
                        $($field,)*
                        $(Box::new(child_type!(@value $child, children.next().unwrap())),)*
                        $(child_type!(@value $list, children.collect()),)?
                    ),)*
                }
            }
        }

        impl $name {
            fn read_wire<I: Input>(input: &mut I) -> Result<Self, I::Error> {
                let mut pending: Vec<($header, Arguments, usize)> = Vec::new();
                let mut results = Vec::new();
                loop {
                    let (mut header, mut arguments) = $header::read(input)?;
                    let mut base = results.len();
                    while !arguments.next(input)? {
                        let node = header.build(results.drain(base..));
                        let Some(parent) = pending.pop() else {
                            return Ok(node);
                        };
                        results.push(node);
                        (header, arguments, base) = parent;
                    }
                    pending.push((header, arguments, base));
                }
            }

            fn write_wire<O: Output>(&self, output: &mut O) -> Result<(), O::Error> {
                let mut first = Some(WriteWork::Node(self));
                let mut pending = Vec::new();
                while let Some(work) = first.take().or_else(|| pending.pop()) {
                    let node = match work {
                        WriteWork::Node(node) => node,
                        WriteWork::Punctuation(token) => {
                            output.punctuation(token);
                            continue;
                        }
                    };
                    match node {
                        $(Self::$variant($($field,)* $($child,)* $($list,)?) => {
                            output.tag(Tag::$variant)?;
                            let fields = [$(stringify!($field),)* $(stringify!($child),)* $(stringify!($list),)?].len();
                            let tuple = fields > 1;
                            if tuple {
                                output.punctuation(b'[');
                            }
                            let mut comma = false;
                            $(
                                if comma {
                                    output.punctuation(b',');
                                }
                                comma = true;
                                output.field($field)?;
                            )*
                            let list: Option<&[Self]> = [$($list.as_slice())?].into_iter().next();
                            if let Some(list) = list {
                                if comma {
                                    output.punctuation(b',');
                                }
                                output.begin_list(list.len())?;
                                comma = false;
                            }
                            let fixed = [$($child.as_ref()),*];
                            if O::DELIMITERS {
                                pending.push(WriteWork::Punctuation(b'}'));
                                if tuple {
                                    pending.push(WriteWork::Punctuation(b']'));
                                }
                                if list.is_some() {
                                    pending.push(WriteWork::Punctuation(b']'));
                                }
                            }
                            let mut following = false;
                            for child in fixed.into_iter().chain(list.into_iter().flatten()).rev() {
                                if O::DELIMITERS && following {
                                    pending.push(WriteWork::Punctuation(b','));
                                }
                                pending.push(WriteWork::Node(child));
                                following = true;
                            }
                            if O::DELIMITERS && comma && following {
                                pending.push(WriteWork::Punctuation(b','));
                            }
                        })*
                    }
                }
                Ok(())
            }
        }

        impl Serialize for $name {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                if serializer.is_human_readable() {
                    let mut output = JsonOutput::default();
                    self.write_wire(&mut output).map_err(ser::Error::custom)?;
                    let text = String::from_utf8(output.0).expect("Serde JSON 必须输出 UTF-8");
                    RawValue::from_string(text).map_err(ser::Error::custom)?.serialize(serializer)
                } else {
                    // bincode 的元组没有长度前缀，枚举索引和 Vec 长度由 write_wire 写入。
                    let mut output = BinaryOutput(serializer.serialize_tuple(0)?);
                    self.write_wire(&mut output)?;
                    output.0.end()
                }
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                if deserializer.is_human_readable() {
                    let text = Box::<RawValue>::deserialize(deserializer)?;
                    let mut input = JsonInput(text.get());
                    let node = Self::read_wire(&mut input).map_err(de::Error::custom)?;
                    if !input.0.trim().is_empty() {
                        return Err(de::Error::custom("表达式后仍有 JSON 数据"));
                    }
                    Ok(node)
                } else {
                    struct ExpressionVisitor;
                    impl<'de> Visitor<'de> for ExpressionVisitor {
                        type Value = $name;
                        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                            f.write_str("一个 bincode 缓存表达式")
                        }
                        fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
                            $name::read_wire(&mut BinaryInput(seq))
                        }
                    }
                    // 无前缀的 bincode 元组允许访问者读完一棵表达式即返回。
                    deserializer.deserialize_tuple(usize::MAX, ExpressionVisitor)
                }
            }
        }
    }
}

expression_variants!(define_wire [Exp, ExpHeader], u32, u32, Member);
expression_variants!(define_wire [AssumeExp, AssumeHeader], Loc<String>, u32, Member);
