//! What stands one after the other in a packet, a frame or a message, and how it becomes Lean: a structure with what a value says of its
//! own, and how it is written (`Net.Codec`). The notations that draw such things come to this form.
//!
//! A field is in Lean as it is in the text, but for those that say nothing: one that always has the same value, and one that the others
//! determine, as the number of the bytes behind it. How many bytes a number of variable length takes is a choice, so such a number is
//! in Lean also when the others determine its value.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::lean::{bracketed, comment, name, shown};

/// Something in Lean over the fields of a value, whose names stand between braces: `{token}.size`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expression(pub String);

/// Where the bytes of a field end.
#[derive(Clone, Debug)]
pub enum Size {
    /// After as many.
    Is(Expression),
    /// After as many, or at the end when nobody says how many.
    UpTo(Expression),
    /// At the end of what it is in.
    Rest,
}

/// What a field is.
#[derive(Clone, Debug)]
pub enum Kind {
    /// So many bits. One of them is a `Bool`, up to 32 are a number, and more are bytes.
    Bits(u64),
    /// QUIC's numbers of variable length, and those that have to be as short as they can.
    Variable,
    Least,
    /// Bytes, and the least and the most of them.
    Bytes(Size, u64, Option<u64>),
    /// Another structure by its name in Lean, how many bytes it has where these are always as many, and whether it says where it ends.
    Structure(String, Option<u64>, Shape),
    /// Several of them, and how many.
    Many(Box<Kind>, Size),
    /// One with bytes behind it up to a multiple of so many, and whether these can be missing at the end.
    Padded(Box<Kind>, u64, bool),
    /// One that is there when there are bytes for it.
    Maybe(Box<Kind>),
}

/// What a field says.
#[derive(Clone, Debug)]
pub enum Role {
    /// Something of its own, which is this when nobody says anything else.
    Own(Option<Expression>),
    /// Nothing: it always has this value.
    Constant(u64),
    /// Nothing: the others say this.
    Determined(Expression),
}

#[derive(Clone, Debug)]
pub struct Field {
    /// Its name in the text, and in Lean.
    pub said: String,
    pub name: String,
    pub kind: Kind,
    pub role: Role,
    /// When it is there, by what is read before it.
    pub when: Option<Expression>,
    /// The first and the last value that it can have.
    pub range: Option<(u64, u64)>,
    pub doc: String,
}

/// What stands before or behind something else.
#[derive(Clone, Debug)]
pub enum Node {
    /// Fields that are parts of one number, the first one with the most significant bits.
    Group(Vec<Field>, On),
    Alone(Field),
    /// What has so many bytes together.
    Sized(Expression, Vec<Node>),
    /// What stands behind a field that counts its bytes, those of the field itself and so many before that.
    Counting(Field, u64, Vec<Node>),
}

/// How the number is written that a group is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum On {
    Bytes(u64),
    Least,
}

/// A structure as it is written.
pub struct Layout {
    pub name: String,
    /// Where it is, how the text draws it, and what is said of fields that Lean does not have.
    pub doc: String,
    pub drawing: Vec<String>,
    pub more: String,
    pub nodes: Vec<Node>,
    /// What who reads it has to know, with the types in Lean.
    pub known: Vec<(String, String)>,
}

/// Whether what is written says where it ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Codec,
    /// It goes to the end.
    Whole,
    /// Some values do.
    Part,
}

/// How something is written, and what is read.
struct Piece {
    codec: String,
    shape: Shape,
    read: Read,
}

/// What is read, as it is nested in pairs.
enum Read {
    /// A field, by its number.
    Field(usize),
    /// A constant.
    Nothing,
    All(Vec<Read>),
}

/// The fields of a structure, in the order of the text.
struct Writer<'a>(Vec<&'a Field>);

impl Expression {
    /// With each field as `shown` has it.
    fn with(&self, shown: &dyn Fn(&str) -> String) -> String {
        let mut out = String::new();
        for (i, part) in self.0.split('{').enumerate() {
            match part.split_once('}').filter(|_| i > 0) {
                Some((field, behind)) => out = out + &shown(field) + behind,
                None => out += part,
            }
        }
        out
    }

    /// Where the fields are read, or stand in the structure, already.
    fn alone(&self) -> String {
        self.with(&name)
    }

    /// The fields in it.
    fn fields(&self) -> impl Iterator<Item = &str> {
        self.0.split('{').skip(1).filter_map(|part| Some(part.split_once('}')?.0))
    }
}

impl Shape {
    fn word(self) -> &'static str {
        match self {
            Shape::Codec => "Codec",
            Shape::Whole => "Whole",
            Shape::Part => "Part",
        }
    }
}

impl Read {
    /// One thing and what is behind it.
    fn pair(self, behind: Read) -> Read {
        let mut all = vec![self];
        match behind {
            Read::All(rest) => all.extend(rest),
            own => all.push(own),
        }
        Read::All(all)
    }

    /// The pairs, with what `shown` has for each field.
    fn shown(&self, shown: &dyn Fn(usize) -> String) -> String {
        match self {
            Read::Field(own) => shown(*own),
            Read::Nothing => "()".into(),
            Read::All(all) => {
                let all: Vec<String> = all.iter().map(|own| own.shown(shown)).collect();
                format!("({})", all.join(", "))
            }
        }
    }
}

impl Field {
    /// Its type in Lean.
    fn of(&self) -> String {
        let of = self.kind.of();
        if self.when.is_some() { format!("Option {}", bracketed(&of)) } else { of }
    }

    /// Whether Lean has it.
    pub fn is_own(&self) -> bool {
        matches!(self.role, Role::Own(_))
    }
}

impl Kind {
    fn of(&self) -> String {
        match self {
            Kind::Bits(1) => "Bool".into(),
            Kind::Bits(bits) if *bits > 32 => "Bytes".into(),
            Kind::Bits(_) | Kind::Least => "Nat".into(),
            Kind::Bytes(..) => "Bytes".into(),
            Kind::Variable => "VarInt".into(),
            Kind::Structure(path, ..) => path.clone(),
            Kind::Many(one, _) => format!("List {}", bracketed(&one.of())),
            Kind::Padded(one, ..) => format!("Padded {}", bracketed(&one.of())),
            Kind::Maybe(one) => format!("Option {}", bracketed(&one.of())),
        }
    }

    /// How many bytes a value has that is called `own`.
    fn size(&self, own: &str) -> Result<String> {
        Ok(match self {
            Kind::Bits(bits) if bits % 8 == 0 => (bits / 8).to_string(),
            Kind::Structure(_, Some(bytes), _) => bytes.to_string(),
            Kind::Variable => format!("{own}.bytes"),
            Kind::Bytes(..) | Kind::Structure(..) => format!("{own}.size"),
            Kind::Many(one, _) => match one.size("own")?.parse::<u64>() {
                Ok(bytes) => format!("{bytes} * {own}.length"),
                Err(_) => format!("({own}.map (·.size)).sum"),
            },
            Kind::Bits(_) | Kind::Least | Kind::Padded(..) | Kind::Maybe(_) => {
                bail!("nobody asks for the size of {self:?}")
            }
        })
    }

    /// How a value is written, and whether that says where it ends.
    fn codec(&self) -> Result<(String, Shape)> {
        Ok(match self {
            Kind::Bits(bits) => {
                ensure!(bits % 8 == 0, "{bits} bits are no bytes");
                let word = if *bits > 32 { "bytes" } else { "number" };
                (format!("(Codec.{word} {})", bits / 8), Shape::Codec)
            }
            Kind::Variable => ("VarInt.codec".into(), Shape::Codec),
            Kind::Least => ("VarInt.least".into(), Shape::Codec),
            Kind::Structure(path, _, shape) => (format!("{path}.codec"), *shape),
            Kind::Bytes(size, least, most) => {
                let (codec, shape) = match size {
                    Size::Is(size) => (format!("(Codec.bytes {})", bracketed(&size.alone())), Shape::Codec),
                    Size::UpTo(size) => (format!("(Part.upTo {})", bracketed(&size.alone())), Shape::Part),
                    Size::Rest => ("Whole.rest".to_string(), Shape::Whole),
                };
                let is_right = match (least, most) {
                    (0, None) => return Ok((codec, shape)),
                    (0, Some(most)) => format!("·.size ≤ {most}"),
                    (least, None) => format!("{least} ≤ ·.size"),
                    (least, Some(most)) => format!("fun bytes => {least} ≤ bytes.size ∧ bytes.size ≤ {most}"),
                };
                (format!("({codec}.only ({is_right}) .length)"), shape)
            }
            Kind::Padded(one, to, can_miss) => {
                let (codec, shape) = one.codec()?;
                ensure!(shape == Shape::Codec, "nobody knows where what is padded ends");
                (format!("({codec}.padded {to} {can_miss})"), Shape::Part)
            }
            Kind::Maybe(one) => {
                let (codec, shape) = one.codec()?;
                ensure!(shape == Shape::Codec, "nobody knows whether something is there");
                (format!("{codec}.orNothing"), Shape::Whole)
            }
            Kind::Many(one, size) => {
                let (one, shape) = one.codec()?;
                match (size, shape) {
                    (Size::Is(size), Shape::Codec) => {
                        (format!("({one}.times {})", bracketed(&size.alone())), Shape::Codec)
                    }
                    (Size::Rest, Shape::Codec) => (format!("(Whole.many {one})"), Shape::Whole),
                    (Size::Rest, Shape::Part) => (format!("(Part.many {one})"), Shape::Whole),
                    _ => bail!("nobody says where one of several ends"),
                }
            }
        })
    }
}

impl Node {
    /// The fields in it, in their order.
    pub fn fields(&self) -> Vec<&Field> {
        match self {
            Node::Group(fields, _) => fields.iter().collect(),
            Node::Alone(field) => vec![field],
            Node::Sized(_, nodes) | Node::Counting(_, _, nodes) => {
                nodes.iter().flat_map(Node::fields).collect()
            }
        }
    }

    pub fn fields_mut(&mut self) -> Vec<&mut Field> {
        match self {
            Node::Group(fields, _) => fields.iter_mut().collect(),
            Node::Alone(field) => vec![field],
            Node::Sized(_, nodes) | Node::Counting(_, _, nodes) => {
                nodes.iter_mut().flat_map(Node::fields_mut).collect()
            }
        }
    }

    /// How many bytes it has, by the fields of a value.
    fn size(&self) -> Result<String> {
        let when = |field: &Field, bytes: u64| format!("(bif {{{}}}.isSome then {bytes} else 0)", field.name);
        Ok(match self {
            Node::Sized(size, _) => size.0.clone(),
            Node::Group(fields, On::Bytes(bytes)) => match &fields[0].when {
                Some(_) => when(&fields[0], *bytes),
                None => bytes.to_string(),
            },
            Node::Group(_, On::Least) => bail!("nobody asks for the size of a type"),
            Node::Counting(field, ..) => bail!("{} says the size itself", field.said),
            Node::Alone(field) => match (&field.when, &field.kind) {
                (None, kind) => kind.size(&format!("{{{}}}", field.name))?,
                (Some(_), Kind::Bits(bits)) => when(field, bits / 8),
                (Some(_), kind) => bail!("nobody asks for the size of {kind:?} that can be missing"),
            },
        })
    }

    /// How many bytes it has, by what is read before it.
    fn room(&self) -> Result<Expression> {
        match self {
            Node::Alone(Field { kind: Kind::Bytes(Size::Is(size), ..), when: None, .. }) => Ok(size.clone()),
            Node::Alone(Field { kind: Kind::Bits(bits), when: None, .. }) => {
                Ok(Expression((bits / 8).to_string()))
            }
            _ => bail!("nobody says where what is before it ends"),
        }
    }
}

/// How many bytes these have together: `{push_id}.bytes + {encoded_field_section}.size`.
pub fn size(nodes: &[Node]) -> Result<Expression> {
    let sizes: Vec<String> = nodes.iter().map(Node::size).collect::<Result<_>>()?;
    let (always, others): (Vec<&String>, Vec<&String>) =
        sizes.iter().partition(|own| own.parse::<u64>().is_ok());
    let always: u64 = always.iter().filter_map(|own| own.parse::<u64>().ok()).sum();
    let always = (always > 0 || others.is_empty()).then(|| always.to_string());
    Ok(Expression(always.iter().chain(others).map(String::as_str).collect::<Vec<_>>().join(" + ")))
}

impl Writer<'_> {
    fn read(&self, field: &Field) -> Read {
        match field.role {
            Role::Constant(_) => Read::Nothing,
            _ => Read::Field(self.0.iter().position(|own| std::ptr::eq(*own, field)).unwrap_or(usize::MAX)),
        }
    }

    /// What is written one after the other, in lines behind `indent` spaces.
    fn all(&self, nodes: &[Node], indent: usize) -> Result<Piece> {
        let Some((first, rest)) = nodes.split_first() else {
            return Ok(Piece { codec: "Codec.nothing".into(), shape: Shape::Codec, read: Read::Nothing });
        };
        let own = self.one(first, indent)?;
        if rest.is_empty() {
            return Ok(own);
        }
        let behind = self.all(rest, indent)?;
        let word = match (own.shape, behind.shape) {
            (Shape::Codec, Shape::Codec) => "and",
            (Shape::Codec, Shape::Whole) => "andAll",
            (Shape::Codec, Shape::Part) => "andPart",
            // The first one ends where the last bytes begin.
            (Shape::Whole, Shape::Codec) => {
                let [last] = rest else { bail!("several fields stand behind one without an end") };
                let codec = format!(
                    "{}.ending {} {}.whole",
                    own.codec,
                    bracketed(&last.room()?.alone()),
                    behind.codec
                );
                return Ok(Piece { codec, shape: Shape::Whole, read: own.read.pair(behind.read) });
            }
            _ => bail!("nobody says where a field ends"),
        };
        let read = match own.read {
            Read::Nothing => "_".into(),
            _ => own.read.shown(&|field| name(&self.0[field].name)),
        };
        let codec = format!("{}.{word} fun {read} =>\n{:indent$}{}", own.codec, "", behind.codec);
        Ok(Piece { codec, shape: behind.shape, read: own.read.pair(behind.read) })
    }

    fn one(&self, node: &Node, indent: usize) -> Result<Piece> {
        match node {
            Node::Alone(field) => {
                let (mut codec, shape) = field.kind.codec().with_context(|| field.said.clone())?;
                if let Some((first, last)) = field.range {
                    let own = if matches!(field.kind, Kind::Variable) { "own.value" } else { "own" };
                    let is = match first == last {
                        true => format!("{own} = {first:#04x}"),
                        false => format!("{first:#04x} ≤ {own} ∧ {own} ≤ {last:#04x}"),
                    };
                    codec = format!("({codec}.only (fun own => {is}) .value)");
                }
                if let Role::Constant(value) = field.role {
                    codec = format!("({codec}.constant {value:#04x})");
                }
                if let Some(when) = &field.when {
                    ensure!(shape == Shape::Codec, "{} can be missing, and has no end", field.said);
                    codec = format!("({codec}.when {})", bracketed(&when.alone()));
                }
                let codec = format!("({codec}.called \"{}\")", field.said);
                Ok(Piece { codec, shape, read: self.read(field) })
            }
            Node::Sized(size, nodes) => {
                let Piece { codec, shape, read } = self.all(nodes, indent + 2)?;
                let whole = if shape == Shape::Whole { "" } else { ".whole" };
                let size = bracketed(&size.alone());
                let codec = match &nodes[..] {
                    [_] => format!("({codec}{whole}.sized {size})"),
                    _ => format!("((\n{:indent$}  {codec}){whole}.sized {size})", ""),
                };
                Ok(Piece { codec, shape: Shape::Codec, read })
            }
            Node::Counting(field, before, nodes) => {
                let Kind::Bits(bits) = field.kind else { bail!("{} is no number", field.said) };
                let own = bits / 8;
                let Piece { codec, shape, read } = self.all(nodes, indent + 2)?;
                let whole = if shape == Shape::Whole { "" } else { ".whole" };
                let codec = match &nodes[..] {
                    [_] => format!("{codec}{whole}"),
                    _ => format!("(\n{:indent$}  {codec}){whole}", ""),
                };
                let codec = format!("({codec}.counting \"{}\" {own} {})", field.said, before + own);
                Ok(Piece { codec, shape: Shape::Codec, read })
            }
            Node::Group(fields, on) => {
                let bits = |field: &Field| {
                    let Kind::Bits(bits) = field.kind else { bail!("{} is a part of a byte", field.said) };
                    let own = if bits == 1 { "Bits.flag".into() } else { format!("(Bits.number {bits})") };
                    let own = match field.role {
                        Role::Constant(value) if bits == 1 => format!("({own}.constant {})", value == 1),
                        Role::Constant(value) => format!("({own}.constant {value})"),
                        _ => own,
                    };
                    Ok(format!("({own}.called \"{}\")", field.said))
                };
                let own: Vec<String> = fields.iter().map(bits).collect::<Result<_>>()?;
                let on = match on {
                    On::Bytes(bytes) => format!("(Codec.number {bytes})"),
                    On::Least => "VarInt.least".into(),
                };
                let behind = |rest: String, own: &String| format!("({own}.and {rest})");
                let (last, before) = own.split_last().context("a number without parts")?;
                let mut codec = format!("({}.on {on})", before.iter().rev().fold(last.clone(), behind));
                if let Some(when) = &fields[0].when {
                    let is_same = fields.iter().all(|field| field.when == fields[0].when);
                    ensure!(is_same && fields.len() == 2, "some parts of a number can be missing");
                    codec = format!("({codec}.when {}).apart", bracketed(&when.alone()));
                }
                let read = Read::All(fields.iter().map(|field| self.read(field)).collect());
                Ok(Piece { codec, shape: Shape::Codec, read })
            }
        }
    }
}

impl Layout {
    fn fields(&self) -> Vec<&Field> {
        self.nodes.iter().flat_map(Node::fields).collect()
    }

    /// Whether what is written says where it ends.
    pub fn shape(&self) -> Result<Shape> {
        Ok(Writer(self.fields()).all(&self.nodes, 2)?.shape)
    }

    /// How many bytes a value has, as a function.
    pub fn size(&self) -> Result<String> {
        let own = &self.name;
        let size = size(&self.nodes)?.with(&|field| format!("x.{}", name(field)));
        Ok(format!("\n/-- How many bytes a value has. -/\ndef {own}.size (x : {own}) : Nat :=\n  {size}\n"))
    }

    /// The structure, and how it is written.
    pub fn lean(&self) -> Result<String> {
        let own = &self.name;
        let fields = self.fields();
        let mut names = BTreeSet::new();
        for field in fields.iter().filter(|field| !matches!(field.role, Role::Constant(_))) {
            ensure!(names.insert(&field.name), "two fields are called {}", field.name);
        }
        let mut out = format!("\n{}structure {own} where\n", shown(&self.doc, &self.drawing, &self.more));
        for field in in_lean(&fields)? {
            if !field.doc.is_empty() {
                out += &comment(&field.doc, 2);
            }
            let default = match &field.role {
                Role::Own(Some(own)) => format!(" := {}", own.alone()),
                _ => String::new(),
            };
            let _ = writeln!(out, "  {} : {}{default}", name(&field.name), field.of());
        }
        out += "deriving DecidableEq, Repr\n";
        let writer = Writer(fields);
        let Piece { codec, shape, read } = writer.all(&self.nodes, 2)?;
        let fields = &writer.0;
        let names = |is_it: &dyn Fn(&Field) -> bool| -> Vec<String> {
            fields.iter().filter(|field| is_it(field)).map(|field| name(&field.name)).collect()
        };
        let pattern = read.shown(&|field| name(&fields[field].name));
        // What each field is, from a value.
        let of_value = |field: &str| format!("x.{}", name(field));
        let all = read.shown(&|field| match &fields[field].role {
            Role::Determined(expression) => expression.with(&of_value),
            _ => of_value(&fields[field].name),
        });
        let to = match &names(&Field::is_own)[..] {
            [] => "{}".to_string(),
            own => format!("{{ {} }}", own.join(", ")),
        };
        let determined = names(&|field| matches!(field.role, Role::Determined(_)));
        let (word, more) = match &determined[..] {
            [] => ("as", String::new()),
            own => {
                let these = if let [one] = own { one.clone() } else { format!("({})", own.join(", ")) };
                let same = "by dsimp only at h; cases h; rfl";
                ("without", format!("\n    (fun {pattern} => {these})\n    (fun {pattern} h => {same})"))
            }
        };
        let known: String = self.known.iter().map(|(own, of)| format!(" ({} : {of})", name(own))).collect();
        let doc = comment(&format!("How {own} is written."), 0);
        let body = format!("  ({codec}).{word}\n    (fun {pattern} => {to})\n    (fun x => {all}){more}");
        let _ = write!(out, "\n{doc}def {own}.codec{known} : {} {own} :=\n{body}\n", shape.word());
        Ok(out)
    }
}

/// The fields that Lean has, in the order of the text, but one whose value the others say behind these.
fn in_lean<'a>(fields: &[&'a Field]) -> Result<Vec<&'a Field>> {
    let mut found: Vec<&Field> = Vec::new();
    let mut waiting: Vec<&Field> = Vec::new();
    for field in fields.iter().copied().filter(|field| field.is_own()) {
        waiting.push(field);
        // Those that waited for this one come behind it.
        while let Some(next) = waiting.iter().position(|field| {
            let Role::Own(Some(own)) = &field.role else { return true };
            own.fields().all(|needed| found.iter().any(|other| other.name == needed))
        }) {
            found.push(waiting.remove(next));
        }
    }
    ensure!(waiting.is_empty(), "nobody says what {} needs", waiting[0].said);
    Ok(found)
}
