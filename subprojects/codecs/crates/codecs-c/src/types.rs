//! The types of C with their places in memory, and what the names of a file stand for.
//!
//! What C leaves to a machine is that of the usual ones: 8 bits in a byte, the lower bytes of a number first, `short` with 16 bits, `int` and
//! `long` with 32, and every number at a multiple of its size. A program that says what a format is does not depend on more than that.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context as _, Result, bail, ensure};

use crate::parse::{number, value};
use crate::tree::{Declaration, Declarator, Expr, Initial, Parameters, TypeName, Word};

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Void,
    Number {
        bytes: u32,
        is_signed: bool,
    },
    Pointer(Rc<Type>),
    Array(Rc<Type>, u32),
    /// A `struct` or a `union`, by its number in `World::records`.
    Record(usize),
    Function(Rc<Signature>),
}

pub const INT: Type = Type::Number { bytes: 4, is_signed: true };
pub const UNSIGNED: Type = Type::Number { bytes: 4, is_signed: false };

#[derive(Clone, Debug, PartialEq)]
pub struct Signature {
    pub result: Type,
    pub parameters: Vec<Type>,
    pub has_dots: bool,
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub of: Type,
    /// Its first byte in the record.
    pub at: u32,
    /// The lowest of its bits in the number that stands there, and how many it has.
    pub bits: Option<(u32, u32)>,
}

#[derive(Clone, Debug)]
pub struct Record {
    /// `vp8_frame_hdr`, and `vp8_frame_hdr.kf` for one without a name that a field has.
    pub name: String,
    is_union: bool,
    /// None before it is defined.
    pub fields: Option<Vec<Field>>,
    pub size: u32,
    align: u32,
}

/// What a name stands for.
#[derive(Clone, Debug)]
pub enum Symbol {
    Constant(i64),
    Type(Type),
    Function(Rc<Signature>),
    /// A variable of the program, by its address.
    Global(u32, Type),
    /// A variable of a function that is one in Lean, too, by its name there.
    Local(String, Type),
    /// One that has a place in memory, by that place in what the function has there.
    Slot(u32, Type),
}

/// The variables of a program that stay, as bytes from the address `START` on.
#[derive(Default)]
pub struct Statics {
    pub bytes: Vec<u8>,
    /// Those that are there, by the place where they are declared: a file that many include is read many times.
    known: BTreeMap<String, u32>,
}

/// Where memory begins: a null pointer is no address of anything.
pub const START: u32 = 0x1_0000;

impl Statics {
    /// The address of these bytes, which are put there once under a name.
    fn put(&mut self, name: String, align: u32, bytes: &[u8]) -> u32 {
        if let Some(at) = self.known.get(&name) {
            return *at;
        }
        while !self.bytes.len().is_multiple_of(align as usize) {
            self.bytes.push(0);
        }
        let at = START + self.bytes.len() as u32;
        self.bytes.extend_from_slice(bytes);
        self.known.insert(name, at);
        at
    }
}

/// What the names of a file stand for, those of a block over those outside of it.
#[derive(Default)]
pub struct World {
    pub records: Vec<Record>,
    tags: Vec<BTreeMap<String, Type>>,
    scopes: Vec<BTreeMap<String, Symbol>>,
}

impl World {
    pub fn new() -> World {
        World { records: vec![], tags: vec![BTreeMap::new()], scopes: vec![BTreeMap::new()] }
    }

    pub fn open(&mut self) {
        self.tags.push(BTreeMap::new());
        self.scopes.push(BTreeMap::new());
    }

    pub fn close(&mut self) {
        self.tags.pop();
        self.scopes.pop();
    }

    pub fn find(&self, name: &str) -> Option<&Symbol> {
        self.scopes.iter().rev().find_map(|own| own.get(name))
    }

    pub fn define(&mut self, name: &str, symbol: Symbol) {
        self.scopes.last_mut().expect("a block").insert(name.to_string(), symbol);
    }

    /// The names in Lean of all variables that can be seen.
    pub fn locals(&self) -> BTreeSet<&str> {
        let all = self.scopes.iter().flat_map(|own| own.values());
        all.filter_map(|own| if let Symbol::Local(name, _) = own { Some(name.as_str()) } else { None })
            .collect()
    }

    pub fn size(&self, of: &Type) -> Result<u32> {
        Ok(match of {
            Type::Number { bytes, .. } => *bytes,
            Type::Pointer(_) => 4,
            Type::Array(of, count) => self.size(of)? * count,
            Type::Record(at) => {
                let own = &self.records[*at];
                ensure!(own.fields.is_some(), "{} has no size", own.name);
                own.size
            }
            Type::Void | Type::Function(_) => bail!("no size"),
        })
    }

    pub fn align(&self, of: &Type) -> Result<u32> {
        match of {
            Type::Array(of, _) => self.align(of),
            Type::Record(at) => Ok(self.records[*at].align),
            _ => self.size(of),
        }
    }

    pub fn field(&self, of: &Type, name: &str) -> Result<&Field> {
        let Type::Record(at) = of else { bail!("`{name}` of something that has no fields") };
        let own = &self.records[*at];
        let found = own.fields.iter().flatten().find(|own| own.name == name);
        found.with_context(|| format!("{} has no `{name}`", own.name))
    }

    /// The type that the words before a declaration say. It defines what they define.
    pub fn base(&mut self, words: &[Word]) -> Result<Type> {
        let mut plain: Vec<&str> = Vec::new();
        for word in words {
            match word {
                Word::Plain(word) => plain.push(word),
                Word::Named(name) => match self.find(name) {
                    Some(Symbol::Type(of)) => return Ok(of.clone()),
                    _ => bail!("`{name}` is no type"),
                },
                Word::Record { is_union, name, fields } => {
                    return self.record(*is_union, name.as_deref(), fields.as_deref());
                }
                Word::Enum { name, values, .. } => {
                    return self.enumeration(name.as_deref(), values.as_deref());
                }
            }
        }
        let has = |word: &str| plain.contains(&word);
        ensure!(!has("float") && !has("double"), "a number that is not whole");
        let bytes = match () {
            () if has("void") => return Ok(Type::Void),
            () if has("char") => 1,
            () if has("short") => 2,
            () if plain.iter().filter(|word| **word == "long").count() > 1 => 8,
            () => 4,
        };
        Ok(Type::Number { bytes, is_signed: !has("unsigned") })
    }

    fn enumeration(&mut self, name: Option<&str>, values: Option<&[(String, Option<Expr>)]>) -> Result<Type> {
        if let Some(values) = values {
            let mut next = 0;
            for (name, own) in values {
                if let Some(own) = own {
                    next = self.constant(own)?;
                }
                ensure!(next >= 0, "`{name}` is negative");
                self.define(name, Symbol::Constant(next));
                next += 1;
            }
            if let Some(name) = name {
                self.tags.last_mut().expect("a block").insert(name.to_string(), UNSIGNED);
            }
        }
        // None of the constants is negative, and then the type has no sign.
        Ok(UNSIGNED)
    }

    fn record(&mut self, is_union: bool, name: Option<&str>, fields: Option<&[Declaration]>) -> Result<Type> {
        let known = name.and_then(|name| match fields {
            None => self.tags.iter().rev().find_map(|own| own.get(name)),
            Some(_) => self.tags.last().and_then(|own| own.get(name)),
        });
        let of = known.cloned().unwrap_or(Type::Record(self.records.len()));
        let Type::Record(at) = of else { bail!("{name:?} is no record") };
        if at == self.records.len() {
            let name = name.unwrap_or_default().to_string();
            self.records.push(Record { name, is_union, fields: None, size: 0, align: 1 });
        }
        if let Some(name) = name {
            self.tags.last_mut().expect("a block").entry(name.to_string()).or_insert(of.clone());
        }
        let Some(fields) = fields else { return Ok(of) };
        ensure!(self.records[at].fields.is_none(), "{} is defined twice", self.records[at].name);
        // Bits from the beginning of the record.
        let (mut all, mut end, mut size, mut align) = (Vec::new(), 0, 0, 1);
        for own in fields {
            let base = self.base(&own.words)?;
            for declared in &own.all {
                let (name, of) = self.declared(&base, &declared.declarator)?;
                let name = name.context("a field without a name")?;
                self.name_record(&base, &format!("{}.{name}", self.records[at].name));
                let (bytes, own) = (self.size(&of)?, self.align(&of)?);
                align = align.max(own);
                let start = if is_union { 0 } else { end };
                let field = match &declared.bits {
                    Some(bits) => {
                        let bits = u32::try_from(self.constant(bits)?)?;
                        ensure!((1..=8 * bytes).contains(&bits), "`{name}` has {bits} bits");
                        // It stands in one number of its type.
                        let unit = 8 * bytes;
                        let start = if start / unit == (start + bits - 1) / unit {
                            start
                        } else {
                            start.next_multiple_of(unit)
                        };
                        end = start + bits;
                        Field { name, of, at: start / unit * bytes, bits: Some((start % unit, bits)) }
                    }
                    None => {
                        let start = start.next_multiple_of(8 * own);
                        end = start + 8 * bytes;
                        Field { name, of, at: start / 8, bits: None }
                    }
                };
                size = size.max(end.div_ceil(8));
                all.push(field);
            }
        }
        let own = &mut self.records[at];
        (own.fields, own.size, own.align) = (Some(all), size.next_multiple_of(align), align);
        Ok(of)
    }

    /// Gives a record a name that has none, and puts it before those of its fields that were named before it: `.mv` becomes `box.mv`.
    pub fn name_record(&mut self, of: &Type, name: &str) {
        let Type::Record(at) = of else { return };
        if self.records[*at].name.is_empty() {
            self.records[*at].name = name.to_string();
            self.name_fields(*at, name);
        }
    }

    fn name_fields(&mut self, at: usize, name: &str) {
        for field in self.records[at].fields.clone().unwrap_or_default() {
            if let Type::Record(own) = field.of
                && self.records[own].name.starts_with('.')
            {
                self.records[own].name.insert_str(0, name);
                self.name_fields(own, name);
            }
        }
    }

    /// The name and the type that a declarator makes of a type.
    pub fn declared(&mut self, of: &Type, declarator: &Declarator) -> Result<(Option<String>, Type)> {
        match declarator {
            Declarator::Nothing => Ok((None, of.clone())),
            Declarator::Name(name) => Ok((Some(name.clone()), of.clone())),
            Declarator::Pointer(_, inside) => self.declared(&Type::Pointer(Rc::new(of.clone())), inside),
            // One without a size gets it from its values.
            Declarator::Array(inside, size) => {
                let size = size.as_ref().map_or(Ok(0), |size| self.constant(size))?;
                self.declared(&Type::Array(Rc::new(of.clone()), u32::try_from(size)?), inside)
            }
            Declarator::Function(inside, parameters) => {
                let own = self.signature(of.clone(), parameters)?;
                self.declared(&Type::Function(Rc::new(own)), inside)
            }
            Declarator::Paren(inside) => self.declared(of, inside),
        }
    }

    fn signature(&mut self, result: Type, parameters: &Parameters) -> Result<Signature> {
        let own = self.parameters(parameters)?;
        let parameters = own.into_iter().map(|(_, of)| of).collect();
        Ok(Signature { result, parameters, has_dots: false })
    }

    /// The parameters of a function with their names. An array is given by its address.
    pub fn parameters(&mut self, parameters: &Parameters) -> Result<Vec<(Option<String>, Type)>> {
        let mut all = Vec::new();
        for own in &parameters.all {
            let base = self.base(&own.words)?;
            let (name, of) = self.declared(&base, &own.declarator)?;
            match of {
                Type::Void => ensure!(parameters.all.len() == 1, "a parameter of no type"),
                Type::Array(of, _) => all.push((name, Type::Pointer(of))),
                of => all.push((name, of)),
            }
        }
        Ok(all)
    }

    pub fn type_name(&mut self, own: &TypeName) -> Result<Type> {
        let base = self.base(&own.words)?;
        Ok(self.declared(&base, &own.declarator)?.1)
    }

    pub fn constant(&mut self, expr: &Expr) -> Result<i64> {
        // `sizeof` needs the types.
        if let Expr::SizeOfType(of) = expr {
            let of = self.type_name(of)?;
            return Ok(i64::from(self.size(&of)?));
        }
        if let Expr::Binary(sign, left, right) = expr {
            let number = |value: i64| Box::new(Expr::Number(value.unsigned_abs().to_string()));
            let (left, right) = (self.constant(left)?, self.constant(right)?);
            if left >= 0 && right >= 0 {
                return value(&Expr::Binary(sign.clone(), number(left), number(right)), &|_| None);
            }
        }
        value(expr, &|name| match self.find(name) {
            Some(Symbol::Constant(value)) => Some(*value),
            _ => None,
        })
    }

    /// Puts a variable that stays into memory.
    pub fn global(
        &mut self,
        statics: &mut Statics,
        key: &str,
        of: Type,
        initial: Option<&Initial>,
    ) -> Result<(u32, Type)> {
        let of = match (of, initial) {
            (Type::Array(of, 0), Some(Initial::All(all, _))) => Type::Array(of, all.len() as u32),
            (of, _) => of,
        };
        let mut bytes = vec![0; self.size(&of)? as usize];
        if let Some(initial) = initial {
            self.fill(&mut bytes, 0, &of, initial)?;
        }
        Ok((statics.put(key.to_string(), self.align(&of)?, &bytes), of))
    }

    /// The address of a text, with its zero at the end.
    pub fn text(&self, statics: &mut Statics, parts: &[String]) -> Result<(u32, u32)> {
        let mut bytes = Vec::new();
        for part in parts {
            let mut letters = part[1..part.len() - 1].bytes();
            while let Some(byte) = letters.next() {
                bytes.push(match (byte, byte == b'\\') {
                    (_, true) => match letters.next() {
                        Some(b'n') => b'\n',
                        Some(b'0') => 0,
                        Some(own @ (b'"' | b'\\' | b'\'')) => own,
                        _ => bail!("{part} is not read"),
                    },
                    (own, _) => own,
                });
            }
        }
        bytes.push(0);
        Ok((statics.put(format!("text {parts:?}"), 1, &bytes), bytes.len() as u32))
    }

    fn fill(&mut self, bytes: &mut [u8], at: u32, of: &Type, initial: &Initial) -> Result<()> {
        match (of, initial) {
            (Type::Array(of, count), Initial::All(all, _)) => {
                ensure!(all.len() <= *count as usize, "{} values for {count}", all.len());
                let size = self.size(of)?;
                for (i, own) in all.iter().enumerate() {
                    self.fill(bytes, at + size * i as u32, of, own)?;
                }
            }
            (Type::Record(own), Initial::All(all, _)) => {
                let own = &self.records[*own];
                let fields = own.fields.clone().context("a record without fields")?;
                ensure!(all.len() <= if own.is_union { 1 } else { fields.len() }, "too many values");
                for (field, own) in fields.iter().zip(all) {
                    ensure!(field.bits.is_none(), "bits with a value");
                    self.fill(bytes, at + field.at, &field.of, own)?;
                }
            }
            (Type::Number { bytes: size, .. }, Initial::One(value)) => {
                let value = self.constant(value)?.to_le_bytes();
                bytes[at as usize..][..*size as usize].copy_from_slice(&value[..*size as usize]);
            }
            _ => bail!("a value of another type"),
        }
        Ok(())
    }
}

/// The type of a number that is written out: `int`, unless it is too large or says that it has no sign.
pub fn of_number(text: &str) -> Result<(i64, Type)> {
    let (value, is_unsigned) = number(text)?;
    ensure!(value <= i64::from(u32::MAX), "`{text}` is too large");
    Ok((value, if is_unsigned || value > i64::from(i32::MAX) { UNSIGNED } else { INT }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::Item;
    use crate::{parse, tokens};

    /// spec 068 FR8: a record has its fields at multiples of their sizes, bits in numbers of their type, and a union all of them at its beginning.
    #[test]
    fn records_have_their_places() {
        let source = "enum e { A, B = 5, C }; union mv { struct { short x, y; } d; unsigned raw; };\n\
            struct s { unsigned char a : 4, b : 4, c : 2; enum e d : 2; union mv mv; char e; short f[C]; struct s *next; } s;";
        let mut world = World::new();
        let mut last = Type::Void;
        for own in parse::items(&tokens::read("a.c", source).unwrap()).unwrap() {
            let Item::Declare(own) = own.item else { panic!() };
            last = world.base(&own.words).unwrap();
        }
        let of = |world: &World, name: &str| {
            let own = world.field(&last, name).unwrap();
            (own.at, own.bits)
        };
        assert_eq!(of(&world, "b"), (0, Some((4, 4))));
        assert_eq!(of(&world, "c"), (1, Some((0, 2))));
        assert_eq!(of(&world, "d"), (0, Some((10, 2))));
        assert_eq!((of(&world, "mv"), of(&world, "e"), of(&world, "f")), ((4, None), (8, None), (10, None)));
        assert_eq!((of(&world, "next"), world.size(&last).unwrap()), ((24, None), 28));
        let mv = world.field(&last, "mv").unwrap().of.clone();
        assert_eq!((world.size(&mv).unwrap(), world.align(&mv).unwrap()), (4, 4));
        let d = world.field(&mv, "d").unwrap().of.clone();
        assert_eq!(world.field(&d, "y").unwrap().at, 2);
        assert_eq!(
            world.records.iter().map(|own| own.name.as_str()).collect::<Vec<_>>(),
            ["mv", "mv.d", "s"]
        );
    }

    /// spec 068 FR8: tables are bytes, the lower ones first, and what has no value is zero.
    #[test]
    fn tables_are_bytes() {
        let source = "static const short t[][2] = { { 1, -2 }, { 258 }, }; static const struct { int a; unsigned char b[3]; } r = { -1, { 7 } };";
        let (mut world, mut statics) = (World::new(), Statics::default());
        for own in parse::items(&tokens::read("a.c", source).unwrap()).unwrap() {
            let Item::Declare(own) = own.item else { panic!() };
            let base = world.base(&own.words).unwrap();
            let (name, of) = world.declared(&base, &own.all[0].declarator).unwrap();
            world.global(&mut statics, &name.unwrap(), of, own.all[0].value.as_ref()).unwrap();
        }
        assert_eq!(statics.bytes, [1, 0, 254, 255, 2, 1, 0, 0, 255, 255, 255, 255, 7, 0, 0, 0]);
    }
}
