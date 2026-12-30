//! What the elements of a rule give, so that two ways to write the same are equal: `"a" "b"` and `"ab"`, `%x21 / %x23` and `"!" / "#"`.

use anyhow::{Context as _, Result, ensure};
use rfc_text::abnf::{Base, Choice, Count, Element, Part, Sequence};

use super::{Place, World};

/// A set of bytes: bit `b` is set when byte `b` is in it.
pub type Set = [u64; 4];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Norm {
    /// One byte of these sets, in the order in which they were named.
    Byte(Vec<Set>),
    Rule(Place),
    All(Vec<Norm>),
    OneOf(Vec<Norm>),
    Times(u64, Option<u64>, Box<Norm>),
}

/// The set of the bytes from one to another.
pub fn between(first: u64, last: u64) -> Result<Set> {
    ensure!(last < 256, "{last:#x} is no byte");
    let mut set = Set::default();
    for byte in first..=last {
        set[usize::try_from(byte / 64)?] |= 1 << (byte % 64);
    }
    Ok(set)
}

/// The numbers of an element, each a byte.
pub fn numbers(base: Base, digits: &[String]) -> Result<Vec<u64>> {
    digits.iter().map(|own| base.number(own)).collect()
}

/// All of these elements, without those that are nothing.
fn all(parts: Vec<Norm>) -> Norm {
    let mut found = Vec::new();
    for part in parts {
        match part {
            Norm::All(own) => found.extend(own),
            own => found.push(own),
        }
    }
    if found.len() == 1 { found.remove(0) } else { Norm::All(found) }
}

/// One of these elements. All that are one byte are one set.
fn one_of(parts: Vec<Norm>) -> Norm {
    let mut found: Vec<Norm> = Vec::new();
    let mut sets: Vec<Set> = Vec::new();
    let mut open = parts;
    open.reverse();
    while let Some(part) = open.pop() {
        match part {
            Norm::OneOf(own) => open.extend(own.into_iter().rev()),
            Norm::Byte(own) => sets.extend(own),
            own => found.push(own),
        }
    }
    if !sets.is_empty() {
        found.insert(0, Norm::Byte(sets));
    }
    if found.len() == 1 { found.remove(0) } else { Norm::OneOf(found) }
}

fn times(least: u64, most: Option<u64>, own: Norm) -> Norm {
    match (least, most) {
        (1, Some(1)) => own,
        (_, Some(0)) => Norm::All(vec![]),
        _ => Norm::Times(least, most, Box::new(own)),
    }
}

impl World<'_> {
    pub fn norm(&self, at: &Place, choice: &Choice) -> Result<Norm> {
        self.one_of(at, choice.all.iter(), None)
    }

    /// One of these sequences. Where the name `element` stands for another element, that is given.
    fn one_of<'b>(
        &self,
        at: &Place,
        sequences: impl Iterator<Item = &'b Sequence>,
        element: Option<&Norm>,
    ) -> Result<Norm> {
        let of = |own: &Sequence| {
            Ok(all(own.iter().map(|part| self.part(at, part, element)).collect::<Result<_>>()?))
        };
        Ok(one_of(sequences.map(of).collect::<Result<_>>()?))
    }

    fn part(&self, at: &Place, part: &Part, element: Option<&Norm>) -> Result<Norm> {
        let own = match &part.element {
            Element::Rule(name) if element.is_some() && name == "element" => {
                element.cloned().context("no element")?
            }
            Element::Rule(name) => self.name(&self.resolve(at, name)?)?,
            Element::Said(words) => self.name(&self.said(at, words)?)?,
            Element::Group(own) => self.one_of(at, own.all.iter(), element)?,
            Element::Optional(own) => times(0, Some(1), self.one_of(at, own.all.iter(), element)?),
            Element::Text(mark, own) => {
                all(own.chars().map(|c| character(*mark, c)).collect::<Result<_>>()?)
            }
            Element::Values(base, own) => {
                let bytes = numbers(*base, own)?.into_iter().map(|byte| Ok(byte_of(between(byte, byte)?)));
                all(bytes.collect::<Result<_>>()?)
            }
            Element::Range(base, first, last) => byte_of(between(base.number(first)?, base.number(last)?)?),
            Element::Letters(first, last) => letters(first, last)?,
        };
        Ok(match part.count {
            None => own,
            Some(Count::Exactly(count)) => times(count, Some(count), own),
            Some(Count::Times(least, most)) => times(least.unwrap_or(0), most, own),
            // Of who writes it, which is what the appendices have.
            Some(Count::List(least, most)) => {
                ensure!(
                    most.is_none() && least.unwrap_or(0) < 2,
                    "nobody reads a list with another number of elements"
                );
                let http = ("rfc9110", String::new());
                let some = self.one_of(&http, self.lists.some.all.iter(), Some(&own))?;
                if least == Some(1) { some } else { times(0, Some(1), some) }
            }
        })
    }

    /// A rule, or its set of bytes where it is one byte. One that only names another one is that one.
    fn name(&self, place: &Place) -> Result<Norm> {
        let mut node = self.node(place)?;
        while let Some(other) = node.alias {
            node = &self.nodes[other];
        }
        Ok(node.set.map_or_else(|| Norm::Rule(node.place.clone()), byte_of))
    }

    /// The set of bytes of a rule that is always one byte, when those of the rules that it names are known.
    pub fn set_of(&self, i: usize) -> Result<Option<Set>> {
        let node = &self.nodes[i];
        if let Some(alias) = node.alias {
            return Ok(self.nodes[alias].set);
        }
        let own = self.one_of(&node.place, node.whole.iter().copied(), None);
        let own = own.with_context(|| format!("{}, {}", node.place.0, node.place.1))?;
        let base = node.base.map(|base| self.nodes[base].set.map_or(Norm::All(vec![]), byte_of));
        let own = one_of([own].into_iter().chain(base).collect());
        Ok(if let Norm::Byte(sets) = own { Some(sets.into_iter().fold(Set::default(), both)) } else { None })
    }
}

/// `"A".."Z"`: strings are case insensitive.
pub fn letters(first: &str, last: &str) -> Result<Norm> {
    let one = |own: &str| own.parse::<char>().with_context(|| format!("`{own}` is no character"));
    Ok(one_of((one(first)?..=one(last)?).map(|c| character(None, c)).collect::<Result<_>>()?))
}

/// One character of a string: "ABNF strings are case insensitive" (RFC 5234, 2.3), but for those behind `%s` (RFC 7405, 2.1).
fn character(mark: Option<char>, c: char) -> Result<Norm> {
    let exact = matches!(mark, Some('s' | 'S'));
    let byte = |c: char| between(u64::from(u32::from(c)), u64::from(u32::from(c)));
    let mut set = byte(c)?;
    if !exact {
        let other = if c.is_ascii_lowercase() { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() };
        set = both(set, byte(other)?);
    }
    Ok(byte_of(set))
}

fn byte_of(set: Set) -> Norm {
    Norm::Byte(vec![set])
}

/// All bytes of two sets.
fn both(mut one: Set, other: Set) -> Set {
    one.iter_mut().zip(other).for_each(|(one, other)| *one |= other);
    one
}
