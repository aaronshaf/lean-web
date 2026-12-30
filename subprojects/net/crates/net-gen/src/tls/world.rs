//! What the texts define in TLS's presentation language, by namespace and name. What several of them say of one name is put together, and
//! refused where they contradict each other.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::presentation::{Block, Case, Element, Field, Label, Length, Member, Select, Size, Type, Value};

use super::cited;
use super::{
    CODES, COPIES, Copy, LACKING, MOVED, OWN_CODES, SOURCES, SPACES, TYPES_OF_FIELDS, UNNAMED, USED,
};

/// A namespace in `Net`, and a name in it.
pub type Key = (&'static str, String);

/// Where something stands: the sections of each text.
pub type Places = BTreeMap<usize, Vec<String>>;

/// The bytes of a number: 2 for `uint16`.
pub fn number_type(own: &str) -> Option<u64> {
    let bits: u64 = own.strip_prefix("uint")?.parse().ok()?;
    (bits > 0 && bits % 8 == 0).then_some(bits / 8)
}

/// One value of an enumeration, or a range of them.
#[derive(Clone, Debug)]
pub struct Code {
    pub name: String,
    pub first: u64,
    pub last: Option<u64>,
    pub comments: Vec<String>,
    pub places: Places,
}

#[derive(Clone, Debug)]
pub enum Kind {
    /// An enumeration with numbers, and the largest number that may come, `(255)`, with where the texts say it.
    Codes(Vec<Code>, Option<(u64, Places)>),
    /// An enumeration without numbers, which nobody writes.
    Names(Vec<String>),
    Alias(Box<Field>),
    /// The members, and what is done with their bytes.
    Structure(Vec<Member>, Option<String>),
    /// A value of a type.
    Constant(String, Value),
}

#[derive(Clone, Debug)]
pub struct Definition {
    pub space: &'static str,
    pub name: String,
    pub kind: Kind,
    pub places: Places,
    /// What the comments behind it and above it say.
    pub comments: Vec<String>,
    /// What we say of it.
    pub note: Option<String>,
    /// Its place among all definitions.
    pub order: usize,
    /// What each text says first of it. If it says it again, it has to say the same.
    first: BTreeMap<usize, Kind>,
}

#[derive(Default)]
pub struct World {
    pub definitions: BTreeMap<Key, Definition>,
    /// The types of numbers that texts define, `uint8 uint16[2];`.
    numbers: BTreeSet<(usize, String)>,
    /// How many definitions the texts have, and how many of them are copies that have another name in them.
    pub read: usize,
    pub copies: usize,
}

pub fn places(text: usize, section: &str) -> Places {
    [(text, vec![section.to_string()])].into()
}

pub fn code(name: &str, value: u64, comments: Vec<String>, places: Places) -> Code {
    Code { name: name.to_string(), first: value, last: None, comments, places }
}

/// What the comments at a field say.
pub fn said(field: &Field) -> Vec<String> {
    field.above.iter().chain(&field.comment).cloned().collect()
}

fn add_places(to: &mut Places, from: &Places) -> Result<()> {
    for (text, sections) in from {
        let own = to.entry(*text).or_default();
        for section in sections {
            ensure!(!own.contains(section), "{}, {section} says the same twice", SOURCES[*text].text);
            own.push(section.clone());
        }
    }
    Ok(())
}

fn add_comments(to: &mut Vec<String>, from: Vec<String>) {
    for comment in from {
        if !to.contains(&comment) {
            to.push(comment);
        }
    }
}

/// The same name with the same number is one code. A range can have the name of another one.
fn add_code(codes: &mut Vec<Code>, new: Code) -> Result<()> {
    let is_it = |code: &Code| code.name == new.name && (code.first, code.last) == (new.first, new.last);
    if let Some(same) = codes.iter_mut().find(|code| is_it(code)) {
        add_places(&mut same.places, &new.places)?;
        add_comments(&mut same.comments, new.comments);
        return Ok(());
    }
    let other =
        codes.iter().find(|code| code.name == new.name && (code.last.is_none() || new.last.is_none()));
    if let Some(other) = other {
        bail!("{} is {} and {}", new.name, other.first, new.first);
    }
    codes.push(new);
    Ok(())
}

impl World {
    /// Takes a definition in, or gives the code that it is, with the name of its type.
    pub fn define(&mut self, text: usize, section: &str, member: &Member) -> Result<Option<(String, Code)>> {
        self.read += 1;
        let source = &SOURCES[text];
        let places = places(text, section);
        let is_it =
            |one: &&Copy| (one.text, one.section, Some(one.of)) == (source.text, section, member.name());
        let copy = COPIES.iter().find(is_it);
        let as_defined = copy.map(|copy| copy.as_defined(member)).transpose()?;
        let member = as_defined.as_ref().unwrap_or(member);
        let own = match member {
            Member::Others(dots) => bail!("`{dots}` where a definition should be"),
            other => {
                let unnamed = UNNAMED.iter().find(|one| (one.0, one.1) == (source.text, section));
                let own = other.name().or(unnamed.map(|(.., own)| *own));
                own.context("a definition without a name")?.to_string()
            }
        };
        let (kind, comments) = match member {
            Member::Field(field) => {
                ensure!(field.more.is_empty(), "two names for one definition");
                let kind = match (&field.of, &field.value) {
                    (Type::Structure(_, members), None) => {
                        Kind::Structure(members.clone(), field.operation.clone())
                    }
                    (Type::Enumeration(elements), None) => enumeration(elements, &places)?,
                    (Type::Named(of), Some(Value::Numbers(numbers))) if CODES.contains(&of.as_str()) => {
                        let value = numbers.iter().fold(0, |value, number| value * 256 + number.value);
                        return Ok(Some((of.clone(), code(&own, value, said(field), places))));
                    }
                    (Type::Named(of), Some(value)) => Kind::Constant(of.clone(), value.clone()),
                    // "The following numeric types are predefined."
                    (Type::Named(of), None) if number_type(&own).is_some() => {
                        let Some(Length::Fixed(Size::Number(count))) = &field.length else {
                            bail!("{own} is no number")
                        };
                        let is_it = number_type(of) == Some(1) && number_type(&own) == Some(count.value);
                        ensure!(is_it, "{own} has {} bytes", count.value);
                        ensure!(self.numbers.insert((text, own.clone())), "{own} is there twice");
                        return Ok(None);
                    }
                    (Type::Named(of), None) if CODES.contains(&own.as_str()) => {
                        let is_two = |size: &Size| matches!(size, Size::Number(two) if two.value == 2);
                        let is_pair = matches!(&field.length, Some(Length::Fixed(size)) if is_two(size));
                        ensure!(is_pair && number_type(of) == Some(1), "{own} is no pair of bytes");
                        Kind::Codes(Vec::new(), Some((0xffff, places.clone())))
                    }
                    (Type::Named(_), None) => Kind::Alias(Box::new(field.clone())),
                    _ => bail!("{own} has a value"),
                };
                (kind, said(field))
            }
            other => {
                let mut select = other.clone();
                if let Member::Select(select) = &mut select {
                    select.name = None;
                }
                (Kind::Structure(vec![select], None), vec![])
            }
        };
        let is_code = matches!(kind, Kind::Codes(..) | Kind::Names(_)) && !OWN_CODES.contains(&source.text);
        let moved = MOVED.iter().find(|(of, name, _)| *of == source.text && *name == own);
        let moved = moved.map(|(.., space)| *space);
        let example = source.examples.filter(|(of, _)| section.starts_with(of) && own != USED);
        let example = example.map(|(_, space)| space);
        let space = example.or(moved).unwrap_or(if is_code { "Tls" } else { source.space });
        let (first, order) = ([(text, kind.clone())].into(), self.definitions.len() + 1);
        let new = Definition { space, name: own.clone(), kind, places, comments, note: None, order, first };
        if let Some(copy) = copy {
            let old = self.definitions.get_mut(&(space, own.clone()));
            let old = old.filter(|old| old.first.contains_key(&text) && old.note.is_none());
            let old = old.with_context(|| format!("{own} is a copy of nothing"))?;
            old.note = Some(copy.note());
            self.copies += 1;
        }
        let Some(old) = self.definitions.get_mut(&(space, own.clone())) else {
            self.definitions.insert((space, own), new);
            return Ok(None);
        };
        // `Color color = Color.blue;` and `Color color = blue;` are the same.
        if let (Some(_), Kind::Constant(of, Value::Name(value))) = (example, &old.kind) {
            let Kind::Constant(again, Value::Name(other)) = &new.kind else {
                bail!("{own} is something else")
            };
            let is_new = new.comments.iter().all(|comment| !old.comments.contains(comment));
            ensure!(is_new && of == again && *value == format!("{again}.{other}"), "{of} {own} = {other}");
            add_comments(&mut old.comments, new.comments);
            return Ok(None);
        }
        let is_it = |one: &&(&str, &str, &str, &str, &str)| {
            (one.0, one.1, one.2) == (source.text, section, own.as_str())
        };
        if let Some((.., field, note)) = LACKING.iter().find(is_it) {
            let (Kind::Structure(whole, None), Kind::Structure(members, None)) = (&old.kind, &new.kind)
            else {
                bail!("{own} is no structure")
            };
            let others = whole.iter().filter(|member| member.name() != Some(field));
            let others: Vec<Member> = others.cloned().collect();
            let is_it = others.len() + 1 == whole.len() && Block::words(&others) == Block::words(members);
            ensure!(is_it, "{own} lacks something else than {field}");
            add_places(&mut old.places, &new.places)?;
            old.note = old.note.take().or(Some((*note).to_string()));
            return Ok(None);
        }
        old.add(new)?;
        Ok(None)
    }

    /// A case that is called new is for a value that its text adds to an enumeration without numbers: `case psk: /* NEW */`.
    fn add_new_values(&mut self) {
        let mut found = Vec::new();
        for definition in self.definitions.values() {
            let Kind::Structure(members, _) = &definition.kind else { continue };
            for select in selects(members) {
                let cases = select.cases.iter().filter(|case| case.comments.iter().any(|said| said == "NEW"));
                found.extend(cases.flat_map(Case::labels).map(|label| (select.on.clone(), label.clone())));
            }
        }
        for (of, label) in found {
            let definition = self.definitions.get_mut(&("Tls", of));
            if let (Some(Kind::Names(names)), Label::Name(own)) = (definition.map(|own| &mut own.kind), label)
                && !names.contains(&own)
            {
                names.push(own);
            }
        }
    }

    /// Takes in the codes that stand alone, and what is said about a type.
    pub fn add_codes(
        &mut self,
        codes: Vec<(String, Code)>,
        notes: impl Iterator<Item = (String, String)>,
    ) -> Result<()> {
        for (of, note) in notes {
            let definition = self.definitions.get_mut(&("Tls", of.clone()));
            definition.with_context(|| format!("no {of}"))?.note = Some(note);
        }
        for (of, code) in codes {
            let definition = self.definitions.get_mut(&("Tls", of.clone()));
            let Kind::Codes(codes, _) = &mut definition.with_context(|| format!("no codes {of}"))?.kind
            else {
                bail!("{of} has no codes")
            };
            add_code(codes, code).with_context(|| of.clone())?;
        }
        Ok(())
    }

    /// What is checked and put in order when every text was read.
    pub fn finish(&mut self) -> Result<()> {
        // The texts of TLS say how numbers are written, and the others use that.
        for (i, source) in SOURCES.iter().enumerate().filter(|(_, source)| source.examples.is_some()) {
            let own = self.numbers.iter().filter(|(text, _)| *text == i).map(|(_, own)| own.as_str());
            let own: Vec<&str> = own.collect();
            ensure!(own == ["uint16", "uint24", "uint32", "uint64"], "{} defines {own:?}", source.text);
        }
        for (space, of, own) in TYPES_OF_FIELDS {
            let definition = self.definitions.get(&(space, of.to_string()));
            let definition = definition.with_context(|| format!("no {of}"))?.clone();
            let Kind::Structure(members, _) = &definition.kind else { bail!("{of} is no structure") };
            let field = members.iter().find(|member| member.name() == Some(own));
            let Some(Member::Field(field)) = field else { bail!("{of} has no {own}") };
            let kind = Kind::Alias(Box::new(field.clone()));
            let new = Definition { name: own.to_string(), kind, comments: vec![], ..definition };
            self.definitions.insert((space, own.to_string()), new);
        }
        self.add_new_values();
        self.share()
    }

    /// What two versions of TLS define with the same words is in the namespace that both use.
    fn share(&mut self) -> Result<()> {
        let names: BTreeSet<String> = self.definitions.keys().map(|(_, name)| name.clone()).collect();
        for name in names {
            let of = |space: &'static str| self.definitions.get(&(space, name.clone()));
            let (Some(one), Some(two)) = (of("Tls12"), of("Tls13")) else { continue };
            let is_known = |used: &String| {
                let is_predefined = number_type(used).is_some() || used == "opaque";
                is_predefined || self.definitions.contains_key(&("Tls", used.clone()))
            };
            let is_other = of("Tls").is_some_and(|own| !same(&own.kind, &one.kind));
            if is_other || !same(&one.kind, &two.kind) || !used(&one.kind).iter().all(is_known) {
                continue;
            }
            let (one, two) = (one.clone(), two.clone());
            let shared = match of("Tls").cloned() {
                Some(mut shared) => {
                    add_places(&mut shared.places, &one.places)?;
                    shared
                }
                None => Definition { space: "Tls", ..one },
            };
            let mut shared = shared;
            add_places(&mut shared.places, &two.places)?;
            add_comments(&mut shared.comments, two.comments);
            self.definitions.insert(("Tls", name.clone()), shared);
            self.definitions.remove(&("Tls12", name.clone()));
            self.definitions.remove(&("Tls13", name));
        }
        Ok(())
    }

    /// The type with this name, as somebody in this namespace means it.
    pub fn find(&self, space: &'static str, own: &str) -> Option<&Definition> {
        let bases = SPACES.iter().find(|(of, ..)| *of == space).map_or(&[][..], |(_, bases, _)| bases);
        [space].iter().chain(bases).find_map(|space| self.definitions.get(&(*space, own.to_string())))
    }
}

impl Copy {
    /// The copy with the name of the section that defines the structure.
    fn as_defined(&self, member: &Member) -> Result<Member> {
        fn put(name: &mut Option<String>, copy: &Copy) -> usize {
            let is_it = name.as_deref() == Some(copy.there);
            if is_it {
                *name = Some(copy.name.to_string());
            }
            usize::from(is_it)
        }
        fn of(member: &mut Member, copy: &Copy) -> usize {
            match member {
                Member::Others(_) => 0,
                Member::Field(field) => {
                    let own = put(&mut field.name, copy);
                    let Type::Structure(_, members) = &mut field.of else { return own };
                    own + members.iter_mut().map(|member| of(member, copy)).sum::<usize>()
                }
                Member::Select(select) => {
                    let members = select.cases.iter_mut().flat_map(|case| &mut case.members);
                    let own: usize = members.map(|member| of(member, copy)).sum();
                    own + put(&mut select.name, copy)
                }
            }
        }
        let mut member = member.clone();
        let count = of(&mut member, self);
        ensure!(count == 1, "{} has the name {} {count} times", self.of, self.there);
        Ok(member)
    }

    /// What the library says of it.
    fn note(&self) -> String {
        let Copy { text, section, there, name, .. } = self;
        format!("The copy in {}, {section} has the name `{there}` for `{name}`.", cited(text))
    }
}

/// An enumeration, whose elements have numbers or have none.
pub fn enumeration(elements: &[Element], places: &Places) -> Result<Kind> {
    let (mut codes, mut names, mut most) = (Vec::<Code>::new(), Vec::new(), None);
    let mut is_after_others = false;
    for element in elements {
        let comments = element.above.iter().chain(&element.comment).cloned().collect();
        let [first, last] =
            [&element.first, &element.last].map(|number| number.as_ref().map(|one| one.value));
        match (&element.name, first) {
            // `...`: they stand elsewhere.
            (Some(name), None) if name.starts_with('.') => {
                ensure!(!is_after_others, "others are left out twice");
                is_after_others = true;
                continue;
            }
            (Some(name), None) => {
                ensure!(!names.contains(name), "{name} is there twice");
                names.push(name.clone());
            }
            (Some(name), Some(first)) => {
                let is_it = |own: &Code| own.name == *name && (own.first, own.last) == (first, last);
                ensure!(!codes.iter().any(is_it), "{name} is there twice");
                ensure!(last.is_none_or(|last| first < last), "{name} is no range");
                let code = Code { name: name.clone(), first, last, comments, places: places.clone() };
                add_code(&mut codes, code)?;
            }
            (None, Some(first)) => {
                ensure!(most.is_none() && last.is_none(), "two largest numbers");
                most = Some((first, places.clone()));
            }
            (None, None) => bail!("an element that is nothing"),
        }
        is_after_others = false;
    }
    let has_numbers = !codes.is_empty() || most.is_some();
    ensure!(names.is_empty() || !has_numbers, "{names:?} have no numbers, and others have");
    let largest = codes.iter().map(|code| code.last.unwrap_or(code.first)).max();
    let is_largest = most.as_ref().is_none_or(|(most, _)| largest <= Some(*most));
    ensure!(is_largest, "{largest:?} is larger than the largest number");
    Ok(if codes.is_empty() { Kind::Names(names) } else { Kind::Codes(codes, most) })
}

/// `msg_type` as the name of a type: `MsgType`.
pub fn camel(own: &str) -> String {
    let parts =
        own.split('_').map(|part| part[..1.min(part.len())].to_uppercase() + part.get(1..).unwrap_or(""));
    parts.collect()
}

/// The names of the types that a definition uses.
pub fn used(kind: &Kind) -> Vec<String> {
    fn of_field(field: &Field, found: &mut Vec<String>) {
        if field.operation.as_deref() == Some("digitally-signed") {
            found.push(USED.into());
        }
        match &field.of {
            Type::Named(own) => found.push(own.clone()),
            Type::Structure(_, members) => of_members(members, found),
            Type::Enumeration(_) => {}
        }
    }
    fn of_members(members: &[Member], found: &mut Vec<String>) {
        for member in members {
            match member {
                Member::Others(_) => {}
                Member::Field(field) => of_field(field, found),
                Member::Select(select) => {
                    found.push(select.on.clone());
                    found.push(camel(select.on.rsplit('.').next().unwrap_or_default()));
                    select.cases.iter().for_each(|case| of_members(&case.members, found));
                }
            }
        }
    }
    let mut found = Vec::new();
    match kind {
        Kind::Codes(..) | Kind::Names(_) => {}
        Kind::Constant(of, _) => found.push(of.clone()),
        Kind::Alias(field) => of_field(field, &mut found),
        Kind::Structure(members, operation) => {
            if operation.as_deref() == Some("digitally-signed") {
                found.push(USED.into());
            }
            of_members(members, &mut found);
        }
    }
    found
}

/// Whether two definitions have the same words, whatever their comments say.
fn same(one: &Kind, two: &Kind) -> bool {
    match (one, two) {
        (Kind::Alias(one), Kind::Alias(two)) => {
            let [one, two] = [one, two].map(|field| Block::words(&[Member::Field(Field::clone(field))]));
            one == two
        }
        (Kind::Structure(one, a), Kind::Structure(two, b)) => {
            a == b && Block::words(one) == Block::words(two)
        }
        _ => false,
    }
}

impl Definition {
    /// Another definition of the same name, which says the same or, when it is in another text, adds to it.
    fn add(&mut self, new: Definition) -> Result<()> {
        let own = self.name.clone();
        for (text, kind) in new.first {
            match self.first.get(&text) {
                Some(first) => {
                    restates(first, &kind).with_context(|| format!("{own} is another one than before"))?
                }
                None => {
                    self.first.insert(text, kind);
                }
            }
        }
        match (&mut self.kind, new.kind) {
            (Kind::Codes(old, most), Kind::Codes(codes, more)) => {
                for code in codes {
                    add_code(old, code)?;
                }
                match (most, more) {
                    (Some((most, places)), Some((more, own))) => {
                        ensure!(*most == more, "the largest number is {most}, and {more}");
                        add_places(places, &own)?;
                    }
                    (most @ None, more) => *most = more,
                    (_, None) => {}
                }
            }
            (Kind::Names(old), Kind::Names(names)) => {
                if *old != names {
                    ensure!(names.iter().all(|name| !old.contains(name)), "{own} has other elements");
                    old.extend(names);
                }
            }
            (old, kind) if same(old, &kind) => {}
            (Kind::Structure(old, None), Kind::Structure(members, None)) => {
                // Who adds a case says all those again that the first text has, or none of them.
                if let Some(Kind::Structure(first, None)) = self.first.values().next() {
                    let [first, again] = [first, &members].map(|members| labels(members));
                    let count = first.iter().filter(|label| again.contains(label)).count();
                    ensure!(count == 0 || count == first.len(), "{own} lacks a case");
                }
                add_cases(old, &members).with_context(|| format!("{own} is defined twice"))?;
            }
            _ => bail!("{own} is defined twice, in other words"),
        }
        add_comments(&mut self.comments, new.comments);
        add_places(&mut self.places, &new.places)
    }
}

/// That a text says the same again, in an appendix that has everything. There an enumeration also has the elements that are reserved.
fn restates(first: &Kind, again: &Kind) -> Result<()> {
    match (first, again) {
        (Kind::Codes(first, most), Kind::Codes(again, more)) => {
            let own = |codes: &[Code]| {
                let all = codes.iter().filter(|code| !code.name.ends_with("_RESERVED"));
                all.map(|code| (code.name.clone(), code.first, code.last)).collect::<Vec<_>>()
            };
            let (first, again) = (own(first), own(again));
            // Or it has only others: RFC 9849 defines two types of extensions, each in its section.
            let is_new = first.iter().all(|code| !again.contains(code));
            let [most, more] = [most, more].map(|most| most.as_ref().map(|(most, _)| *most));
            ensure!((first == again || is_new) && most == more, "it has other elements");
        }
        (Kind::Names(first), Kind::Names(again)) => ensure!(first == again, "it has other elements"),
        // RFC 6347 has the cases of its Handshake in two orders.
        (Kind::Structure(first, None), Kind::Structure(again, None)) => {
            let [own, other] = [first, again].map(|members| labels(members));
            let is_same = own.len() == other.len() && own.iter().all(|label| other.contains(label));
            // `/* other cases for rsa, diffie_hellman, etc. */`
            let mut comments =
                selects(again).flat_map(|select| &select.cases).flat_map(|case| &case.comments);
            let has_others = comments.any(|said| said.starts_with("other cases"));
            let is_new = own.iter().all(|label| !other.contains(label));
            ensure!(is_same || has_others && is_new, "it has other cases");
            add_cases(&mut first.clone(), again)?;
        }
        (first, again) => ensure!(same(first, again), "it has other fields"),
    }
    Ok(())
}

/// The variants of a structure.
fn selects(members: &[Member]) -> impl Iterator<Item = &Select> {
    members.iter().filter_map(|member| if let Member::Select(select) = member { Some(select) } else { None })
}

/// The values that they have a case for.
fn labels(members: &[Member]) -> Vec<&Label> {
    selects(members).flat_map(|select| select.cases.iter().flat_map(Case::labels)).collect()
}

/// The cases of a variant that another definition of its structure adds. All else has to be the same.
pub fn add_cases(old: &mut [Member], new: &[Member]) -> Result<()> {
    ensure!(old.len() == new.len(), "one has other fields");
    for (old, new) in old.iter_mut().zip(new) {
        match (old, new) {
            (Member::Select(old), Member::Select(new)) if old.on == new.on && old.name == new.name => {
                for case in &new.cases {
                    let mut known = Vec::new();
                    for label in case.labels() {
                        if let Some(own) = old.cases.iter().find(|own| own.labels().any(|own| own == label)) {
                            let is_same = Block::words(&own.members) == Block::words(&case.members);
                            ensure!(is_same, "the case {label:?} is another one");
                            known.push(label);
                        }
                    }
                    old.cases.extend(case.only(|label| !known.contains(&label)));
                }
            }
            (old, new) => {
                let [old, new] =
                    [&*old, new].map(|member| Block::words(std::slice::from_ref(member)).join(" "));
                ensure!(old == new, "`{old}` is `{new}` elsewhere");
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const VARIANT: &str =
        "enum { a(1), b(2), c(3), (255) } K; struct { K k; select (k) { case a: X; } body; } S;";

    /// What becomes of these definitions, each with its text, in one namespace.
    fn world(all: &[(&str, &str, &str)]) -> Result<World> {
        let mut world = World::default();
        for (text, section, definitions) in all {
            let text = SOURCES.iter().position(|source| source.text == *text).unwrap();
            for member in Block::read(definitions)?.members {
                world.define(text, section, &member)?;
            }
        }
        Ok(world)
    }

    /// spec 069 FR1: what an RFC adds to an enumeration or a variant of another one stands beside what was there.
    #[test]
    fn what_several_texts_define_is_put_together() {
        let more =
            "enum { b(2), d(9), (255) } K; struct { K k; select (k) { case a: X; case b: Y; } body; } S;";
        let world = world(&[("rfc5246", "7.4", VARIANT), ("rfc5077", "3.3", more)]).unwrap();
        let Kind::Codes(codes, Some((255, places))) = &world.definitions[&("Tls", "K".to_string())].kind
        else {
            panic!()
        };
        let shown: Vec<_> =
            codes.iter().map(|code| (code.name.as_str(), code.first, code.places.len())).collect();
        assert_eq!((shown, places.len()), (vec![("a", 1, 1), ("b", 2, 2), ("c", 3, 1), ("d", 9, 1)], 2));
        let Kind::Structure(members, None) = &world.definitions[&("Tls12", "S".to_string())].kind else {
            panic!()
        };
        assert_eq!(labels(members).len(), 2);
    }

    /// spec 069 FR1: texts that contradict each other are refused, and so is one that says something else in its appendix.
    #[test]
    fn texts_that_contradict_each_other_are_refused() {
        for (text, section, definitions, why) in [
            ("rfc5077", "3.3", "enum { a(2), (255) } K;", "a is 1 and 2"),
            ("rfc5077", "3.3", "enum { d(9), (65535) } K;", "the largest number is 255, and 65535"),
            ("rfc5077", "3.3", "enum { d(300), (255) } K;", "larger than the largest number"),
            ("rfc5077", "3.3", "struct { K k; select (k) { case a: Y; } body; } S;", "the case"),
            ("rfc5077", "3.3", "struct { K j; select (j) { case b: Y; } body; } S;", "`K j ;` elsewhere"),
            ("rfc5077", "3.3", "struct { uint8 k; } S;", "one has other fields"),
            ("rfc5077", "3.3", "opaque S[4];", "in other words"),
            ("rfc5246", "A.4", "enum { a(1), b(2), (255) } K;", "it has other elements"),
            ("rfc5246", "A.4", "struct { K k; select (k) { case b: X; } body; } S;", "it has other cases"),
            ("rfc5246", "7.4", "enum { a(1), b(2), c(3), (255) } K;", "says the same twice"),
        ] {
            let found = world(&[("rfc5246", "7.4", VARIANT), (text, section, definitions)]).err();
            let found = found.map(|why| format!("{why:#}")).unwrap_or_default();
            assert!(found.contains(why), "{definitions}: `{found}`");
        }
    }

    /// spec 069 FR1: an appendix can have a structure once more with another name in it, which is said, and all else is held to the section that
    /// defines it.
    #[test]
    fn copies_can_have_another_name() {
        const OWN: &str = "struct { select (E) { case implicit: struct { }; case explicit: opaque dh_Yc<1..2^16-1>; } dh_public; } \
                           ClientDiffieHellmanPublic;";
        let copy = OWN.replace("dh_Yc", "DH_Yc");
        let of = |copy: &str| world(&[("rfc5246", "7.4.7.2", OWN), ("rfc5246", "A.4.3", copy)]);
        let found = of(&copy).unwrap();
        let own = &found.definitions[&("Tls12", "ClientDiffieHellmanPublic".to_string())];
        assert_eq!(
            own.note.as_deref(),
            Some("The copy in RFC 5246, A.4.3 has the name `DH_Yc` for `dh_Yc`.")
        );
        assert_eq!((found.read, found.copies, own.places[&9].len()), (2, 1, 2));
        let Kind::Structure(members, _) = &own.kind else { panic!() };
        assert!(Block::words(members).join(" ").contains("opaque dh_Yc"));
        for (copy, why) in [
            (OWN.to_string(), "has the name DH_Yc 0 times"),
            (copy.replace("<1..", "<0.."), "is another one than before"),
            (copy.replace("dh_public", "dh_publics"), "elsewhere"),
        ] {
            let found = of(&copy).err().map(|why| format!("{why:#}")).unwrap_or_default();
            assert!(found.contains(why), "{copy}: `{found}`");
        }
        // Whoever has no section that defines it has no copy.
        assert!(world(&[("rfc5246", "A.4.3", &copy)]).is_err());
        let handshake = |name: &str| format!("struct {{ HandshakeType t; }} {name};");
        let own = handshake("DTLSHandshake");
        let found = world(&[("rfc9147", "5.2", &own), ("rfc9147", "A.2", &handshake("Handshake"))]).unwrap();
        assert!(found.definitions[&("Dtls13", "DTLSHandshake".to_string())].note.is_some());
        assert_eq!(found.definitions.len(), 1);
    }

    /// spec 069 FR1: a structure that two versions of TLS have in the same words is there once.
    #[test]
    fn versions_share_what_is_the_same() {
        let numbers = "uint8 uint16[2]; uint8 uint24[3]; uint8 uint32[4]; uint8 uint64[8];";
        let own = "struct { opaque SHA1Hash[20]; } URLAndHash;";
        let mut world = world(&[
            ("rfc5246", "4.4", numbers),
            ("rfc9846", "3.3", numbers),
            ("rfc6066", "5", own),
            ("rfc5246", "7.4", "struct { uint8 a; } Same; struct { uint8 a; } Other;"),
            ("rfc9846", "4", "struct { uint8 a; } Same; struct { uint16 a; } Other;"),
        ])
        .unwrap();
        world.finish().unwrap();
        let found: Vec<String> =
            world.definitions.keys().map(|(space, own)| format!("{space}.{own}")).collect();
        assert_eq!(found, ["Tls.SHA1Hash", "Tls.Same", "Tls.URLAndHash", "Tls12.Other", "Tls13.Other"]);
    }
}
