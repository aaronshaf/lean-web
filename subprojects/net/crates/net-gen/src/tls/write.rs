//! What the texts define in TLS's presentation language, as Lean: for each a type, and how its values are written (`Net.Codec`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::presentation::{Block, Case, Field, Label, Length, Member, Number, Select, Size, Type, Value};

use super::world::{Code, Definition, Key, Kind, Places, World, camel, enumeration, number_type, said, used};
use super::{Count, NOWHERE, SOURCES, USED};
use crate::lean::{comment, listed, name};
use crate::whole;

/// What the text takes from elsewhere, `Hash.length`, by its name in Lean, each with its type.
type Params = BTreeMap<String, String>;

/// What others need to know of a type to write its values.
#[derive(Clone, Debug, Default)]
struct Signature {
    has_codec: bool,
    /// Whether it goes to the end of its bytes.
    is_whole: bool,
    /// Whether a field with a fixed value is in it.
    has_fixed: bool,
    params: Params,
}

/// How something is written.
#[derive(Clone, Default)]
struct Form {
    /// Its type in Lean, and the definition of that where the text has one.
    of: String,
    key: Option<Key>,
    /// None when nobody writes it.
    codec: Option<String>,
    is_whole: bool,
}

/// A field of a structure.
struct Part {
    name: String,
    form: Form,
    /// The value that it always has.
    default: Option<String>,
    /// What the text's comments say.
    doc: Vec<String>,
    /// What a function gives it: `"tls13 " + Label`.
    given: Option<String>,
}

/// What is written of one definition.
#[derive(Default)]
struct Output {
    lean: String,
    params: Params,
    has_fixed: bool,
}

/// The structure that a field is in.
#[derive(Clone, Default)]
struct Owner {
    /// Its namespace.
    space: &'static str,
    /// Its name in the text, `Handshake`, by which its fields are called.
    name: String,
    /// Its name in Lean.
    path: String,
    /// The fields that are read before, by their names in Lean, with their types.
    fields: Vec<(String, Option<Key>)>,
    /// Fields that say how long something before them is.
    later: BTreeSet<String>,
    /// The case of the variant that it is in, where that is a part of a name.
    arm: Option<String>,
}

pub struct Writer<'a> {
    world: &'a World,
    signatures: BTreeMap<Key, Signature>,
    pub count: Count,
}

impl<'a> Writer<'a> {
    pub fn new(world: &'a World) -> Writer<'a> {
        let count = Count { read: world.read, copies: world.copies, ..Count::default() };
        Writer { world, signatures: BTreeMap::new(), count }
    }

    /// The definitions of a namespace, in the order of the texts, but each behind those that it uses.
    pub fn space(&mut self, space: &'static str) -> Result<String> {
        let own = self.world.definitions.values().filter(|own| own.space == space);
        let mut own: Vec<(usize, &str)> = own.map(|own| (own.order, own.name.as_str())).collect();
        own.sort_unstable();
        let mut body = String::new();
        for (_, name) in own {
            self.write(space, name, &mut Vec::new(), &mut body).with_context(|| format!("{space}.{name}"))?;
        }
        Ok(body)
    }

    fn write(
        &mut self,
        space: &'static str,
        own: &str,
        open: &mut Vec<String>,
        body: &mut String,
    ) -> Result<()> {
        let key = (space, own.to_string());
        let Some(definition) = self.world.definitions.get(&key) else { return Ok(()) };
        if self.signatures.contains_key(&key) {
            return Ok(());
        }
        ensure!(!open.contains(&key.1), "{open:?} use each other");
        open.push(own.to_string());
        for used in used(&definition.kind).iter().filter(|used| *used != own) {
            self.write(space, used, open, body)?;
        }
        open.pop();
        let (lean, signature) = self.definition(definition).with_context(|| own.to_string())?;
        body.push_str(&lean);
        self.signatures.insert(key, signature);
        Ok(())
    }

    fn definition(&mut self, definition: &Definition) -> Result<(String, Signature)> {
        let Definition { space, name: own, kind, places, comments, note, .. } = definition;
        let note = note.as_ref().map_or(String::new(), |note| format!(" {note}"));
        let doc = format!("{}({}){note}", quoted(comments), cited(places));
        let shown = name(own);
        let has_codec = Signature { has_codec: true, ..Signature::default() };
        match kind {
            Kind::Codes(codes, most) => {
                self.count.enumerations += 1;
                self.count.codes += codes.len();
                Ok((codes_lean(&shown, &comment(&doc, 0), codes, most.as_ref()), has_codec))
            }
            Kind::Names(names) => {
                self.count.enumerations += 1;
                self.count.codes += names.len();
                let cases: String = names.iter().map(|case| format!("  | {}\n", name(case))).collect();
                let doc = comment(&doc, 0);
                let lean = format!("\n{doc}inductive {shown} where\n{cases}deriving DecidableEq, Repr\n");
                Ok((lean, Signature::default()))
            }
            Kind::Alias(field) => {
                self.count.types += 1;
                let mut out = Output::default();
                let owner = Owner { space, ..Owner::default() };
                let form = self.form(&owner, field, &mut out)?;
                let body = format!("  {}\n", form.codec.context("an alias that nobody can write")?);
                let Output { params, has_fixed, .. } = out;
                let signature = Signature { has_codec: true, is_whole: form.is_whole, has_fixed, params };
                let codec = codec(own, "", &signature, false, &body);
                Ok((format!("\n{}abbrev {shown} := {}\n{codec}", comment(&doc, 0), form.of), signature))
            }
            Kind::Constant(of, value) => {
                let value = self.constant(space, of, value).with_context(|| own.to_string())?;
                let lean = format!("\n{}def {shown} : {} := {value}\n", comment(&doc, 0), name(of));
                Ok((lean, Signature::default()))
            }
            Kind::Structure(members, operation) => {
                self.count.types += 1;
                // What is done with the bytes of a structure gives other bytes, and those are written.
                let (word, verb) = match operation.as_deref() {
                    None => return self.structure(space, own, &doc, members),
                    // The signature (RFC 5246, 4.7).
                    Some("digitally-signed") => ("Signed", "signs"),
                    Some("stream-ciphered") => ("Plain", "encrypts"),
                    Some(other) => bail!("{other}"),
                };
                let about = format!("What {own} {verb} ({}).", cited(places));
                let (inner, _) = self.structure(space, &format!("{own}.{word}"), &about, members)?;
                let is_whole = word == "Plain";
                let (of, body) =
                    if is_whole { ("Bytes", "  .rest\n") } else { (USED, "  DigitallySigned.codec\n") };
                let signature = Signature { is_whole, ..has_codec };
                let codec = codec(own, "", &signature, false, body);
                Ok((format!("{inner}\n{}abbrev {shown} := {of}\n{codec}", comment(&doc, 0)), signature))
            }
        }
    }

    /// `{ 3, 3 }`, the fields in their order, and `Color.blue`.
    fn constant(&self, space: &'static str, of: &str, value: &Value) -> Result<String> {
        let found = self.world.find(space, of).with_context(|| format!("nobody defines {of}"))?;
        Ok(match (value, &found.kind) {
            (Value::Numbers(numbers), Kind::Structure(members, None)) => {
                let mut fields = Vec::new();
                for member in members {
                    match member {
                        Member::Field(Field {
                            name: Some(own), of: Type::Named(of), length: None, ..
                        }) if number_type(of).is_some() => {
                            fields.push(own);
                        }
                        _ => bail!("{of} has other fields than numbers"),
                    }
                }
                ensure!(fields.len() == numbers.len(), "{of} has {} fields", fields.len());
                let given = fields.iter().zip(numbers);
                let given = given.map(|(field, number)| format!("{} := {}", name(field), number.shown()));
                format!("{{ {} }}", given.collect::<Vec<_>>().join(", "))
            }
            (Value::Name(own), Kind::Codes(codes, _)) => {
                let own = own.strip_prefix(&format!("{of}.")).unwrap_or(own);
                ensure!(codes.iter().any(|code| code.name == own), "{of} has no {own}");
                format!(".{}", name(own))
            }
            _ => bail!("a {of} is {value:?}"),
        })
    }

    /// A structure, or a variant when it is nothing else.
    fn structure(
        &mut self,
        space: &'static str,
        own: &str,
        doc: &str,
        members: &[Member],
    ) -> Result<(String, Signature)> {
        let mut out = Output::default();
        let shown = path(own);
        let mut owner = Owner {
            space,
            name: own.split('.').next().unwrap_or_default().to_string(),
            path: own.to_string(),
            later: later(members),
            ..Owner::default()
        };
        if let [Member::Select(select)] = members
            && select.on != "extensions_present"
        {
            let label = select.name.as_ref().map(|label| format!("What {own} has as its `{label}`. "));
            let doc = label.unwrap_or_default() + doc;
            let form = self.variant(&owner, select, own, &doc, (false, false), &mut out)?;
            let Output { lean, params, has_fixed } = out;
            let has_codec = form.codec.is_some();
            return Ok((lean, Signature { has_codec, is_whole: form.is_whole, has_fixed, params }));
        }
        let parts = self.parts(&mut owner, members, &mut out)?;
        let mut fields = String::new();
        for part in &parts {
            let given = part.given.as_ref().map(|given| format!("It is given `{given}`."));
            let doc = quoted(&part.doc) + &given.unwrap_or_default();
            if !doc.is_empty() {
                fields += &comment(&doc, 2);
            }
            let default = part.default.as_ref().map_or(String::new(), |value| format!(" := {value}"));
            let _ = writeln!(fields, "  {} : {}{default}", part.name, part.form.of);
        }
        let Output { mut lean, params, has_fixed } = out;
        let doc = comment(doc, 0);
        let _ = write!(lean, "\n{doc}structure {shown} where\n{fields}deriving DecidableEq, Repr\n");
        let Some((all, is_whole)) = together(&parts) else {
            return Ok((lean, Signature::default()));
        };
        let names: Vec<&str> = parts.iter().map(|part| part.name.as_str()).collect();
        let (to, from) = match names[..] {
            [] => ("fun _ => {}".to_string(), "fun _ => ()".to_string()),
            [one] => (format!("fun {one} => {{ {one} }}"), format!("(·.{one})")),
            _ => {
                let given: Vec<String> = names.iter().map(|name| format!("x.{name}")).collect();
                let names = names.join(", ");
                (format!("fun ({names}) => {{ {names} }}"), format!("fun x => ({})", given.join(", ")))
            }
        };
        let signature = Signature { has_codec: true, is_whole, has_fixed, params };
        lean += &codec(own, "", &signature, false, &format!("  ({all}).as\n    ({to})\n    ({from})\n"));
        Ok((lean, signature))
    }

    /// The fields of a structure, or of an arm of a variant.
    fn parts(&mut self, owner: &mut Owner, members: &[Member], out: &mut Output) -> Result<Vec<Part>> {
        let mut parts: Vec<Part> = Vec::new();
        let mut members = members.iter().peekable();
        while let Some(member) = members.next() {
            let before = parts.len();
            match member {
                Member::Others(_) => {}
                // A number that only says how many bytes follow. What follows is written behind their number.
                Member::Field(field) if owner.is_length_of(field, members.peek().copied()) => {
                    let what = members.next().context("a length of nothing")?;
                    parts.push(self.counted(owner, field, what, out)?);
                }
                Member::Field(field) => {
                    ensure!(field.more.is_empty() || field.length.is_none(), "two names and a length");
                    // `uint8 major, minor;`
                    for own in [&field.name].into_iter().cloned().chain(field.more.iter().cloned().map(Some))
                    {
                        let mut field = field.clone();
                        (field.name, field.more) = (own, Vec::new());
                        parts.push(self.field_part(owner, &field, out)?);
                    }
                }
                Member::Select(select) if select.on == "extensions_present" => {
                    // "The presence of extensions can be detected by determining whether there are bytes following the
                    // compression_methods at the end of the ClientHello" (RFC 5246, 7.4.1.2).
                    let is = |case: &Case, own: &str| case.labels().eq([&Label::Name(own.into())]);
                    let [without, with] = &select.cases[..] else { bail!("{} cases", select.cases.len()) };
                    ensure!(is(without, "false") && is(with, "true"), "extensions that are there have cases");
                    let is_nothing = Block::words(&without.members).concat() == "struct{};";
                    ensure!(is_nothing, "without extensions there is something else");
                    let [Member::Field(field)] = &with.members[..] else { bail!("extensions are no field") };
                    let form = self.form(owner, field, out)?;
                    let form = Form {
                        of: format!("Option ({})", form.of),
                        key: None,
                        codec: form.codec.map(|codec| format!("({codec}).orNothing")),
                        is_whole: true,
                    };
                    let own = name(field.name.as_deref().context("extensions without a name")?);
                    parts.push(Part { name: own, form, default: None, doc: said(field), given: None });
                }
                Member::Select(select) => {
                    parts.push(self.select_part(owner, select, false, out)?);
                }
            }
            for part in &parts[before..] {
                owner.fields.push((part.name.clone(), part.form.key.clone()));
            }
        }
        Ok(parts)
    }

    /// Bytes or a variant behind the number of their bytes.
    fn counted(&mut self, owner: &Owner, length: &Field, what: &Member, out: &mut Output) -> Result<Part> {
        let Type::Named(of) = &length.of else { bail!("a length that is no number") };
        let bytes = number_type(of).context("a length that is no number")?;
        let most = format!("(2 ^ {} - 1)", 8 * bytes);
        let rest = |own: &str| Form {
            of: "Bytes".into(),
            key: None,
            codec: Some(format!("(Whole.rest.counted {bytes} 0 {most}).called \"{own}\"")),
            is_whole: false,
        };
        let mut doc = said(length);
        let (own, form) = match what {
            // Of a message that is divided, each part has these fields and some of its bytes (RFC 6347, 4.2.3; RFC 9147, 5.5).
            Member::Select(select) if length.name.as_deref() == Some("fragment_length") => {
                let own = format!("{}.{}", owner.path, camel(select.name.as_deref().unwrap_or("Variant")));
                let about = format!("What follows the fields of {}, by their selector.", owner.path);
                let mut inner = Output::default();
                self.variant(owner, select, &own, &about, (true, false), &mut inner)?;
                out.lean += &inner.lean;
                ("fragment".to_string(), rest("fragment"))
            }
            Member::Select(select) => {
                let part = self.select_part(owner, select, true, out)?;
                let Form { of, codec, is_whole, .. } = part.form;
                let whole = |codec: String| if is_whole { codec } else { format!("({codec}).whole") };
                let codec = codec.map(|codec| format!("({}).counted {bytes} 0 {most}", whole(codec)));
                doc.extend(part.doc);
                (part.name, Form { of, key: None, codec, is_whole: false })
            }
            Member::Field(content) => {
                doc.extend(said(content));
                let own = content.name.as_deref().context("bytes without a name")?;
                (name(own), rest(own))
            }
            Member::Others(_) => bail!("a length of nothing"),
        };
        Ok(Part { name: own, form, default: None, doc, given: None })
    }

    fn select_part(
        &mut self,
        owner: &Owner,
        select: &Select,
        has_length: bool,
        out: &mut Output,
    ) -> Result<Part> {
        let label = select.name.as_deref().unwrap_or("variant");
        let own = format!("{}.{}", owner.path, camel(label));
        let about = format!("What stands in {} for each value of its selector.", owner.path);
        let mut inner = Output::default();
        let form = self.variant(owner, select, &own, &about, (has_length, true), &mut inner)?;
        out.lean += &inner.lean;
        out.has_fixed |= inner.has_fixed;
        // What decides is a field of the structure, or something from elsewhere.
        let is_field = |param: &String| owner.fields.iter().any(|(field, _)| field == param);
        out.params.extend(inner.params.into_iter().filter(|(param, _)| !is_field(param)));
        Ok(Part { name: name(label), form, default: None, doc: vec![], given: None })
    }

    fn field_part(&mut self, owner: &Owner, field: &Field, out: &mut Output) -> Result<Part> {
        let own = field.name.as_deref().unwrap_or(match field.operation.as_deref() {
            None => "value",
            Some("digitally-signed") => "signed",
            Some(_) => "encrypted",
        });
        let mut form = self.form(owner, field, out)?;
        let (mut default, mut given) = (None, None);
        if let Some(value) = &field.value {
            let kind = form.key.as_ref().map(|key| &self.world.definitions[key].kind);
            default = match (value, kind) {
                (Value::Number(number), None | Some(Kind::Alias(_))) => Some(number.shown()),
                // `{ 254, 253 }` are the bytes of a number.
                (Value::Numbers(numbers), None | Some(Kind::Alias(_))) => {
                    Some(numbers.iter().fold(0, |value, number| value * 256 + number.value).to_string())
                }
                (Value::Name(own), Some(Kind::Codes(codes, _))) => {
                    ensure!(codes.iter().any(|code| code.name == *own), "{own} is no value of its type");
                    Some(format!(".{}", name(own)))
                }
                // `= Length`, `= "tls13 " + Label`: what a function gives it.
                (Value::Name(own), None) => {
                    given = Some(own.clone());
                    None
                }
                (Value::Text(text, own), None) => {
                    given = Some(format!("{text} + {own}"));
                    None
                }
                _ => bail!("{own} has the value {value:?}"),
            };
            if let Some(value) = &default {
                form.codec = form.codec.map(|codec| format!("({codec}).fixed isFixed {value}"));
                out.has_fixed = true;
            }
        }
        if owner.later.contains(own) {
            // It is read behind what it is the length of, so whoever reads that has to know it, and this one has to be the same.
            let param = name(own);
            form.codec = form.codec.map(|codec| format!("({codec}).only (· == {param}) .value"));
        }
        form.codec = form.codec.map(|codec| format!("({codec}).called \"{own}\""));
        Ok(Part { name: name(own), form, default, doc: said(field), given })
    }

    /// How a type of the text is named from a namespace. In its own structure a field can hide it, and Lean has an `Empty` too.
    fn path(&self, key: &Key, owner: &Owner) -> String {
        let own = name(&key.1);
        let is_hidden = owner.fields.iter().any(|(field, _)| *field == own);
        if key.0 != owner.space || is_hidden { format!("{}.{own}", key.0) } else { own }
    }

    /// How a field is written, without its name and its value.
    fn form(&mut self, owner: &Owner, field: &Field, out: &mut Output) -> Result<Form> {
        if let Some(operation) = &field.operation {
            return self.operation(owner, field, operation, out);
        }
        let of = match &field.of {
            Type::Named(of) => of,
            Type::Enumeration(elements) => {
                // `enum { change_cipher_spec(1), (255) } type;`
                let own = format!("{}.{}", owner.path, camel(field.name.as_deref().unwrap_or("Value")));
                let Kind::Codes(codes, most) = enumeration(elements, &Places::new())? else {
                    bail!("no numbers")
                };
                let doc = comment(&format!("The values of a field of {}.", owner.path), 0);
                out.lean += &codes_lean(&own, &doc, &codes, most.as_ref());
                self.count.enumerations += 1;
                self.count.codes += codes.len();
                return Ok(Form { codec: Some(format!("{own}.codec")), of: own, key: None, is_whole: false });
            }
            Type::Structure(_, members) => {
                ensure!(members.is_empty(), "a structure inside of another one");
                let codec = Some("Codec.nothing".into());
                return Ok(Form { of: "Unit".into(), key: None, codec, is_whole: false });
            }
        };
        let is_bytes = of == "opaque" || number_type(of) == Some(1) && field.length.is_some();
        let form = if is_bytes {
            Form { of: "Bytes".to_string(), codec: Some(String::new()), ..Form::default() }
        } else if let Some(bytes) = number_type(of) {
            Form { of: "Nat".to_string(), codec: Some(format!("Codec.number {bytes}")), ..Form::default() }
        } else {
            let found = self.world.find(owner.space, of).with_context(|| format!("nobody defines {of}"))?;
            let key = (found.space, found.name.clone());
            let signature = self.signatures.get(&key).with_context(|| format!("{of} is not written yet"))?;
            let mut inside = owner.clone();
            inside.fields.extend(field.name.as_deref().map(|own| (name(own), None)));
            let path = self.path(&key, &inside);
            out.params.extend(signature.params.clone());
            out.has_fixed |= signature.has_fixed;
            let given: String = signature.params.keys().map(|param| format!(" {param}")).collect();
            let codec = match (signature.has_fixed, given.is_empty()) {
                (true, _) => format!("({path}.layout isFixed{given})"),
                (false, true) => format!("{path}.codec"),
                (false, false) => format!("({path}.codec{given})"),
            };
            let codec = signature.has_codec.then_some(codec);
            Form { of: path, key: Some(key), codec, is_whole: signature.is_whole }
        };
        let Some(length) = &field.length else {
            ensure!(!is_bytes, "a byte that is nothing");
            return Ok(form);
        };
        ensure!(!form.is_whole, "{of} has no end of its own");
        let one = form.codec.context("elements that nobody can write")?;
        let list = if is_bytes { "Bytes".to_string() } else { format!("List {}", form.of) };
        let whole = if is_bytes { "Whole.rest".to_string() } else { format!("(Whole.many {one})") };
        let codec = match length {
            Length::Fixed(size) => {
                let size = size_of(owner, size, out);
                if is_bytes { format!("Codec.bytes {size}") } else { format!("{whole}.sized {size}") }
            }
            Length::Between(first, last) => {
                let Size::Number(most) = last else { bail!("a longest length with a name") };
                let first = first.as_ref().context("no shortest length")?;
                format!(
                    "{whole}.counted {} {} {}",
                    bytes_for(most.value),
                    size_of(owner, first, out),
                    shown(most)
                )
            }
        };
        Ok(Form { of: list, key: None, codec: Some(codec), is_whole: false })
    }

    /// What is signed or encrypted is a structure of its own, and what is written is what comes out (RFC 5246, 4.7).
    fn operation(&mut self, owner: &Owner, field: &Field, operation: &str, out: &mut Output) -> Result<Form> {
        let is_signed = operation == "digitally-signed";
        if let Type::Structure(_, members) = &field.of {
            let (word, verb) = if is_signed { ("Signed", "signs") } else { ("Plain", "encrypts") };
            let arm = owner.arm.as_ref().map(|arm| format!(".{arm}")).unwrap_or_default();
            let own = format!("{}{arm}.{word}", owner.path);
            let (lean, _) =
                self.structure(owner.space, &own, &format!("What {} {verb}.", owner.path), members)?;
            out.lean += &lean;
        }
        let (of, codec, is_whole) = match operation {
            // "A digitally-signed element is encoded as a struct DigitallySigned"
            "digitally-signed" => (USED, "DigitallySigned.codec", false),
            // "A public-key-encrypted element is encoded as an opaque vector <0..2^16-1>"
            "public-key-encrypted" => ("Bytes", "Whole.rest.counted 2 0 (2 ^ 16 - 1)", false),
            _ => ("Bytes", "Whole.rest", true),
        };
        Ok(Form { of: of.into(), key: None, codec: Some(codec.into()), is_whole })
    }

    /// What decides a variant, a field of its structure or something from elsewhere, and its type when that is no number.
    fn selector(&self, owner: &Owner, on: &str) -> Result<(String, Option<&'a Definition>)> {
        let last = on.rsplit('.').next().unwrap_or(on);
        if let Some((of, _)) = on.split_once('.') {
            let is_known = of == owner.name || of == NOWHERE || self.world.find(owner.space, of).is_some();
            ensure!(is_known, "nobody defines {of}");
        }
        let no_number = |key: &Key| {
            let definition = &self.world.definitions[key];
            (!matches!(definition.kind, Kind::Alias(_))).then_some(definition)
        };
        // `select (msg_type)`, `select (Handshake.msg_type)`, and `select (HandshakeType)` behind `HandshakeType msg_type;`.
        let is_it = |(field, key): &&(String, Option<Key>)| {
            *field == name(last) || key.as_ref().is_some_and(|(_, of)| of == on)
        };
        if let Some((field, key)) = owner.fields.iter().rev().find(is_it) {
            return Ok((field.clone(), key.as_ref().and_then(no_number)));
        }
        let of = if self.world.find(owner.space, on).is_some() {
            on.to_string()
        } else {
            // `Handshake.msg_type` has the type that the field has there, and `certificate_type` one with its name.
            let field = on.split_once('.').and_then(|(of, _)| self.world.find(owner.space, of));
            let of_field = field.and_then(|found| match &found.kind {
                Kind::Structure(members, _) => members.iter().find_map(|member| match member {
                    Member::Field(Field { name: Some(own), of: Type::Named(of), .. }) if own == last => {
                        Some(of.clone())
                    }
                    _ => None,
                }),
                _ => None,
            });
            of_field.unwrap_or_else(|| camel(last))
        };
        let found =
            self.world.find(owner.space, &of).with_context(|| format!("nobody says what `{on}` is"))?;
        let param = if on == of { on[..1].to_lowercase() + &on[1..] } else { last.to_string() };
        Ok((name(&param), no_number(&(found.space, found.name.clone()))))
    }

    /// The type of a variant and how it is written, by the value of its selector. It can have a length before it, and be only a part of what
    /// the text has a name for.
    fn variant(
        &mut self,
        owner: &Owner,
        select: &Select,
        own: &str,
        doc: &str,
        (has_length, is_part): (bool, bool),
        out: &mut Output,
    ) -> Result<Form> {
        let (selector, decides) = self.selector(owner, &select.on)?;
        let is_read = owner.fields.iter().any(|(field, _)| *field == selector);
        let known: Option<Vec<&String>> = match decides.map(|decides| &decides.kind) {
            None => None,
            Some(Kind::Codes(codes, _)) => Some(codes.iter().map(|code| &code.name).collect()),
            Some(Kind::Names(names)) => Some(names.iter().collect()),
            Some(_) => bail!("{selector} is no enumeration"),
        };
        let is_named = matches!(decides, Some(Definition { kind: Kind::Names(_), .. }));
        let mut arms = Vec::new();
        let mut inner = Output::default();
        let is_signed = |member: &&Member| {
            matches!(member, Member::Field(Field { operation: Some(_), of: Type::Structure(..), .. }))
        };
        let signed = select.cases.iter().flat_map(|case| &case.members).filter(is_signed).count();
        for case in &select.cases {
            for (i, label) in case.labels().enumerate() {
                let (arm, pattern) = match (label, &known) {
                    (Label::Name(own), Some(known)) => {
                        ensure!(known.contains(&own), "{own} is no value of {selector}");
                        (own.clone(), format!(".{}", name(own)))
                    }
                    (Label::Number(number), None) => (format!("v{}", number.shown()), number.shown()),
                    _ => bail!("{label:?} is no value of {selector}"),
                };
                let mut inside = Owner {
                    fields: Vec::new(),
                    later: BTreeSet::new(),
                    arm: (signed > 1).then(|| arm.clone()),
                    ..owner.clone()
                };
                let mut body = Output::default();
                let parts = self.parts(&mut inside, &case.members, &mut body)?;
                ensure!(parts.iter().all(|part| part.default.is_none()), "a fixed value in a variant");
                // The same structures for several values are written once.
                if i == 0 {
                    inner.lean += &body.lean;
                }
                inner.params.extend(body.params);
                inner.has_fixed |= body.has_fixed;
                let doc = parts.iter().flat_map(|part| part.doc.clone());
                let doc: Vec<String> = case.comments.iter().cloned().chain(doc).collect();
                arms.push(Arm { name: name(&arm), pattern, parts, doc });
            }
        }
        // Where the number of bytes stands before it, what nobody knows can be passed over.
        let is_all = is_named && known.is_some_and(|known| known.len() == arms.len());
        let has_other = has_length && !is_all;
        out.lean += &inner.lean;
        out.params.extend(inner.params);
        out.has_fixed |= inner.has_fixed;
        if !select.below.is_empty() {
            let _ = write!(out.lean, "\n/-! {}-/\n", quoted(&select.below));
        }
        out.lean += &inductive(&path(own), doc, &arms, has_other);
        let codecs: Option<Vec<(String, bool)>> = arms.iter().map(|arm| together(&arm.parts)).collect();
        let is_whole = has_length || codecs.iter().flatten().any(|(_, is_whole)| *is_whole);
        let Some(codecs) = codecs else {
            return Ok(Form { of: path(own), is_whole, ..Form::default() });
        };
        let mut lines = String::new();
        for (arm, (codec, own_whole)) in arms.iter().zip(codecs) {
            let codec =
                if is_whole && !own_whole { format!("({codec}).whole") } else { format!("({codec})") };
            let is_only = arms.len() == 1 && !has_other;
            let _ = write!(lines, "  | {} => {codec}{}", arm.pattern, arm.map(is_only));
        }
        if has_other {
            let _ = write!(lines, "  | _ => Whole.rest{}", Arm::other().map(false));
        } else if !is_all {
            lines += "  | _ => .never .variant\n";
        }
        let selector_type = decides.map_or("Nat".to_string(), |of| {
            let own = name(&of.name);
            if of.space == owner.space { own } else { format!("{}.{own}", of.space) }
        });
        out.params.insert(selector.clone(), selector_type);
        let signature =
            Signature { has_codec: true, is_whole, has_fixed: out.has_fixed, params: out.params.clone() };
        let body = format!("  match {selector} with\n{lines}");
        let by = match is_read {
            true => ", by what decides it",
            // `Signature` can have another algorithm in it than the one that decided how it is read.
            false => ", by what decides it, which is from elsewhere and not compared with what is read here",
        };
        out.lean += &codec(own, by, &signature, is_part, &body);
        let given: String = out.params.keys().map(|param| format!(" {param}")).collect();
        let how = if out.has_fixed { "layout isFixed" } else { "codec" };
        Ok(Form { of: path(own), key: None, codec: Some(format!("({}.{how}{given})", path(own))), is_whole })
    }
}

/// What a variant is for one value of its selector.
struct Arm {
    name: String,
    /// The value of the selector.
    pattern: String,
    parts: Vec<Part>,
    doc: Vec<String>,
}

impl Arm {
    /// What stands for a value of the selector that has no case.
    fn other() -> Arm {
        let form = Form { of: "Bytes".into(), ..Form::default() };
        let part = Part { name: "value".into(), form, default: None, doc: vec![], given: None };
        Arm { name: "other".into(), pattern: "_".into(), parts: vec![part], doc: vec![] }
    }

    /// The fields that say something. A structure without fields does not.
    fn fields(&self) -> Vec<&Part> {
        self.parts.iter().filter(|part| part.form.of != "Unit").collect()
    }

    /// From what its codec has to this arm of the variant, and back.
    fn map(&self, is_only: bool) -> String {
        let own = &self.name;
        let fields = self.fields();
        let names: Vec<&str> = fields.iter().map(|part| part.name.as_str()).collect();
        let (to, from, given) = match (&names[..], self.parts.len()) {
            ([], _) => (format!("(fun _ => .{own})"), format!(".{own}"), "()".to_string()),
            ([one], 1) => (format!(".{own}"), format!(".{own} {one}"), one.to_string()),
            _ => (
                format!("(fun ({}) => .{own} {})", names.join(", "), names.join(" ")),
                format!(".{own} {}", names.join(" ")),
                format!("({})", names.join(", ")),
            ),
        };
        let other = if is_only { "" } else { " | _ => none" };
        format!(
            ".map {to} (fun | {from} => some {given}{other})\n      \
             (fun _ b h => by cases b <;> cases h <;> rfl) (fun _ _ _ => rfl)\n"
        )
    }
}

/// The type of a variant.
fn inductive(shown: &str, doc: &str, arms: &[Arm], has_other: bool) -> String {
    let mut out = format!("\n{}inductive {shown} where\n", comment(doc, 0));
    for arm in arms {
        if !arm.doc.is_empty() {
            out += &comment(&quoted(&arm.doc), 2);
        }
        let fields = arm.fields();
        let fields = fields.iter().map(|part| format!(" ({} : {})", part.name, part.form.of));
        let _ = writeln!(out, "  | {}{}", arm.name, fields.collect::<String>());
    }
    if has_other {
        out += "  /-- What stands for a value that is none of these. -/\n  | other (value : Bytes)\n";
    }
    out + "deriving DecidableEq, Repr\n"
}

/// How a type is written. Where a field has a fixed value, others may have put another one there: then there is a second reader, but not for
/// a part of something else.
fn codec(own: &str, by: &str, signature: &Signature, is_part: bool, body: &str) -> String {
    let shown = path(own);
    let Signature { is_whole, has_fixed, params, .. } = signature;
    let kind = if *is_whole { "Whole" } else { "Codec" };
    let typed: String = params.iter().map(|(param, of)| format!(" ({param} : {of})")).collect();
    let given: String = params.keys().map(|param| format!(" {param}")).collect();
    let about = |more: &str| comment(&format!("How {own} is written{by}.{more}"), 0);
    if !has_fixed {
        return format!("\n{}def {shown}.codec{typed} : {kind} {shown} :=\n{body}", about(""));
    }
    let fixed =
        about(" With `isFixed`, a field that has a fixed value in the text has that one and no other.");
    let layout = format!("\n{fixed}def {shown}.layout (isFixed : Bool){typed} : {kind} {shown} :=\n{body}");
    if is_part {
        return layout;
    }
    let received = comment(
        &format!(
            "How {own} is read when others may have put something else where the text has a fixed value."
        ),
        0,
    );
    format!(
        "{layout}\n{}def {shown}.codec{typed} : {kind} {shown} :=\n  {shown}.layout true{given}\n\n\
         {received}def {shown}.received{typed} : {kind} {shown} :=\n  {shown}.layout false{given}\n",
        about("")
    )
}

impl Owner {
    /// Whether a field only says how many bytes what follows it has: `uint24 length; select …`, and
    /// `uint16 length; opaque fragment[TLSPlaintext.length];`.
    fn is_length_of(&self, field: &Field, next: Option<&Member>) -> bool {
        let own = field.name.as_deref().unwrap_or_default();
        if !["length", "fragment_length"].contains(&own) {
            return false;
        }
        match next {
            Some(Member::Select(_)) => true,
            Some(Member::Field(Field {
                length: Some(Length::Fixed(Size::Name(size))),
                of: Type::Named(of),
                ..
            })) => {
                // The names of records: `TLSPlaintext`, `TLSCompressed`, `DTLSCiphertext`.
                let is_record = |of: &str| {
                    ["Plaintext", "Compressed", "Ciphertext"].iter().any(|word| of.ends_with(word))
                };
                let is_it = match size.split_once('.') {
                    None => size == own,
                    Some((of, last)) => last == own && (of == self.name || is_record(of)),
                };
                of == "opaque" && is_it
            }
            _ => false,
        }
    }
}

/// The names of the fields that say how long a field before them is.
fn later(members: &[Member]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for (i, member) in members.iter().enumerate() {
        if let Member::Field(Field { length: Some(Length::Fixed(Size::Name(size))), .. }) = member {
            let last = size.rsplit('.').next().unwrap_or(size);
            let is_it = |member: &Member| matches!(member, Member::Field(_)) && member.name() == Some(last);
            if members[i + 1..].iter().any(is_it) {
                found.insert(last.to_string());
            }
        }
    }
    found
}

/// The parts one after the other, and whether the last one goes to the end; none when one of them is never written.
fn together(parts: &[Part]) -> Option<(String, bool)> {
    let Some((last, before)) = parts.split_last() else { return Some(("Codec.nothing".into(), false)) };
    let is_whole = last.form.is_whole;
    if before.iter().any(|part| part.form.is_whole) {
        return None;
    }
    let word = if is_whole { "andAll" } else { "and" };
    let mut out = String::new();
    for part in before {
        let _ = write!(out, "({}).{word} fun {} =>\n  ", part.form.codec.as_ref()?, part.name);
    }
    Some((out + last.form.codec.as_ref()?, is_whole))
}

/// A number, a field that was read before, or something from elsewhere.
fn size_of(owner: &Owner, size: &Size, out: &mut Output) -> String {
    let own = match size {
        Size::Number(number) => return shown(number),
        Size::Name(own) => own,
    };
    let last = own.rsplit('.').next().unwrap_or(own);
    let is_own = own.split_once('.').is_none_or(|(of, _)| of == owner.name);
    if is_own && owner.fields.iter().any(|(field, _)| *field == name(last)) {
        return name(last);
    }
    let param = if is_own { name(last) } else { own.replace('.', "_") };
    out.params.insert(param.clone(), "Nat".into());
    param
}

/// How many bytes a number up to this one takes.
fn bytes_for(most: u64) -> u64 {
    (1..8).find(|bytes| most < 1 << (8 * bytes)).unwrap_or(8)
}

/// A number as Lean has it, close to how the text writes it.
fn shown(number: &Number) -> String {
    let own = number.shown();
    if own.contains('^') { format!("({})", own.replace('^', " ^ ").replace('-', " - ")) } else { own }
}

/// The name of a type that has a name in the text, or of one inside of it: `Handshake.Body`.
fn path(own: &str) -> String {
    // The text has a dot in one name, `ASN.1Cert`.
    let is_inside = own.split('.').skip(1).all(|part| part.starts_with(|c: char| c.is_ascii_alphabetic()));
    if is_inside { own.split('.').map(name).collect::<Vec<_>>().join(".") } else { name(own) }
}

/// Comments of a text as a comment of ours has them.
fn quoted(comments: &[String]) -> String {
    comments.iter().map(|said| format!("\"{said}\" ")).collect()
}

/// `RFC 9846, 4.2.2 and B.3.1; RFC 5246, 7.4.1.2`, and behind them the sections that say more than what is written of them:
/// `see RFC 5246, A.1`.
fn cited(places: &Places) -> String {
    let (mut own, mut named) = (Vec::new(), Vec::new());
    for (text, sections) in places {
        let text = SOURCES[*text].text;
        let is_whole = |section: &&String| whole::has(text, section);
        let (whole, more): (Vec<&String>, Vec<&String>) = sections.iter().partition(is_whole);
        for (found, sections, word) in [(&mut own, whole, ""), (&mut named, more, "see ")] {
            let sections: Vec<String> = sections.into_iter().cloned().collect();
            if !sections.is_empty() {
                found.push(format!("{word}{}, {}", super::cited(text), listed(&sections)));
            }
        }
    }
    own.extend(named);
    own.join("; ")
}

/// Codes as Lean: a number with names for some of its values.
fn codes_lean(shown: &str, doc: &str, codes: &[Code], most: Option<&(u64, Places)>) -> String {
    let largest = codes.iter().map(|code| code.last.unwrap_or(code.first));
    let largest = largest.chain(most.map(|most| most.0)).max().unwrap_or(0);
    let bytes = bytes_for(largest);
    let mut out =
        format!("\n{doc}structure {shown} where\n  value : Nat\nderiving DecidableEq\n\nnamespace {shown}\n");
    let digits = usize::try_from(2 * bytes).unwrap_or(2) + 2;
    for code in codes.iter().filter(|code| code.last.is_none()) {
        let cited = if code.places.is_empty() { String::new() } else { format!("({})", cited(&code.places)) };
        let doc = quoted(&code.comments) + &cited;
        let doc = if doc.is_empty() { doc } else { comment(&doc, 0) };
        let _ = write!(
            out,
            "\n{doc}@[match_pattern] abbrev {} : {shown} := ⟨{:#0digits$x}⟩\n",
            name(&code.name),
            code.first
        );
    }
    let mut ranges: BTreeMap<&str, Vec<&Code>> = BTreeMap::new();
    codes.iter().filter(|code| code.last.is_some()).for_each(|code| {
        ranges.entry(&code.name).or_default().push(code);
    });
    for (own, ranges) in ranges {
        let one = |code: &&Code| {
            let last = code.last.unwrap_or(code.first);
            format!("({:#x} ≤ code.value && code.value ≤ {last:#x})", code.first)
        };
        let mut places = Places::new();
        for (text, sections) in ranges.iter().flat_map(|code| &code.places) {
            let own = places.entry(*text).or_default();
            let new: Vec<String> = sections.iter().filter(|one| !own.contains(one)).cloned().collect();
            own.extend(new);
        }
        let said: String = ranges.iter().map(|code| quoted(&code.comments)).collect();
        let is = ranges.iter().map(one).collect::<Vec<_>>().join(" ||\n    ");
        let doc = format!("Whether a code is one of those that are called {own}. {said}({})", cited(&places));
        let doc = comment(&doc, 0);
        let _ = write!(out, "\n{doc}def {} (code : {shown}) : Bool :=\n  {is}\n", name(own));
    }
    let mut seen = BTreeSet::new();
    let is_first = |code: &&Code| code.last.is_none() && seen.insert(code.first);
    let names = codes.iter().filter(is_first).map(|code| format!("({:#x}, \"{}\")", code.first, code.name));
    let names: Vec<String> = names.collect();
    let lines: Vec<String> = names.chunks(4).map(|line| line.join(", ")).collect();
    let _ = write!(
        out,
        "\n/-- The codes that have a name. -/\ndef names : List (Nat × String) := [\n  {}]\n\n\
         instance : Repr {shown} := ⟨fun code _ => shownCode names code.value⟩\n",
        lines.join(",\n  ")
    );
    // "An enumerated occupies as much space in the byte stream as would its maximal defined ordinal value" (RFC 9846, 3.5)
    let of = most.filter(|(_, places)| !places.is_empty());
    let of = of.map_or(String::new(), |(_, places)| format!(" ({})", cited(places)));
    let doc = comment(&format!("How a code is written: with room for {largest}{of}."), 0);
    let _ = write!(
        out,
        "\n{doc}def codec : Codec {shown} :=\n  (Codec.number {bytes}).as mk value\n\nend {shown}\n"
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn written(definitions: &str) -> Result<String> {
        let mut world = World::default();
        let text = SOURCES.iter().position(|source| source.text == "rfc9846").unwrap();
        for member in Block::read(definitions)?.members {
            world.define(text, "4", &member)?;
        }
        let mut writer = Writer::new(&world);
        Ok(writer.space("Tls")? + &writer.space("Tls13")?)
    }

    /// spec 069 FR1: the field that decides a variant, the length that only counts what follows it, and a value that is fixed.
    #[test]
    fn a_structure_is_a_type_and_its_codec() {
        let lean = written(
            "struct { uint8 kind; uint16 length; select (S.kind) { case 1: uint8 one; } body; uint8 end = 7; /* last */ } S;",
        )
        .unwrap();
        for line in [
            "inductive S.Body where\n  | v1 (one : Nat)\n",
            "def S.Body.codec (kind : Nat) : Whole S.Body :=\n  match kind with\n  | 1 =>",
            "structure S where\n  kind : Nat\n  body : S.Body\n  /-- \"last\" -/\n  «end» : Nat := 7\nderiving",
            "def S.layout (isFixed : Bool) : Codec S :=\n  (((Codec.number 1).called \"kind\").and fun kind =>\n",
            "  (((S.Body.codec kind)).counted 2 0 (2 ^ 16 - 1)).and fun body =>\n",
            "  ((Codec.number 1).fixed isFixed 7).called \"end\").as\n",
            "def S.codec : Codec S :=\n  S.layout true\n",
            "def S.received : Codec S :=\n  S.layout false\n",
        ] {
            assert!(lean.contains(line), "`{line}` is not in {lean}");
        }
    }

    /// spec 069 FR1: what nobody defines, and what nobody could read back, is refused.
    #[test]
    fn what_has_no_form_is_refused() {
        for (definitions, why) in [
            ("struct { Other a; } S;", "nobody defines Other"),
            ("struct { T a; } S; struct { S a; } T;", "use each other"),
            ("struct { uint8 a; select (b) { case 1: uint8 c; }; } S;", "nobody says what `b` is"),
            (
                "enum { x(1), (255) } K; struct { K a; select (a) { case y: uint8 c; }; } S;",
                "y is no value of a",
            ),
            ("enum { x(1), (255) } K; struct { K a = y; } S;", "y is no value of its type"),
            ("struct { opaque a; } S;", "a byte that is nothing"),
        ] {
            let found = written(definitions).err().map(|why| format!("{why:#}")).unwrap_or_default();
            assert!(found.contains(why), "{definitions}: `{found}`");
        }
    }
}
