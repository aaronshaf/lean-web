//! The realm's tables: the intrinsic objects with their properties, and the properties of the global
//! object (spec 010 FR1, FR4).
//!
//! The standard spreads an object over several clauses: what it is, a clause for each property, and
//! §18 for what holds unless a clause says otherwise. Every value here comes from the transcription.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};

use crate::code::{Code, apply, atom, boolean, name, quoted, table};
use crate::corrections::LEFT_OUT;
use crate::edition::Transcribed;
use crate::file::{Header, Item, Kind};
use crate::lean::literal;
use crate::members;
use crate::program::alg_id;
use crate::term::{Line, Term};

/// What the tables of a program say about its realms.
pub struct Realm {
    pub intrinsics: Code,
    pub globals: Code,
    /// Functions whose steps the text gives in a sentence: the id of the algorithm, the clause.
    pub simple: Vec<(String, String)>,
}

/// A property's key.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Key {
    Text(String),
    Symbol(String),
}

/// A property of an object, in the order of the standard.
struct Property {
    key: Key,
    definition: Definition,
    only: Only,
    /// The correction of the profiles that have its setter, where the others have the getter alone.
    setter: Option<String>,
}

/// The correction that a profile has when it has a property, or, with `false`, when it does not have it.
type Only = Option<(String, bool)>;

enum Definition {
    Data {
        value: Code,
        attributes: [bool; 3],
    },
    /// The getter, the setter, whether it is enumerable, whether it is configurable.
    Accessor {
        get: Option<Code>,
        set: Option<Code>,
        attributes: [bool; 2],
    },
}

/// An intrinsic object.
#[derive(Default)]
struct Object<'a> {
    clause: String,
    facts: Vec<&'a Term>,
    /// The function it is.
    function: Option<&'a Header>,
    /// Whether its [[Prototype]] is *null* although no fact says so.
    bare: bool,
    properties: Vec<Property>,
}

/// The arguments of the facts of a kind.
fn all<'a>(facts: &[&'a Term], kind: &str) -> Vec<&'a [Term]> {
    facts.iter().filter(|f| f.parts()[0].text() == kind).map(|f| f.parts()[1].parts()).collect()
}

/// The arguments of the first fact of a kind.
fn fact<'a>(facts: &[&'a Term], kind: &str) -> Option<&'a [Term]> {
    all(facts, kind).into_iter().next()
}

/// What the facts of a kind say about the thing they name first: `slot([[Prototype]], %Object%)`.
fn about<'a>(facts: &[&'a Term], kind: &str, what: &str) -> Option<&'a Term> {
    all(facts, kind).into_iter().find(|args| args[0].parts()[0].text() == what).map(|args| &args[1])
}

/// Which profiles have a property, by what is said about it.
fn only(facts: &[&Term]) -> Result<Only> {
    let named = |kind: &str| fact(facts, kind).map(|args| args[0].parts()[0].text().to_string());
    match (named("has"), named(LEFT_OUT)) {
        (Some(added), None) => Ok(Some((added, true))),
        (None, Some(left_out)) => Ok(Some((left_out, false))),
        (None, None) => Ok(None),
        (Some(added), Some(left_out)) => bail!("{added} adds it, and {left_out} leaves it out"),
    }
}

/// The value of a field of a Record: `{ [[Writable]]: false }`.
fn flag(record: &Term, field: &str) -> Result<bool> {
    let fields = record.parts().get(1).context("attributes are a Record")?.parts();
    let found = fields.iter().find(|f| f.parts()[0].text() == field);
    match found.map(|f| &f.parts()[1]) {
        Some(Term::Node("true", _)) => Ok(true),
        Some(Term::Node("false", _)) => Ok(false),
        _ => bail!("no attribute [[{field}]]"),
    }
}

fn attributes(record: &Term) -> Result<[bool; 3]> {
    Ok([flag(record, "Writable")?, flag(record, "Enumerable")?, flag(record, "Configurable")?])
}

/// What holds unless a clause says otherwise (§18).
struct Defaults {
    data: [bool; 3],
    accessor: [bool; 2],
    /// The [[Prototype]] of functions and of other objects.
    function: String,
    object: String,
}

impl Defaults {
    fn read(facts: &[&Term]) -> Result<Defaults> {
        let of = |kind: &str| fact(facts, kind).with_context(|| format!("no default for {kind}"));
        let intrinsic = |kind: &str| match &of(kind)?[0] {
            Term::Node("intrinsic", parts) => Ok(parts[0].text().to_string()),
            other => bail!("the default for {kind} is {other:?}"),
        };
        // CreateBuiltinFunction gives these to *"length"* and *"name"* (§10.3.4), in the machine too.
        for args in all(facts, "attributesOf") {
            ensure!(attributes(&args[1])? == [false, false, true], "the attributes of {:?}", args[0]);
        }
        let accessor = &of("accessorAttributes")?[0];
        Ok(Defaults {
            data: attributes(&of("dataAttributes")?[0])?,
            accessor: [flag(accessor, "Enumerable")?, flag(accessor, "Configurable")?],
            function: intrinsic("functionPrototype")?,
            object: intrinsic("objectPrototype")?,
        })
    }
}

/// A path without the marks of intrinsics: `%TypedArray%.from` is `TypedArray.from`.
fn plain(path: &str) -> String {
    path.replace('%', "")
}

/// The object a property is of and its key, from the property's path: `Promise.prototype.then`,
/// `Promise [ %Symbol.species% ]`. None for a property of the global object.
fn place(path: &str) -> (Option<String>, Key) {
    let path = plain(path);
    // Some headings have no space before the bracket.
    if let Some((owner, symbol)) = path.strip_suffix(" ]").and_then(|p| p.split_once("[ ")) {
        return (Some(owner.trim_end().to_string()), Key::Symbol(symbol.to_string()));
    }
    match path.rsplit_once('.') {
        Some((owner, key)) => (Some(owner.to_string()), Key::Text(key.to_string())),
        None => (None, Key::Text(path)),
    }
}

/// The intrinsics that a term names.
fn intrinsics_in(term: &Term, out: &mut BTreeSet<String>) {
    if let Term::Node("intrinsic", parts) = term {
        out.insert(parts[0].text().to_string());
    }
    term.parts().iter().for_each(|part| intrinsics_in(part, out));
}

pub fn intrinsics_of_lines(lines: &[Line], out: &mut BTreeSet<String>) {
    for line in lines {
        intrinsics_in(&line.step, out);
        intrinsics_of_lines(&line.body, out);
    }
}

fn utf16(text: &str) -> Code {
    atom(format!("u%{}", quoted(text)))
}

/// The value of a property: an intrinsic object.
fn intrinsic(id: &str) -> Code {
    apply(".lit", vec![apply(".intrinsic", vec![name(id)])])
}

/// A built-in function object: its algorithm, the values of its *"length"* and *"name"*.
fn function(header: &Header, facts: &[&Term], key: Option<&Key>, constructor: bool) -> Result<Code> {
    let of = || format!("the function {}", header.name);
    let length =
        match fact(facts, "length").map(|args| &args[0]).or_else(|| about(facts, "property", "length")) {
            Some(Term::Node("number", parts)) => parts[0].text().trim_start_matches('+').to_string(),
            Some(other) => bail!("the length of {} is {other:?}", of()),
            // “the number of required parameters shown in the subclause heading” (§18)
            None => header.params.iter().filter(|p| p.parts()[0].text() == "required").count().to_string(),
        };
    let given = fact(facts, "name").map(|args| &args[0]).or_else(|| about(facts, "property", "name"));
    let title = match (given, key) {
        (Some(Term::Node("string", parts)), _) => parts[0].text().to_string(),
        (Some(other), _) => bail!("the name of {} is {other:?}", of()),
        (None, Some(Key::Text(key))) => match header.name.split_once(' ') {
            // “Functions that are specified as get or set accessor functions of built-in properties
            // have *"get"* or *"set"* … passed to the _prefix_ parameter” (§18)
            Some((prefix @ ("get" | "set"), _)) => format!("{prefix} {key}"),
            _ => key.clone(),
        },
        // §18 says that the text always gives the name of a function whose key is a Symbol. It does
        // not for the accessors of `Iterator.prototype [ %Symbol.toStringTag% ]` (§27.1.3.3.14): they
        // get the name that SetFunctionName makes of such a key (§10.2.9), like all the others.
        (None, Some(Key::Symbol(symbol))) => match header.name.split_once(' ') {
            Some((prefix @ ("get" | "set"), _)) => format!("{prefix} [{symbol}]"),
            _ => bail!("no name for {}", of()),
        },
        // “Functions that are identified as anonymous functions use the empty String” (§18)
        (None, None) if fact(facts, "anonymous").is_some() => String::new(),
        (None, None) => header.name.clone(),
    };
    let mut fields = vec![("alg", name(&alg_id(header)?)), ("length", atom(length)), ("name", utf16(&title))];
    if constructor {
        fields.push(("constructor", boolean(true)));
    }
    if fact(facts, "async").is_some() {
        fields.push(("async", boolean(true)));
    }
    Ok(Code::Fields(fields))
}

/// A number written with powers, as the Lean terms of its numerator and its denominator: `2 ^ -52` is
/// `(1, 2 ^ 52)`.
fn fraction(term: &Term) -> Result<(String, String)> {
    let whole = |term: &Term| match fraction(term)? {
        (numerator, one) if one == "1" => Ok(numerator),
        _ => bail!("not an integer: {term:?}"),
    };
    let Term::Node(head, parts) = term else { bail!("not a number: {term:?}") };
    match (*head, parts.as_slice()) {
        ("math", [text]) if text.text().chars().all(|c| c.is_ascii_digit()) => {
            Ok((text.text().to_string(), "1".to_string()))
        }
        ("prim", [operation, args]) => {
            let [a, b] = args.parts() else { bail!("not a number: {term:?}") };
            let sign = match (operation.text(), b) {
                ("pow", Term::Node("math", exponent)) => {
                    let (a, exponent) = (whole(a)?, exponent[0].text());
                    return Ok(match exponent.strip_prefix('-') {
                        Some(exponent) => ("1".to_string(), format!("({a} ^ {exponent})")),
                        None => (format!("({a} ^ {exponent})"), "1".to_string()),
                    });
                }
                ("add", _) => '+',
                ("sub", _) => '-',
                ("mul", _) => '*',
                (other, _) => bail!("no constant `{other}`"),
            };
            Ok((format!("({} {sign} {})", whole(a)?, whole(b)?), "1".to_string()))
        }
        _ => bail!("not a number: {term:?}"),
    }
}

/// The value of a property.
fn value(term: &Term) -> Result<Code> {
    if let Some(literal) = literal(term)? {
        return Ok(apply(".lit", vec![literal]));
    }
    match term {
        Term::Node("prim", parts) if parts[0].text() == "toNumber" => {
            let (numerator, denominator) = fraction(&parts[1].parts()[0])?;
            let number = apply(".rational", vec![atom(numerator), atom(denominator)]);
            Ok(apply(".lit", vec![apply(".number", vec![number])]))
        }
        // `_realm_.[[GlobalEnv]].[[GlobalThisValue]]` (§19.1.1)
        Term::Node("field", parts) if parts[1].text() == "GlobalThisValue" => Ok(atom(".globalThis")),
        _ => bail!("not the value of a property: {term:?}"),
    }
}

/// The properties of “an object created by the following steps”: a new object without a prototype,
/// to which data properties are added one after the other (§23.1.3.41).
fn made_by(steps: &[Line]) -> Result<Vec<Property>> {
    let [first, middle @ .., last] = steps else { bail!("no steps") };
    let null = Term::List(vec![Term::node("null", vec![])]);
    let bare = Term::node("call", vec![Term::word("OrdinaryObjectCreate"), null]);
    let object = match &first.step {
        Term::Node("let", parts) if parts[1] == bare => Term::node("var", vec![parts[0].clone()]),
        _ => bail!("the first step does not make an object"),
    };
    ensure!(last.step == Term::node("return", vec![object.clone()]), "the last step returns something else");
    let property = |line: &Line| {
        // `perform ! CreateDataPropertyOrThrow(object, "key", value)`
        if let Term::Node("perform", step) = &line.step
            && let Term::Node("bang", step) = &step[0]
            && let Term::Node("call", call) = &step[0]
            && call[0].text() == "CreateDataPropertyOrThrow"
            && let [of, Term::Node("string", key), of_value] = call[1].parts()
            && *of == object
        {
            // CreateDataProperty (§7.3.5) gives “the same attributes … used for properties created by
            // the ECMAScript language assignment operator”.
            let definition = Definition::Data { value: value(of_value)?, attributes: [true; 3] };
            return Ok(Property {
                key: Key::Text(key[0].text().to_string()),
                definition,
                only: None,
                setter: None,
            });
        }
        bail!("a step that adds no property: {:?}", line.step)
    };
    middle.iter().map(property).collect()
}

/// Fail unless the sentence about a property names the property of the heading: by its path,
/// `Promise.prototype`, or by its key, *"constructor"*, %Symbol.iterator% or, as the draft writes it, `` `%Symbol.iterator%` ``.
fn names_it(named: &Term, path: &str, key: &Key) -> Result<()> {
    let same = match (named, key) {
        (Term::Node("text", parts), Key::Symbol(key)) if parts[0].text() == format!("%{key}%") => true,
        // `Iterator.prototype[%Symbol.toStringTag%]` has spaces in a heading.
        (Term::Node("text", parts), _) => parts[0].text() == path.replace(' ', ""),
        (Term::Node("string", parts), Key::Text(key)) => parts[0].text() == key,
        (Term::Node("intrinsic", parts), Key::Symbol(key)) => parts[0].text() == key,
        _ => false,
    };
    ensure!(same, "the sentence is about another property: {named:?}");
    Ok(())
}

/// Reads the objects of a realm.
struct Reader<'a> {
    defaults: Defaults,
    objects: BTreeMap<String, Object<'a>>,
    /// The objects in the order of the standard.
    order: Vec<String>,
    /// The object that a clause describes, by the clause's id.
    by_clause: BTreeMap<&'a str, String>,
    /// Every intrinsic that an algorithm or a property names.
    named: BTreeSet<String>,
    globals: Vec<Property>,
    /// What is not in the tables although something names it.
    missing: Vec<String>,
}

/// Read the realm from the transcription, whose parts are in the order of the standard.
/// `named` are intrinsic objects that other standards name.
pub fn realm<'a>(parts: &[&'a Transcribed], named: &BTreeSet<String>) -> Result<Option<Realm>> {
    let items = || {
        let clauses = parts.iter().flat_map(|p| &p.clauses);
        clauses.flat_map(|c| c.items.iter().map(|item| (c.id.as_str(), item)))
    };
    // “See §24.4”: the constructor of the part is what that clause describes first.
    let first = |part: &'a Transcribed| {
        let mut items = part.clauses.iter().flat_map(|c| &c.items);
        items.find_map(|item| {
            if let Item::Object(id, _) = item { Some((part.id.as_str(), id.clone())) } else { None }
        })
    };
    let defaults = items().find_map(|(_, item)| match item {
        Item::Defaults(facts) => Some(facts.iter().collect::<Vec<_>>()),
        _ => None,
    });
    // Another standard than ECMA-262, or one whose §18 is not transcribed yet.
    let Some(defaults) = defaults else { return Ok(None) };
    let mut by_clause: BTreeMap<&str, String> = parts.iter().filter_map(|part| first(part)).collect();
    // The same for a clause of the first level: `Temporal.PlainDate` has one.
    for part in parts {
        if let Some((_, id)) = first(part) {
            by_clause.entry(&part.top).or_insert(id);
        }
    }
    let mut reader = Reader {
        defaults: Defaults::read(&defaults)?,
        objects: BTreeMap::new(),
        order: vec![],
        by_clause,
        named: named.clone(),
        globals: vec![],
        missing: vec![],
    };
    // What the objects are, before their properties: a clause can come before the one it needs.
    for (clause, item) in items() {
        match item {
            Item::Object(id, facts) => {
                reader.by_clause.entry(clause).or_insert_with(|| id.clone());
                reader.object(id, clause).facts.extend(facts);
                // “is %GeneratorFunction.prototype.prototype%” gives the object one more name.
                let others = facts.iter().filter(|fact| fact.parts()[0].text() != "is");
                others.for_each(|fact| intrinsics_in(fact, &mut reader.named));
            }
            Item::Property(_, facts, _) => {
                facts.iter().for_each(|fact| intrinsics_in(fact, &mut reader.named));
            }
            Item::Algorithm(_, lines) | Item::Rule(_, lines) => intrinsics_of_lines(lines, &mut reader.named),
            _ => {}
        }
    }
    for (clause, item) in items() {
        match item {
            Item::Algorithm(header, _) if header.kind == Kind::Function => reader
                .function(clause, header)
                .with_context(|| format!("in clause {clause}, the function {}", header.name))?,
            Item::Property(path, facts, steps) => reader
                .property(clause, path, &facts.iter().collect::<Vec<_>>(), steps)
                .with_context(|| format!("in clause {clause}, the property {path}"))?,
            _ => {}
        }
    }
    reader.finish(&members::intrinsics(parts)?).map(Some)
}

impl<'a> Reader<'a> {
    /// The object with an id, a new one the first time.
    fn object(&mut self, id: &str, clause: &str) -> &mut Object<'a> {
        if !self.objects.contains_key(id) {
            self.order.push(id.to_string());
        }
        let new = || Object { clause: clause.to_string(), ..Object::default() };
        self.objects.entry(id.to_string()).or_insert_with(new)
    }

    /// Add a property to its object, or to the global object.
    fn add(&mut self, owner: Option<String>, property: Property) -> Result<()> {
        let properties = match owner {
            None => &mut self.globals,
            Some(owner) => match self.objects.get_mut(&owner) {
                Some(object) => &mut object.properties,
                None => {
                    self.missing.push(format!("%{owner}%, for its property {:?}", property.key));
                    return Ok(());
                }
            },
        };
        // No profile has both when one is for those with a correction and the other for those without it.
        let both = |a: &Only, b: &Only| match (a, b) {
            (Some((a, with)), Some((b, without))) => a != b || with == without,
            _ => true,
        };
        let is_twice = properties.iter().any(|p| p.key == property.key && both(&p.only, &property.only));
        ensure!(!is_twice, "{:?} is defined twice", property.key);
        properties.push(property);
        Ok(())
    }

    /// A built-in function: a getter or a setter, an intrinsic of its own, or the value of a property.
    fn function(&mut self, clause: &str, header: &'a Header) -> Result<()> {
        // Steps create a function of this kind each time that they ask for one.
        if header.is_in_sentences() {
            return Ok(());
        }
        let facts: Vec<&Term> = header.facts.iter().collect();
        if let Some((accessor @ ("get" | "set"), path)) = header.name.split_once(' ') {
            let (owner, key) = place(path);
            let id = plain(&header.name);
            let code = if self.named.contains(&id) {
                // `%get RegExp.prototype.flags%`: a step asks whether it is still this function.
                let object = self.object(&id, clause);
                object.function = Some(header);
                object.facts.extend(facts.iter().copied());
                intrinsic(&id)
            } else {
                apply(".function", vec![function(header, &facts, Some(&key), false)?])
            };
            let owner = owner.context("an accessor property of the global object")?;
            let Some(object) = self.objects.get_mut(&owner) else {
                self.missing.push(format!("%{owner}%, for the function {}", header.name));
                return Ok(());
            };
            if !object.properties.iter().any(|p| p.key == key) {
                let attributes = self.defaults.accessor;
                let definition = Definition::Accessor { get: None, set: None, attributes };
                let only = only(&facts)?;
                object.properties.push(Property { key: key.clone(), definition, only, setter: None });
            }
            let property = object.properties.iter_mut().find(|p| p.key == key).expect("it was just added");
            let own = only(&facts)?;
            if own != property.only {
                let of_a_setter = own.filter(|(_, has)| accessor == "set" && *has);
                let (correction, _) =
                    of_a_setter.context("the getter is for other profiles than the setter")?;
                property.setter = Some(correction);
            }
            let Definition::Accessor { get, set, .. } = &mut property.definition else {
                bail!("it is a data property")
            };
            let slot = if accessor == "get" { get } else { set };
            ensure!(slot.is_none(), "it has two such functions");
            *slot = Some(code);
            return Ok(());
        }
        let id = plain(&header.name);
        let own = header.name == format!("%{id}%");
        // `Temporal.PlainDate`: a constructor that is a property of another object than the global one, which a clause of its own says.
        let is_constructor = self.objects.get(&id).is_some_and(|it| fact(&it.facts, "constructor").is_some());
        if own || is_constructor || !header.name.contains(['.', ' ']) {
            // `%ThrowTypeError%`, a constructor, `eval`.
            if let Some(args) = fact(&facts, "intrinsic") {
                ensure!(args[0].parts()[0].text() == id, "it is said to be {:?}", args[0]);
            }
            let global = !own && !self.objects.contains_key(&id);
            let object = self.object(&id, clause);
            ensure!(object.function.is_none(), "there are two such functions");
            object.function = Some(header);
            let object_facts = facts.clone();
            object.facts.extend(facts);
            if global {
                let attributes = self.defaults.data;
                let definition = Definition::Data { value: intrinsic(&id), attributes };
                let only = only(&object_facts)?;
                self.add(None, Property { key: Key::Text(id), definition, only, setter: None })?;
            }
            return Ok(());
        }
        let (owner, key) = place(&header.name);
        let given = fact(&facts, "attributes").map(|args| attributes(&args[0])).transpose()?;
        let value = if self.named.contains(&id) {
            // `%Array.prototype.values%`: something refers to it by name.
            let object = self.object(&id, clause);
            object.function = Some(header);
            object.facts.extend(facts);
            intrinsic(&id)
        } else {
            apply(".function", vec![function(header, &facts, Some(&key), false)?])
        };
        let definition = Definition::Data { value, attributes: given.unwrap_or(self.defaults.data) };
        ensure!(owner.is_some(), "a function of the global object with a path");
        let only = only(&header.facts.iter().collect::<Vec<_>>())?;
        self.add(owner, Property { key, definition, only, setter: None })
    }

    /// A property that has a clause and is not a function defined there.
    fn property(&mut self, clause: &str, path: &str, facts: &[&Term], steps: &[Line]) -> Result<()> {
        let (owner, key) = place(path);
        let given = fact(facts, "attributes").map(|args| attributes(&args[0])).transpose()?;
        let data = given.unwrap_or(self.defaults.data);
        let definition = if let Some(args) = fact(facts, "steps") {
            names_it(&args[0], path, &key)?;
            let properties = made_by(steps)?;
            let id = plain(path);
            let object = self.object(&id, clause);
            object.properties = properties;
            object.bare = true;
            Definition::Data { value: intrinsic(&id), attributes: data }
        } else if let Some(args) = fact(facts, "value") {
            names_it(&args[0], path, &key)?;
            let attributes = args.get(2).map(attributes).transpose()?.unwrap_or(data);
            Definition::Data { value: value(&args[1])?, attributes }
        } else if let Some(args) = fact(facts, "accessor") {
            names_it(&args[0], path, &key)?;
            let attributes = [flag(&args[1], "Enumerable")?, flag(&args[1], "Configurable")?];
            Definition::Accessor { get: None, set: None, attributes }
        } else if let Some(args) = fact(facts, "see") {
            // The clause of the TypedArrays is about all of them.
            let same = self.objects.get_key_value(path).map(|(id, _)| id);
            let Some(id) = same.or_else(|| self.by_clause.get(args[0].parts()[0].text())) else {
                self.missing.push(format!("the global property {path}"));
                return Ok(());
            };
            Definition::Data { value: intrinsic(id), attributes: data }
        } else {
            bail!("nothing says what its value is")
        };
        self.add(owner, Property { key, definition, only: only(facts)?, setter: None })
    }

    fn finish(mut self, listed: &[(String, Option<String>)]) -> Result<Realm> {
        // “is the initial value of the *"Object"* property of the global object.” (§20.1.1): ECMA-262 has a clause for each of these as
        // well (§19.3.23), but a text that comes later can say it here only.
        for (id, object) in &self.objects {
            for args in all(&object.facts, "global") {
                let key = Key::Text(args[0].parts()[0].text().to_string());
                if !self.globals.iter().any(|property| property.key == key) {
                    let attributes = self.defaults.data;
                    let definition = Definition::Data { value: intrinsic(id), attributes };
                    self.globals.push(Property { key, definition, only: only(&object.facts)?, setter: None });
                }
            }
        }
        // The clause of an object can say whose property has it first: another clause gives that one the property.
        for (id, object) in &self.objects {
            for args in all(&object.facts, "valueOf") {
                let (owner, key) = (args[0].parts()[0].text(), args[1].parts()[0].text());
                let property = self.objects.get(owner).into_iter().flat_map(|owner| &owner.properties);
                let mut property = property.filter(|property| property.key == Key::Text(key.to_string()));
                let is_it = property.next().is_some_and(
                    |property| matches!(&property.definition, Definition::Data { value, .. } if *value == intrinsic(id)),
                );
                ensure!(is_it, "the {key} of %{owner}% is not %{id}%, as its clause says");
            }
        }
        for id in &self.named {
            let symbol = id.starts_with("Symbol.") && id != "Symbol.prototype";
            if !symbol && !self.objects.contains_key(id) {
                self.missing.push(format!("%{id}%"));
            }
        }
        // To a program, an object that is not transcribed would look as if the standard had none.
        ensure!(self.missing.is_empty(), "the realm has no object for {}", self.missing.join(", "));
        let mut simple = Vec::new();
        let mut entries = Vec::new();
        for id in &self.order {
            let code = self.entry(id, &mut simple).with_context(|| format!("the object %{id}%"))?;
            entries.push((id.clone(), code));
        }

        for (id, global) in listed {
            ensure!(self.objects.contains_key(id), "the realm has no %{id}%, which a table lists");
            if let Some(global) = global {
                // `Intl.Collator`: a property of what the global object has.
                let (owner, key) = match global.rsplit_once('.') {
                    Some((owner, key)) => (self.objects.get(owner).map(|it| &it.properties), key),
                    None => (Some(&self.globals), global.as_str()),
                };
                let is_it = |property: &Property| {
                    property.key == Key::Text(key.to_string())
                        && matches!(&property.definition, Definition::Data { value, .. } if *value == intrinsic(id))
                };
                let is_there = owner.is_some_and(|properties| properties.iter().any(is_it));
                ensure!(is_there, "`{global}` is not %{id}%, as a table says");
            }
        }
        let globals = self.globals.iter().map(definitions).collect::<Result<Vec<_>>>()?.concat();
        Ok(Realm { intrinsics: table(entries), globals: Code::List(globals), simple })
    }

    /// The entry of an intrinsic object.
    fn entry(&self, id: &str, simple: &mut Vec<(String, String)>) -> Result<Code> {
        let object = &self.objects[id];
        let facts = &object.facts;
        let constructor = fact(facts, "constructor").is_some();
        let mut fields = vec![("id", name(id)), ("clause", name(&object.clause))];
        let mut properties: Vec<Code> = Vec::new();
        // A function of a property has the property's key as its name.
        let key = id.contains(['.', ' ']).then(|| place(id).1);
        let sentence = Header {
            kind: Kind::Function,
            name: id.to_string(),
            params: vec![],
            returns: None,
            receiver: None,
            skip_return_checks: false,
            facts: vec![],
        };
        let is_function = object.function.is_some() || fact(facts, "function").is_some();
        if is_function {
            let header = match object.function {
                Some(header) => header,
                None => {
                    // “accepts any arguments and returns *undefined* when invoked” (§20.2.3)
                    let returns = fact(facts, "returns").context("a function without steps")?;
                    ensure!(returns[0].is("undefined"), "it returns {:?}", returns[0]);
                    simple.push((alg_id(&sentence)?, object.clause.clone()));
                    &sentence
                }
            };
            let function = function(header, facts, key.as_ref(), constructor)?;
            fields.push(("kind", apply(".function", vec![function])));
            // Attributes that are not those of every function: the property is defined again.
            for args in all(facts, "attributesOf") {
                let key = args[0].parts()[0].text().to_string();
                ensure!(
                    fact(facts, "anonymous").is_some(),
                    "attributes for the {key} of a function with a name"
                );
                let value = match key.as_str() {
                    "length" => apply(".lit", vec![apply(".number", vec![atom("(.rational 0 1)")])]),
                    "name" => apply(".lit", vec![apply(".string", vec![utf16("")])]),
                    _ => bail!("the attributes of {key}"),
                };
                let definition = Definition::Data { value, attributes: attributes(&args[1])? };
                let property = Property { key: Key::Text(key), definition, only: None, setter: None };
                properties.extend(definitions(&property)?);
            }
        } else {
            ensure!(!constructor, "a constructor without steps");
            if let Some(args) = fact(facts, "exotic") {
                fields.push(("kind", apply(".exotic", vec![name(args[0].parts()[0].text())])));
            }
            for args in all(facts, "property") {
                let key = Key::Text(args[0].parts()[0].text().to_string());
                let attributes = args.get(2).map(attributes).transpose()?.unwrap_or(self.defaults.data);
                let definition = Definition::Data { value: value(&args[1])?, attributes };
                properties.extend(definitions(&Property { key, definition, only: None, setter: None })?);
            }
        }
        let prototype = match about(facts, "slot", "Prototype") {
            _ if object.bare => atom("none"),
            Some(Term::Node("intrinsic", parts)) => apply("some", vec![name(parts[0].text())]),
            Some(Term::Node("null", _)) => atom("none"),
            Some(other) => bail!("the prototype is {other:?}"),
            None => {
                let usual = if is_function { &self.defaults.function } else { &self.defaults.object };
                apply("some", vec![name(usual)])
            }
        };
        fields.push(("prototype", prototype));
        let mut slots = Vec::new();
        let several = all(facts, "slots").into_iter().flat_map(|args| args.chunks(2));
        for args in all(facts, "slot").into_iter().chain(several) {
            match (args[0].parts()[0].text(), &args[1]) {
                ("Prototype", _) | ("Extensible", Term::Node("true", _)) => {}
                ("Extensible", Term::Node("false", _)) => fields.push(("extensible", boolean(false))),
                // The machine asks the implementation for it, by a name that no other slot has.
                (slot, Term::Node("enum", given)) if given[0].text() == "implementation-defined" => {
                    let given = apply(".implementation", vec![name(&format!("%{id}%.[[{slot}]]"))]);
                    slots.push(pair(name(slot), given));
                }
                (slot, of) => {
                    slots.push(pair(
                        name(slot),
                        slot_value(of).with_context(|| format!("the value of [[{slot}]]"))?,
                    ));
                }
            }
        }
        if !slots.is_empty() {
            fields.push(("slots", Code::List(slots)));
        }
        properties.extend(object.properties.iter().map(definitions).collect::<Result<Vec<_>>>()?.concat());
        if !properties.is_empty() {
            fields.push(("properties", Code::List(properties)));
        }
        Ok(Code::Fields(fields))
    }
}

fn pair(a: Code, b: Code) -> Code {
    atom(format!("({}, {})", a.flat(false), b.flat(false)))
}

/// What an internal slot has when the realm is created, as a `SlotValue`.
fn slot_value(of: &Term) -> Result<Code> {
    let each = |all: &[Term]| all.iter().map(slot_value).collect::<Result<Vec<_>>>();
    match of {
        Term::Node("list", parts) => Ok(apply(".list", vec![Code::List(each(parts[0].parts())?)])),
        Term::Node("record", parts) => {
            let (names, values): (Vec<Code>, Vec<Term>) = parts[1]
                .parts()
                .iter()
                .map(|field| (name(field.parts()[0].text()), field.parts()[1].clone()))
                .unzip();
            Ok(apply(".record", vec![Code::List(names), Code::List(each(&values)?)]))
        }
        Term::Node("prim", parts) if parts[0].text() == "newSymbol" => match parts[1].parts() {
            [Term::Node("string", description)] => {
                Ok(apply(".newSymbol", vec![utf16(description[0].text())]))
            }
            _ => bail!("a new Symbol without a String that describes it"),
        },
        _ => Ok(apply(".lit", vec![literal(of)?.with_context(|| format!("no value: {of:?}"))?])),
    }
}

/// A property as a `PropertyDef`, or as two: one for the profiles that have its setter, and one for the others.
fn definitions(property: &Property) -> Result<Vec<Code>> {
    let key = match &property.key {
        Key::Text(text) => apply(".string", vec![utf16(text)]),
        Key::Symbol(symbol) => apply(".symbol", vec![name(symbol)]),
    };
    let defined = match &property.definition {
        Definition::Data { value, attributes } => {
            let mut args = vec![key, value.clone()];
            args.extend(attributes.map(boolean));
            apply(".data", args)
        }
        Definition::Accessor { get, set, attributes } => {
            ensure!(get.is_some() || set.is_some(), "{:?} has no getter and no setter", property.key);
            let one = |f: &Option<Code>| f.as_ref().map_or(atom("none"), |f| apply("some", vec![f.clone()]));
            let accessor = |set: &Option<Code>| {
                let mut args = vec![key.clone(), one(get), one(set)];
                args.extend(attributes.map(boolean));
                apply(".accessor", args)
            };
            if let Some(correction) = &property.setter {
                let of = |has: bool, set: &Option<Code>| {
                    apply(".only", vec![name(correction), boolean(has), accessor(set)])
                };
                return Ok(vec![
                    only_for(&property.only, of(true, set)),
                    only_for(&property.only, of(false, &None)),
                ]);
            }
            accessor(set)
        }
    };
    Ok(vec![only_for(&property.only, defined)])
}

/// A property that only some profiles have.
fn only_for(only: &Only, defined: Code) -> Code {
    match only {
        Some((correction, has)) => apply(".only", vec![name(correction), boolean(*has), defined]),
        None => defined,
    }
}
