//! The tables that say what Records, objects and interfaces have, against the steps and headers that use them (spec 010 FR1).
//!
//! A table that nothing reads could say anything. So the generator fails when a step makes a Record with a field that its schema does not have,
//! when a step uses a field or slot that nothing says something has, when an operation returns something else than its table says, when a method has other parameters than the abstract one, when the table of
//! intrinsics and the realm differ, or when a Proxy asks its handler for another method.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};

use crate::edition::Transcribed;
use crate::file::{Header, Item, Kind, Members, Table};
use crate::layout::without_mark;
use crate::print;
use crate::program::alg_id;
use crate::term::{Line, Term};

/// What the tables of a text say.
struct Known<'a> {
    parents: &'a [(String, String)],
    fields: BTreeMap<&'a str, Vec<&'a str>>,
    /// Every field, slot and internal method that a table, a list of slots, a Record or a sentence names.
    names: BTreeSet<&'a str>,
    /// The state components of execution contexts.
    components: Vec<&'a str>,
    abstracts: BTreeMap<&'a str, &'a [Header]>,
    wrong: Vec<String>,
}

/// Names by what has them, as the phrasebook gives them.
type Named = [(String, Vec<String>)];

/// Fail unless the steps and headers of the parts agree with what the tables say. `forms` are the fields that sentences give to Records, and
/// `slots` the internal slots that they give to objects.
pub fn check(
    parts: &[&Transcribed],
    parents: &[(String, String)],
    forms: &Named,
    slots: &Named,
) -> Result<()> {
    let items = || parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    let mut known = Known {
        parents,
        fields: BTreeMap::new(),
        names: BTreeSet::new(),
        components: vec![],
        abstracts: BTreeMap::new(),
        wrong: vec![],
    };
    for (of, names) in forms {
        known.fields.entry(of).or_default().extend(names.iter().map(String::as_str));
    }
    known.names.extend(forms.iter().chain(slots).flat_map(|(_, names)| names).map(String::as_str));
    for item in items() {
        name_all(item, &mut known.names);
        match item {
            Item::Members(members) if members.kind == "fields" => {
                let names = members.all.iter().map(|member| member.parts()[0].parts()[0].text());
                known.fields.entry(&members.of).or_default().extend(names);
            }
            // “each field's name is an attribute name” (§6.2.6)
            Item::Members(members) if members.kind == "attributes" => {
                let names = members.all.iter().map(|member| member.parts()[0].parts()[0].text());
                known.fields.entry("Property Descriptor").or_default().extend(names);
            }
            Item::Members(members) if members.kind == "components" => {
                known.components.extend(members.all.iter().map(|member| member.parts()[0].parts()[0].text()));
            }
            Item::Abstract(of, methods) => {
                known.abstracts.insert(of, methods);
            }
            _ => {}
        }
    }
    for item in items() {
        match item {
            Item::Algorithm(header, steps) => {
                known.header(header)?;
                known.lines(steps);
            }
            Item::Rule(_, steps) | Item::Property(_, _, steps) => known.lines(steps),
            Item::Members(members) if members.kind == "results" => {
                results(members, items(), &mut known.wrong)
            }
            Item::Table(table) if table.id == "table-proxy-handler-methods" => {
                traps(table, items(), &mut known.wrong);
            }
            _ => {}
        }
    }
    known.concrete(items(), &never_used(parts))?;
    known.wrong.extend(crate::closures::check(items()).0);
    ensure!(known.wrong.is_empty(), "against a table:\n  {}", known.wrong.join("\n  "));
    Ok(())
}

impl<'a> Known<'a> {
    /// A schema and those it is a subclass of, the closest first.
    fn above(&self, schema: &'a str) -> Vec<&'a str> {
        let mut out = vec![schema];
        while let Some((_, parent)) =
            self.parents.iter().find(|(child, _)| Some(&child.as_str()) == out.last())
        {
            out.push(parent);
        }
        out
    }

    fn lines(&mut self, lines: &'a [Line]) {
        for line in lines {
            self.term(&line.step);
            self.lines(&line.body);
        }
    }

    /// The fields of every Record that a step makes are among those of its schema, and whatever field or slot a step reads, asks for or sets is one
    /// that something has: the notation doesn't say what an alias holds, so whose it is can not be asked.
    fn term(&mut self, term: &'a Term) {
        if let Term::Node("record", parts) = term
            && parts[0].text() != "Record"
        {
            let schemas = self.above(parts[0].text());
            let fields: Vec<&str> =
                schemas.iter().filter_map(|schema| self.fields.get(schema)).flatten().copied().collect();
            for field in parts[1].parts() {
                let name = field.parts()[0].text();
                if fields.is_empty() {
                    self.wrong.push(format!("nothing says which fields a {} has", schemas[0]));
                    break;
                }
                if !fields.contains(&name) {
                    self.wrong.push(format!("no table gives a {} the field [[{name}]]", schemas[0]));
                }
            }
        }
        if let Term::Node("prim", parts) = term
            && parts[0].text() == "component"
            && let Some(Term::Node("enum", component)) = parts[1].parts().get(1)
            && !self.components.contains(&component[0].text())
        {
            let name = component[0].text();
            self.wrong
                .push(format!("a step uses the component {name}, which no table of execution contexts has"));
        }
        // `x.[[F]]`, `x has slot [[F]]`, `x.[[F]](…)`, and `[[F]]` alone as an argument.
        let used = match term {
            Term::Node("field" | "hasfield" | "hasslot" | "hasmethod" | "internal", parts) => {
                Some(parts[1].text())
            }
            Term::Node("fieldname", parts) => Some(parts[0].text()),
            _ => None,
        };
        if let Some(name) = used
            && !name.starts_with('%')
            && !self.names.contains(name)
        {
            self.wrong.push(format!("a step uses [[{name}]], which nothing else names"));
        }
        term.parts().iter().for_each(|part| self.term(part));
    }

    /// A method is one of the abstract ones of its schema, and an internal method one of the essential ones, with parameters like theirs
    /// and a result that is one of theirs.
    fn header(&mut self, header: &Header) -> Result<()> {
        let Some((of, _)) = &header.receiver else { return Ok(()) };
        let Term::Node("tname", parts) = of else { bail!("a method of {of:?}") };
        let (declared, of) = match header.kind {
            Kind::Internal => (vec!["object", "function object"], None),
            Kind::Method => {
                let owner =
                    self.parents.iter().map(|(child, _)| child).find(|child| *child == parts[0].text());
                let owner = owner.map(String::as_str).unwrap_or_default();
                // Only what stands above: methods of a schema that has no table are its own.
                (self.above(owner), Some(owner))
            }
            _ => return Ok(()),
        };
        let all = declared.iter().filter_map(|of| self.abstracts.get(of)).flat_map(|methods| methods.iter());
        let Some(method) = all.clone().find(|method| method.name == header.name) else {
            // A schema can have methods beside the abstract ones (§9.1.1.4, CanDeclareGlobalVar).
            if of.is_none() && all.count() > 0 {
                self.wrong.push(format!("{} is in no table of internal methods", alg_id(header)?));
            }
            return Ok(());
        };
        let agree = method.params.len() == header.params.len()
            && method.params.iter().zip(&header.params).all(|(wide, narrow)| {
                let (wide, narrow) = (wide.parts(), narrow.parts());
                wide[0] == narrow[0]
                    && (of.is_none() || wide[1] == narrow[1])
                    && (of.is_none() && wide[2].is("tany") || is_within(&narrow[2], &wide[2]))
            })
            && match (&method.returns, &header.returns) {
                (Some(wide), Some(narrow)) if of.is_none() => is_within(wrapped(narrow), wide),
                (Some(wide), Some(narrow)) => is_within(narrow, wide),
                _ => false,
            };
        if !agree {
            let shown = crate::file::show_header(method);
            self.wrong.push(format!("the table has `{shown}`, and the text defines {}", alg_id(header)?));
        }
        Ok(())
    }

    /// Every schema without subclasses has steps for the abstract methods of those above it, but for those that the text itself says are
    /// “never used within this specification” (§9.1.1.2.3).
    fn concrete(
        &mut self,
        items: impl Iterator<Item = &'a Item>,
        unused: &BTreeSet<(String, String)>,
    ) -> Result<()> {
        let mut defined: BTreeSet<(&str, &str)> = BTreeSet::new();
        for item in items {
            if let Item::Algorithm(header, _) = item
                && let (Kind::Method, Some((Term::Node("tname", parts), _))) = (header.kind, &header.receiver)
            {
                defined.insert((parts[0].text(), &header.name));
            }
        }
        for (leaf, _) in self.parents {
            if self.parents.iter().any(|(_, parent)| parent == leaf) {
                continue;
            }
            let above = self.above(leaf);
            for method in
                above.iter().filter_map(|of| self.abstracts.get(of)).flat_map(|methods| methods.iter())
            {
                let is_defined = |schema: &&str| defined.contains(&(*schema, method.name.as_str()));
                if !above.iter().any(is_defined) && !unused.contains(&(leaf.clone(), method.name.clone())) {
                    self.wrong.push(format!("no steps for {} of a {leaf}", method.name));
                }
            }
        }
        Ok(())
    }
}

/// The fields, slots and internal methods that an item names, other than by setting them.
fn name_all<'a>(item: &'a Item, out: &mut BTreeSet<&'a str>) {
    fn in_steps<'a>(lines: &'a [Line], out: &mut BTreeSet<&'a str>) {
        for line in lines {
            listed(&line.step, false, out);
            in_steps(&line.body, out);
        }
    }
    let of_facts = |facts: &'a [Term], out: &mut BTreeSet<&'a str>| {
        let args = facts.iter().flat_map(|fact| fact.parts().iter().skip(1)).flat_map(Term::parts);
        args.for_each(|arg| listed(arg, true, out));
    };
    match item {
        Item::Members(members) => members.all.iter().for_each(|member| listed(&member.parts()[0], true, out)),
        Item::Abstract(_, methods) => {
            out.extend(methods.iter().map(|method| method.name.trim_matches(['[', ']'])));
        }
        Item::Algorithm(header, steps) => {
            of_facts(&header.facts, out);
            in_steps(steps, out);
        }
        Item::Rule(_, steps) => in_steps(steps, out),
        Item::Property(_, facts, steps) => {
            of_facts(facts, out);
            in_steps(steps, out);
        }
        Item::Object(_, facts) => of_facts(facts, out),
        _ => {}
    }
}

/// The names of fields in a list of them, those that a step adds to such a list, and those of the Records that steps make. `is_listed` is
/// whether the term is an element of a list.
fn listed<'a>(term: &'a Term, is_listed: bool, out: &mut BTreeSet<&'a str>) {
    match term {
        Term::Node("fieldname", parts) if is_listed => {
            out.insert(parts[0].text());
        }
        Term::Node("record", parts) => {
            out.extend(parts[1].parts().iter().map(|field| field.parts()[0].text()))
        }
        _ => {}
    }
    let lists = match term {
        Term::Node("list", _) => true,
        Term::Node("act", parts) => parts[0].text() == "append",
        Term::List(_) => is_listed,
        _ => false,
    };
    term.parts().iter().for_each(|part| listed(part, lists, out));
}

/// The methods, with their schemas, of which a layout says: `The CreateImmutableBinding concrete method of an Object Environment Record is
/// never used within this specification.`
fn never_used(parts: &[&Transcribed]) -> BTreeSet<(String, String)> {
    let said = |line: &str| {
        let line = without_mark(line).0;
        let line = line
            .trim_start()
            .strip_prefix("<p>The ")?
            .strip_suffix(" is never used within this specification.</p>")?;
        let (method, of) = line.split_once(" concrete method of a")?;
        Some((of.trim_start_matches('n').trim_start().to_string(), method.to_string()))
    };
    parts.iter().flat_map(|part| part.layout.lines()).filter_map(said).collect()
}

/// The type of what a normal completion of this type has in it: “An internal method implicitly returns a Completion Record, either a
/// normal completion that wraps a value of the return type shown in its invocation pattern, or a throw completion” (§6.1.7.2).
fn wrapped(returns: &Term) -> &Term {
    let all = match returns {
        Term::Node("teither", parts) => parts[0].parts(),
        _ => std::slice::from_ref(returns),
    };
    let normal = |one: &&Term| matches!(one, Term::Node("tcompletion", parts) if parts[0].text() == "normal");
    all.iter().find(normal).map_or(returns, |one| &one.parts()[1])
}

/// Kinds of values that are among those of another kind.
const AMONG: &[(&str, &str)] = &[
    ("constructor", "Object"),
    ("function object", "Object"),
    ("integral Number", "Number"),
    ("Object", "language value"),
    ("Boolean", "language value"),
];

/// Whether every value of a type is one of another type, as far as the headers and the tables need to know.
fn is_within(narrow: &Term, wide: &Term) -> bool {
    fn all(kind: &Term) -> Vec<&Term> {
        match kind {
            Term::Node("teither", parts) => parts[0].parts().iter().flat_map(all).collect(),
            _ => vec![kind],
        }
    }
    fn name(kind: &Term) -> Option<&str> {
        if let Term::Node("tname", parts) = kind { Some(parts[0].text()) } else { None }
    }
    let one = |narrow: &Term, wide: &Term| match (narrow, wide) {
        _ if narrow == wide => true,
        // “any” in a signature: “the value may be any ECMAScript language type” (§6.1.7.2).
        (_, Term::Node("tany", _)) => name(narrow) == Some("language value"),
        (Term::Node("tvalue", value), _) => match value[0] {
            Term::Node("true" | "false", _) => name(wide) == Some("Boolean"),
            Term::Node("undefined", _) => name(wide) == Some("language value"),
            _ => false,
        },
        (Term::Node("tlist", a), Term::Node("tlist", b)) => is_within(&a[0], &b[0]),
        (Term::Node("tcompletion", a), Term::Node("tcompletion", b)) => {
            a[0] == b[0] && is_within(&a[1], &b[1])
        }
        _ => AMONG.iter().any(|(a, b)| (name(narrow), name(wide)) == (Some(a), Some(b))),
    };
    all(narrow).iter().all(|narrow| all(wide).iter().any(|wide| one(narrow, wide)))
}

/// The operations of the table return what it says (§6.1.6).
fn results<'a>(members: &Members, items: impl Iterator<Item = &'a Item> + Clone, wrong: &mut Vec<String>) {
    for member in &members.all {
        let (operation, of) = (member.parts()[0].parts()[0].text(), &member.parts()[1]);
        let returns = items.clone().find_map(|item| match item {
            Item::Algorithm(header, _) if header.name == operation => header.returns.as_ref(),
            _ => None,
        });
        if !returns.is_some_and(|returns| is_within(returns, of)) {
            wrong.push(format!(
                "{operation} returns {}, not {}",
                returns.map_or("nothing".into(), print::ty),
                print::ty(of)
            ));
        }
    }
}

/// Each internal method of a Proxy asks its handler for the method that the table has beside it (§10.5).
fn traps<'a>(table: &Table, items: impl Iterator<Item = &'a Item> + Clone, wrong: &mut Vec<String>) {
    for row in &table.rows {
        let [method, trap] = row.parts() else { continue };
        let name = format!("[[{}]]", method.parts()[0].text());
        let asks = format!("GetMethod(handler, \"{}\")", trap.parts()[0].text());
        let steps = items.clone().find_map(|item| match item {
            Item::Algorithm(
                Header { receiver: Some((Term::Node("tname", of), _)), name: called, .. },
                steps,
            ) if *called == name && of[0].text() == "Proxy exotic object" => Some(steps),
            _ => None,
        });
        if !steps.is_some_and(|steps| steps.iter().any(|line| print::step(&line.step).contains(&asks))) {
            wrong.push(format!("the {name} of a Proxy does not ask for {asks}"));
        }
    }
}

/// The well-known intrinsic objects of the tables, by name, with the names that the global object has for them (§6.1.7.4).
pub fn intrinsics(parts: &[&Transcribed]) -> Result<Vec<(String, Option<String>)>> {
    let mut out = Vec::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        let Item::Table(table) = item else { continue };
        if !table.id.ends_with("well-known-intrinsic-objects") {
            continue;
        }
        for row in &table.rows {
            let [Term::Node("intrinsic", name), global] = row.parts() else {
                bail!("not an intrinsic: {row:?}")
            };
            let global = match global {
                Term::Node("text", text) => Some(text[0].text().to_string()),
                Term::Node("enum", _) => None,
                _ => bail!("not the name of a global: {global:?}"),
            };
            out.push((name.first().context("an intrinsic has a name")?.text().to_string(), global));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file;

    const PARENTS: &[(&str, &str)] = &[("Small Thing Record", "Thing Record")];

    /// What `check` says about a transcription with this notation and this layout.
    fn said(notation: &str, layout: &str) -> String {
        let named = |of: &str, names: &str| (of.to_string(), names.split(' ').map(str::to_string).collect());
        let (forms, slots) = ([named("Told Record", "Here")], [named("told object", "Slotted")]);
        let clauses = file::parse(notation).expect("it is notation");
        let (id, top) = ("sec-a".to_string(), "sec-a".to_string());
        let part = Transcribed { id, top, clauses, layout: layout.to_string(), words: Default::default() };
        let parents: Vec<(String, String)> =
            PARENTS.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
        check(&[&part], &parents, &forms, &slots).err().map(|e| format!("{e:#}")).unwrap_or_default()
    }

    const TABLES: &str = "\
clause sec-a

  fields Thing Record
    [[Size]]: integer

  fields Small Thing Record
    [[Name]]: String

  abstract Thing Record
    Grow(by: integer): normal(Boolean) | throw

  abstract object
    [[Get]](propertyKey, Receiver): anything

  components execution context
    ~Function~

  results numeric type
    algorithm \"Number::add\": Number

  numeric operation Number::add(x: Number, y: Number): Number
    return x + y

  method Grow(by: integer): normal(true) | throw for Small Thing Record as T
    return true

  internal method [[Get]](P: property key, Receiver: language value): normal(language value) | throw for ordinary object as O
    return undefined

  operation Make(name: String): Small Thing Record
    return Small Thing Record { [[Size]]: 1, [[Name]]: name }
";

    /// spec 010 FR13: what the steps and headers say has to be what the tables say: the fields of a Record and of those above it, the
    /// parameters and results of methods and of numeric operations, and that every abstract method has steps.
    #[test]
    fn steps_against_a_table_are_refused() {
        assert_eq!(said(TABLES, ""), "");
        let changed = [
            (
                "[[Name]]: name }",
                "[[Nmae]]: name }",
                "no table gives a Small Thing Record the field [[Nmae]]",
            ),
            ("method Grow(by: integer): normal(true)", "method Grow(by: String): normal(true)", "Grow"),
            ("method Grow(by: integer): normal(true)", "method Grow(by: integer): normal(String)", "Grow"),
            (
                "method Grow(by: integer): normal(true) | throw for Small",
                "method Shrink(by: integer): normal(true) | throw for Small",
                "no steps for Grow of a Small Thing Record",
            ),
            (
                "[[Get]](P: property key, Receiver: language value): normal(language value)",
                "[[Get]](P: property key): normal(language value)",
                "[[Get]]",
            ),
            ("internal method [[Get]]", "internal method [[Got]]", "is in no table of internal methods"),
            (
                "Number::add(x: Number, y: Number): Number",
                "Number::add(x: Number, y: Number): String",
                "Number::add returns String, not Number",
            ),
        ];
        for (from, to, why) in changed {
            assert!(TABLES.contains(from), "{from}");
            let why_not = said(&TABLES.replace(from, to), "");
            assert!(why_not.contains(why), "{to}: {why_not}");
        }
        // The text can say itself that a method is not used (§9.1.1.2.3).
        let without = TABLES.replace("method Grow(by", "method Shrink(by");
        let unused = "<p>{{= reader}}The Grow concrete method of a Small Thing Record is never used within this specification.</p>\n";
        assert_eq!(said(&without, unused), "");
    }

    /// spec 010 FR13: a Record of a schema whose fields nothing says is refused, and so is a step that reads, asks for or sets what nothing
    /// says something has. A table, a list of slots, one that a step adds to such a list, a fact, a Record and a sentence of the phrasebook say so.
    #[test]
    fn what_a_step_uses_is_something_that_exists() {
        let steps = |lines: &str| {
            format!("{TABLES}\n  operation Set(x: Object): ~unused~\n    {}\n", lines.replace('|', "\n    "))
        };
        for lines in [
            "return Told Record { [[Here]]: 1 }",
            "return Synchronize { }",
            "return Record { [[Anything]]: 1 }",
            "set x.[[Size]] = 1|set x.[[Get]] = 1|set x.[[Here]] = 1|set x.[[Slotted]] = 1|return ~unused~",
            "let slots = « [[Inner]] »|#append([[Outer]], slots)|set x.[[Inner]] = 1|set x.[[Outer]] = 1|return ~unused~",
            "let r = Record { [[Low]]: 1 }|set r.[[Low]] = 2|return ~unused~",
        ] {
            assert_eq!(said(&steps(lines), ""), "", "{lines}");
        }
        let fact = "\n  object %A%\n    where slot([[Made]], 1𝔽)\n";
        assert_eq!(said(&format!("{}{fact}", steps("set x.[[Made]] = 1|return ~unused~")), ""), "");
        for (lines, why) in [
            ("return Untold Record { [[Here]]: 1 }", "nothing says which fields a Untold Record has"),
            ("return Told Record { [[There]]: 1 }", "no table gives a Told Record the field [[There]]"),
            ("set x.[[Szie]] = 1|return ~unused~", "a step uses [[Szie]], which nothing else names"),
            ("return x.[[Szie]]", "a step uses [[Szie]], which nothing else names"),
            (
                "if x has slot [[Szie]] then return 1|return 2",
                "a step uses [[Szie]], which nothing else names",
            ),
            (
                "if x has no field [[Szie]] then return 1|return 2",
                "a step uses [[Szie]], which nothing else names",
            ),
            (
                "if x has method [[Gte]] then return 1|return 2",
                "a step uses [[Gte]], which nothing else names",
            ),
            ("return ? x.[[Gte]](1)", "a step uses [[Gte]], which nothing else names"),
            // A step that asks for a slot does not say that there is one.
            ("perform ? RequireInternalSlot(x, [[Asked]])|set x.[[Asked]] = 1|return ~unused~", "[[Asked]]"),
        ] {
            let said = said(&steps(lines), "");
            assert!(said.contains(why), "{lines}: {said}");
        }
    }

    /// spec 010 FR13: the state components that a step reads, asks for or sets are those of the tables (§9.4).
    #[test]
    fn a_step_uses_components_of_the_tables() {
        let steps = |line: &str| {
            format!("{TABLES}\n  operation Set(x: Object): ~unused~\n    {line}\n    return ~unused~\n")
        };
        for use_of in [
            "set #component(x, ~C~) = 1",
            "let y = #component(x, ~C~)",
            "if #component(x, ~C~) is null then return ~unused~",
        ] {
            assert_eq!(said(&steps(&use_of.replace("~C~", "~Function~")), ""), "", "{use_of}");
            let why = said(&steps(&use_of.replace("~C~", "~Fucntion~")), "");
            assert!(why.contains("a step uses the component Fucntion, which no table"), "{use_of}: {why}");
        }
    }

    /// spec 010 FR13: each internal method of a Proxy asks its handler for the method beside it.
    #[test]
    fn a_proxy_asks_for_what_its_table_has() {
        let notation = "\
clause sec-a

  table table-proxy-handler-methods
    [[Delete]] => `deleteProperty`

  internal method [[Delete]](P: property key): normal(Boolean) | throw for Proxy exotic object as O
    let trap = ? GetMethod(handler, \"deleteProperty\")
    return true
";
        assert_eq!(said(notation, ""), "");
        let other =
            notation.replace("GetMethod(handler, \"deleteProperty\")", "GetMethod(handler, \"delete\")");
        assert!(said(&other, "").contains("does not ask for GetMethod(handler, \"deleteProperty\")"));
    }
}
