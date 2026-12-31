//! The transcription of a whole web standard at once (spec 020 FR1): an entry for every list of steps that nobody wrote one for.
//!
//! What an entry is called and what it takes comes from the standard: from the words that introduce the list, “To insert a _node_ into
//! a _parent_ before a _child_:”, and for the members of an interface from the IDL. Each step is read with the phrasebooks and the
//! meaning of its links (`vocabulary.rs`). One that is not read is `untranscribed`, so that a run which gets there stops and names it.

use std::collections::{BTreeMap, BTreeSet};

use notation::idl::{Argument, Idl, Member, MemberKind};
use notation::prose::{Kind, Mark, Text};
use notation::whatwg::Listed;

use crate::file::{self, Clause, Header, Item};
use crate::read::Own;
use crate::term::{Line, Term, UNTRANSCRIBED};
use crate::vocabulary::{self, Meaning, Vocabulary};

/// The members of the interfaces, and the definitions that they lead to.
pub struct Members<'a> {
    pub idl: &'a Idl,
    by_link: BTreeMap<&'a str, &'a Member>,
}

impl<'a> Members<'a> {
    pub fn new(idl: &'a Idl) -> Members<'a> {
        let mut by_link = BTreeMap::new();
        for member in idl.members().filter(|member| !member.link.is_empty()) {
            by_link.entry(member.link.as_str()).or_insert(member);
        }
        Members { idl, by_link }
    }
}

/// What a header says: the kind of algorithm, its name and its parameters.
#[derive(Clone)]
pub struct Heading {
    pub name: String,
    pub params: Vec<(String, bool)>,
    pub throws: bool,
    /// The values that the introduction gives to optional parameters.
    pub defaults: Vec<(String, String)>,
    /// The other interfaces and mixins that have the member with these steps.
    pub also: Vec<String>,
}

/// The fact in a header that names them: `where also("DOMPoint")`.
pub const ALSO: &str = "also";

impl Heading {
    /// Whose steps they are.
    /// What an introduction names first, when that is what the algorithm takes first: “it” in the only step after it.
    pub fn first_named(&self, introduced: &str) -> Option<String> {
        let (first, _) = self.params.first()?;
        match introduced.split('_').nth(1) {
            Some(alias) if alias != first => None,
            _ => Some(first.clone()),
        }
    }

    pub fn own(&self) -> Option<Own> {
        own(&self.name, self.params.iter().map(|(name, optional)| (name.as_str(), *optional)))
    }

    /// The interface of a member.
    fn of(&self) -> &str {
        let plain = self.name.rsplit_once(' ').map_or(self.name.as_str(), |(_, name)| name);
        plain.split('.').next().unwrap_or(plain)
    }

    fn text(&self) -> String {
        let one = |(alias, optional): &(String, bool)| match (
            optional,
            self.defaults.iter().find(|(name, _)| name == alias),
        ) {
            (_, Some((_, value))) => format!("optional {alias} = {value}"),
            (true, None) => format!("optional {alias}"),
            (false, None) => alias.clone(),
        };
        let params: Vec<String> = self.params.iter().map(one).collect();
        // The steps of a member have their type from what calls them.
        let returns = if self.throws && !is_member(&self.name) { ": normal(anything) | throw" } else { "" };
        format!("operation {}({}){returns}", self.name, params.join(", "))
    }
}

/// Whose steps an algorithm has, by its name: `CSSStyleSheet.insertRule`, `set Node.nodeValue`, `new Event`.
pub fn own<'p>(name: &str, params: impl Iterator<Item = (&'p str, bool)>) -> Option<Own> {
    let plain = ["set static ", "get static ", "static ", "set ", "get ", "new "]
        .iter()
        .find_map(|start| name.strip_prefix(start))
        .unwrap_or(name);
    if name.starts_with('%') {
        return None;
    }
    // The steps that several members share have arguments, and no interface: “If any of the arguments are infinite or NaN, then return.” (HTML
    // §4.12.5.1.6)
    let interface =
        if is_member(name) { plain.split('.').next().unwrap_or(plain).to_string() } else { String::new() };
    let params: Vec<(String, bool)> = params.map(|(name, optional)| (name.to_string(), optional)).collect();
    let has_this = params.first().is_some_and(|(name, _)| name == "thisObject");
    let arguments = params.into_iter().filter(|(name, _)| name != "thisObject").collect();
    Some(Own { interface, has_this, arguments, it: None })
}

fn is_member(name: &str) -> bool {
    name.contains('.') || name.starts_with("new ")
}

/// The names of the interfaces and mixins that a member with this name can be of, by the words of its sentence, of its section and of
/// its id: `dom-event-composedpath` is `composedPath` of `Event`.
fn owner(idl: &Idl, id: &str, of: &str, member: &str) -> Option<String> {
    let has = |name: &str| idl.members_of(name).any(|m| m.name() == member || member.is_empty());
    for name in of.split(',').map(str::trim).filter(|name| !name.is_empty()) {
        if has(name) {
            return Some(name.to_string());
        }
    }
    // `dom-nodeiterator-nextnode`: the longest name of an interface that the id goes on with and that has the member.
    let rest = id.strip_prefix("dom-")?;
    let mut found: Option<&str> = None;
    for name in idl.names() {
        let is_of = |lower: &String| {
            rest == *lower || rest.strip_prefix(lower.as_str()).is_some_and(|r| r.starts_with(['-', '/']))
        };
        let starts = names_in_ids(name).iter().any(is_of);
        if starts && has(name) && found.is_none_or(|known| known.len() < name.len()) {
            found = Some(name);
        }
    }
    found.map(str::to_string)
}

/// The member that an id is of: `dom-style-disabled` is `disabled` of `HTMLStyleElement`, `dom-htmloptionscollection-length` is `length`.
fn member_of_id(idl: &Idl, id: &str) -> Option<String> {
    let rest = id.strip_prefix("dom-")?;
    let mut found: Option<(usize, String)> = None;
    for name in idl.names() {
        for lower in names_in_ids(name) {
            let Some(member) = rest.strip_prefix(lower.as_str()).and_then(|r| r.strip_prefix('-')) else {
                continue;
            };
            let known = idl
                .members_of(name)
                .find(|m| m.name().to_ascii_lowercase() == member)
                .map(|m| m.name().to_string());
            if let Some(known) = known
                && found.as_ref().is_none_or(|(length, _)| *length < lower.len())
            {
                found = Some((lower.len(), known));
            }
        }
    }
    found.map(|(_, member)| member)
}

/// What an interface is called in the ids of its members: `HTMLStyleElement` is `htmlstyleelement` or `style`.
fn names_in_ids(name: &str) -> Vec<String> {
    let lower = name.to_ascii_lowercase();
    let short = lower
        .strip_prefix("html")
        .and_then(|rest| rest.strip_suffix("element"))
        .filter(|rest| !rest.is_empty())
        .map(str::to_string);
    std::iter::once(lower).chain(short).collect()
}

/// The header of an algorithm from the words that introduce it.
pub fn heading(
    members: &Members,
    words: &Vocabulary,
    standard: &str,
    listed: &Listed,
    definition: Option<&(String, String, bool)>,
) -> Heading {
    // What a phrasebook says under `[definitions]` about the list itself comes first: “When a shape or image is painted, user agents must
    // follow these steps” (HTML §4.12.5.1.22) names neither the shape nor the context that it is painted on.
    if words.has_entry(&format!("{standard}#{}", listed.id)) {
        return of_words(words, standard, listed);
    }
    of_member(members, standard, listed, definition).unwrap_or_else(|| of_words(words, standard, listed))
}

/// Whether the end of an id is only the place that something without an id has in its section: `section/3`, `section/prose-3`.
fn is_a_number(end: &str) -> bool {
    let n = ["prose-", "requirement-"].iter().find_map(|kind| end.strip_prefix(kind)).unwrap_or(end);
    !n.is_empty() && n.chars().all(|c| c.is_ascii_digit())
}

/// The header of the steps of an interface's member, when they are those of one.
fn of_member(
    members: &Members,
    standard: &str,
    listed: &Listed,
    definition: Option<&(String, String, bool)>,
) -> Option<Heading> {
    let intro = &listed.algorithm.intro;
    // `(kind, for, words)` of the definition with the id.
    let (of, own, is_code) =
        definition.map_or(("", "", false), |(of, own, code)| (of.as_str(), own.as_str(), *code));
    let id = listed.id.split('+').next().unwrap_or(&listed.id);
    // `the-style-element:dom-style-disabled-2` is the second link to `dom-style-disabled` in that section.
    let linked = id.split_once(':').map(|(_, id)| {
        id.rsplit_once('-').filter(|(_, n)| n.chars().all(|c| c.is_ascii_digit())).map_or(id, |(id, _)| id)
    });
    // “The ⟦`href`⟧ setter steps are:” has no id, and its link says which member it is about.
    let named_by = |id: &str| id.starts_with("dom-") && member_of_id(members.idl, id).is_some();
    let by_link = listed.id.rsplit_once('/').filter(|(_, n)| is_a_number(n)).and_then(|_| {
        let targets = vocabulary::targets(standard, intro);
        targets
            .iter()
            .filter_map(|target| target.strip_prefix(standard)?.strip_prefix('#'))
            .find(|id| named_by(id))
            .map(str::to_string)
    });
    let linked = by_link.as_deref().or(linked);
    let is_steps = [
        "getter steps",
        "setter steps",
        "method steps",
        "constructor steps",
        "On setting",
        "on setting",
        "On getting",
        "on getting",
    ]
    .iter()
    .any(|w| intro.contains(w));
    // `dom-context-2d-fillstyle` names no interface, and the IDL links its member to it.
    let by_idl = |id: &str| {
        members.by_link.get(format!("{standard}#{id}").as_str()).map(|member| member.name().to_string())
    };
    let of_linked = linked
        .filter(|id| id.starts_with("dom-") && is_steps)
        .and_then(|id| Some((id, member_of_id(members.idl, id).or_else(|| by_idl(id))?)));
    let (id, own) = match &of_linked {
        Some((id, member)) => (*id, member.as_str()),
        None => (id, own),
    };
    let second = listed.id.contains('+');
    let member = own.split('(').next().unwrap_or(own).trim();
    let says = |text: &str| intro.contains(text);
    let is_new = says("constructor") || member.starts_with("new ");
    let kind = if says("setter")
        || says("on setting")
        || says("On setting")
        || second && !says("etter") && !says("n getting")
    {
        "set"
    } else {
        "get"
    };
    // The IDL says which member it is, by the definition that the member's name leads to.
    if let Some(found) = members.by_link.get(format!("{standard}#{id}").as_str()) {
        return Some(steps_of(members.idl, found, kind));
    }
    if !is_code && !id.starts_with("dom-") {
        return None;
    }
    let member = member.strip_prefix("new ").unwrap_or(member);
    if is_new {
        let found =
            members.idl.members_of(member).find(|m| matches!(m.kind, MemberKind::Constructor { .. }))?;
        return Some(steps_of(members.idl, found, kind));
    }
    let interface = owner(members.idl, id, of, member)?;
    let found = members.idl.members_of(&interface).find(|m| m.name() == member)?;
    matches!(found.kind, MemberKind::Attribute { .. } | MemberKind::Operation { .. })
        .then(|| steps_of(members.idl, found, kind))
}

/// The header of the steps of a member: `new Event(thisObject, type, optional eventInitDict)`, `set Node.nodeValue(thisObject, givenValue)`. A setter is
/// only that of the members that can be set: `DOMPointReadOnly` has none.
fn steps_of(idl: &Idl, member: &Member, kind: &str) -> Heading {
    let mut all = vec![member.of.as_str()];
    all.extend(idl.also(member));
    let can_be_set = |of: &&str| {
        let own = idl.members_of(of).find(|other| other.link == member.link && other.name() == member.name());
        !matches!(own.map(|own| &own.kind), Some(MemberKind::Attribute { read_only: true, .. }))
    };
    if kind == "set" && all.iter().any(can_be_set) {
        all.retain(can_be_set);
    }
    let (of, name) = (all[0], member.name());
    let mut params = if member.is_static { vec![] } else { vec![("thisObject".to_string(), false)] };
    let is_static = if member.is_static { "static " } else { "" };
    let name = match &member.kind {
        MemberKind::Constructor { arguments } => {
            params.extend(given(arguments));
            format!("new {of}")
        }
        MemberKind::Operation { arguments, .. } => {
            params.extend(given(arguments));
            format!("{is_static}{of}.{name}")
        }
        _ => {
            if kind == "set" {
                params.push(("givenValue".to_string(), false));
            }
            format!("{kind} {of}.{name}")
        }
    };
    let also = all[1..].iter().map(|of| of.to_string()).collect();
    Heading { name, params, throws: false, defaults: vec![], also }
}

/// The interfaces that a header names beside its own.
pub fn also_of(header: &Header) -> impl Iterator<Item = &str> {
    let facts = header.facts.iter().filter(|fact| fact.parts()[0].text() == ALSO);
    facts.flat_map(|fact| fact.parts()[1].parts()).map(|name| name.parts()[0].text())
}

/// What is wrong with the interfaces that a header names beside its own, when the IDL says something else.
pub fn wrongly_also(idl: &Idl, header: &Header) -> Option<String> {
    let own = own(&header.name, std::iter::empty())?;
    let kind = header.name.split(' ').next().filter(|word| matches!(*word, "set")).unwrap_or("get");
    let called = header.name.rsplit_once('.').map(|(_, name)| name);
    let is_one = |member: &&Member| match called {
        Some(name) => member.name() == name && member.is_static == header.name.contains("static "),
        None => matches!(member.kind, MemberKind::Constructor { .. }),
    };
    let member = idl.members_of(&own.interface).find(is_one)?;
    let expected = steps_of(idl, member, kind);
    let expected: BTreeSet<&str> = expected.also.iter().map(String::as_str).chain([expected.of()]).collect();
    let found: BTreeSet<&str> = also_of(header).chain([own.interface.as_str()]).collect();
    (expected != found)
        .then(|| format!("its definition is that of {expected:?}, and its header names {found:?}"))
}

/// The header that the words of an algorithm give it.
fn of_words(words: &Vocabulary, standard: &str, listed: &Listed) -> Heading {
    let key = format!("{standard}#{}", listed.id);
    let intro = &listed.algorithm.intro;
    let id = listed.id.split('+').next().unwrap_or(&listed.id);
    match words.meaning(&key) {
        Some(Meaning::Operation(op) | Meaning::Condition(op)) => {
            let params = op.params.iter().map(|p| (p.alias.clone(), p.optional)).collect();
            Heading { name: op.name.clone(), params, throws: op.throws, defaults: vec![], also: vec![] }
        }
        // What has steps and is spoken of as a thing is computed by them.
        _ => {
            let tokens = intro.tokens();
            let (_, params) = vocabulary::parameters(&tokens);
            let has_own = !id.contains([':', '/', '#']) && listed.id != listed.heading;
            let name = match has_own {
                true => vocabulary::name_of(id),
                false => name_from(intro, &listed.title),
            };
            let mut params: Vec<(String, bool)> =
                params.iter().map(|p| (p.alias.clone(), p.optional)).collect();
            // “The following ⟦attribute change steps⟧ are used for …” (HTML §2.5.6) are given what the definition says.
            if let Some(passed) = intro
                .links()
                .iter()
                .find_map(|link| words.passed(&vocabulary::target(standard, &link.target)))
            {
                let more: Vec<_> = passed
                    .iter()
                    .filter(|alias| !params.iter().any(|(known, _)| known == *alias))
                    .cloned()
                    .collect();
                if params.is_empty() {
                    params.extend(more.into_iter().map(|alias| (alias, false)));
                }
            }
            Heading { name, params, throws: false, defaults: vec![], also: vec![] }
        }
    }
}

/// The name of a list that has no definition of its own, from the sentence in front of it: “The `source` HTML element insertion steps,
/// given _insertedNode_, are:” (HTML §4.8.2) is `SourceHTMLElementInsertionSteps`, and “When the `loading` attribute's state is changed to the Eager
/// state, the user agent must run these steps:” (HTML §4.8.3) is `WhenTheLoadingAttributesStateIsChangedToTheEagerState`.
fn name_from(intro: &Text, title: &str) -> String {
    let plain = intro.replace(['`', '*', '"'], "");
    // The last sentence introduces the list.
    let sentence = plain.trim_end_matches(':').rsplit(". ").next().unwrap_or_default().to_string();
    let ends = [
        ", given",
        " given ",
        " with the arguments",
        " (",
        ", the user agent",
        ", user agents",
        ", a user agent",
        ", run ",
        ", perform ",
        ", execute ",
        ", return ",
        " must run",
        " must be run",
        " must perform",
        " must act",
        " must follow",
        ", it must",
        " runs ",
        " are the return value",
        " are as follows",
        " is as follows",
        " are the following",
        " are:",
        " is:",
        " are used",
        " are these",
        " are defined",
        " is computed",
        " is the return value",
        " is to run",
        " are to run",
        " by running",
        " using the following",
        " with the following",
        " _",
    ];
    let end =
        ends.iter().filter_map(|end| sentence.find(end)).filter(|at| *at > 0).min().unwrap_or(sentence.len());
    // “The following attribute change steps, given …, are used for all `details` elements” are not those of another element.
    let used = sentence.split_once("are used ").map(|(_, what)| what.trim());
    let whole = format!("{} {}", sentence[..end].trim(), used.unwrap_or_default());
    let mut words = whole.trim().trim_end_matches(" are").trim_end_matches(" is").trim();
    for start in [
        "For element reflected targets only: the following ",
        "The following ",
        "These ",
        "Use these ",
        "The ",
        "To ",
        "Then ",
        "Their ",
        "This ",
    ] {
        words = words.strip_prefix(start).unwrap_or(words);
    }
    let short: Vec<&str> = words.split_whitespace().take(14).collect();
    let name = vocabulary::name_of(&short.join(" "));
    // “The getter steps are:” says nothing without its section.
    let is_general = sentence.starts_with("Their ")
        || matches!(
            words,
            "getter steps" | "setter steps" | "getter" | "setter" | "On setting" | "On getting"
        )
        || short.is_empty();
    match is_general {
        true => format!("{}{name}", vocabulary::name_of(title)),
        false => name,
    }
}

fn given(arguments: &[Argument]) -> impl Iterator<Item = (String, bool)> {
    // An argument with a default value is there, and one without is absent when it is not given.
    arguments.iter().map(|a| (alias(&a.name), a.optional && a.default.is_none() && !a.variadic))
}

/// The name of an argument as an alias of the notation.
pub fn alias(name: &str) -> String {
    match name {
        "is" | "this" | "not" | "if" | "new" | "null" | "true" | "false" | "undefined" => {
            format!("{name}Value")
        }
        name => name.trim_start_matches('_').to_string(),
    }
}

/// The aliases that steps use and nothing defines: a header that does not have them says less than the standard.
pub fn undefined(params: &[(String, bool)], lines: &[Line]) -> BTreeSet<String> {
    crate::aliases::undefined(&terms_of(params), &mut lines.to_vec())
}

/// The place of the first step that uses a name which a loop has written over.
pub fn written_over(params: &[(String, bool)], lines: &[Line]) -> Option<Vec<usize>> {
    crate::loops::written_over(&terms_of(params), lines).map(|found| found.place)
}

fn terms_of(params: &[(String, bool)]) -> Vec<Term> {
    params
        .iter()
        .map(|(alias, _)| {
            Term::node(
                "param",
                vec![Term::word("required"), Term::word(alias.clone()), Term::node("tany", vec![])],
            )
        })
        .collect()
}

/// The entry of a list of steps, from its header and its steps.
pub fn entry(listed: &Listed, heading: &Heading, lines: Vec<Line>) -> anyhow::Result<Clause> {
    let mut header = file::header(&heading.text())?;
    if !heading.also.is_empty() {
        let of =
            heading.also.iter().map(|name| Term::node("string", vec![Term::word(name.clone())])).collect();
        header.facts.push(Term::node("fact", vec![Term::word(ALSO), Term::List(of)]));
    }
    Ok(Clause { id: listed.id.clone(), items: vec![Item::Algorithm(header, lines)], of: None })
}

/// A step that is not read. What is under it is left out with it.
pub fn left_out() -> Line {
    Line { label: None, step: Term::node(UNTRANSCRIBED, vec![]), body: vec![] }
}

/// Leave out the steps that use one of these aliases, with those under them.
pub fn leave_out(lines: &mut [Line], aliases: &BTreeSet<String>, left: &mut usize) {
    fn uses(term: &Term, aliases: &BTreeSet<String>) -> bool {
        matches!(term, Term::Node("var", x) if aliases.contains(x[0].text()))
            || term.parts().iter().any(|t| uses(t, aliases))
    }
    let mut broken = false;
    for line in lines {
        let is_else =
            matches!(line.step, Term::Node("elseif" | "elseifthen" | "elseifgoeson" | "else" | "elsedo", _));
        let is_several =
            line.step.is(crate::term::SEVERAL) && line.body.iter().any(|l| uses(&l.step, aliases));
        if uses(&line.step, aliases) || is_several || is_else && broken {
            *left += size(line);
            *line = Line { label: line.label.take(), ..left_out() };
            broken = true;
            continue;
        }
        broken = false;
        leave_out(&mut line.body, aliases, left);
    }
}

/// Leave out the line at a place, with those under it and an “otherwise” after it.
pub fn leave_out_at(lines: &mut [Line], place: &[usize], left: &mut usize) {
    let (first, rest) = place.split_first().expect("a place");
    if !rest.is_empty() && !lines[first - 1].step.is(crate::term::SEVERAL) {
        return leave_out_at(&mut lines[first - 1].body, rest, left);
    }
    let is_else = |line: &Line| {
        matches!(line.step, Term::Node("elseif" | "elseifthen" | "elseifgoeson" | "else" | "elsedo", _))
    };
    for (i, line) in lines.iter_mut().enumerate().skip(first - 1) {
        if i > first - 1 && !is_else(line) {
            break;
        }
        *left += size(line);
        *line = Line { label: line.label.take(), ..left_out() };
    }
}

/// How many steps a line has.
fn size(line: &Line) -> usize {
    1 + line.body.iter().map(size).sum::<usize>()
}

/// What an algorithm can be about without giving it a name: “the element's node document”, “the event”. Such a thing is a parameter with this name,
/// behind those that the introduction names.
pub const IMPLIED: &[&str] =
    &["element", "node", "document", "event", "attribute", "response", "string", "keyword", "object"];

/// The aliases that a sentence names, for a header that does not say its parameters.
pub fn named(text: &Text) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for token in text.tokens() {
        if let Kind::Marked(Mark::Alias, alias) = token.kind
            && !out.contains(&alias)
        {
            out.push(alias);
        }
    }
    out
}
