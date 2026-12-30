//! What the steps of the web's texts call, and what defines it (spec 004 FR25).
//!
//! A call counts when it leads to something that somebody has to read: a unit of a text, or a helper of ours, which has a second reader too.
//! An operation that the host has is what a text says of it: its phrasebook declares it under `[host]` with the definition that asks for it, and
//! `lean/Web/Ops.lean` has it. What is called and defined nowhere is `operations:<name>` in the uses of a unit, so that nothing that calls it is
//! closed, and is listed in `missing.txt`.

use super::*;
use crate::calls::{self, Defined, Name, Sort};
use crate::clauses::names_in;
use crate::layout::all_steps;
use units::marks::{self, Readings};

/// How the name of a step begins that is left out, which a run stops at (`stop_where_left_out`).
pub const LEFT_OUT_AT: &str = "the steps of ";

/// An operation of ours, beside a definition or for a page. It is no unit, and a second agent reads it all the same: what calls it waits for that.
pub struct Helper {
    pub text: String,
    pub shown: String,
    called: BTreeSet<Name>,
    pub is_read: bool,
    /// Whether some of its steps are left out.
    pub leaves_out: bool,
}

impl Helper {
    /// What `readings.txt` calls it.
    pub fn line(name: &str) -> String {
        format!("helper:{name}")
    }

    pub fn number(&self) -> u64 {
        marks::number_of(&self.shown)
    }
}

/// What defines the names that steps call.
pub struct Names<'a> {
    /// What each algorithm calls, by its text and its name there.
    calls: BTreeMap<&'a str, BTreeMap<String, BTreeSet<Name>>>,
    pub helpers: BTreeMap<String, Helper>,
    /// The unit that defines each operation of the web's texts.
    defined: BTreeMap<String, String>,
    language: &'a Defined,
}

/// What some calls rest on.
#[derive(Default)]
pub struct Rests {
    pub uses: BTreeSet<String>,
    /// Whether a helper among them has no second reader yet, and whether one leaves steps out.
    pub is_unread: bool,
    pub leaves_out: bool,
}

/// An operation that no steps call.
pub struct Uncalled {
    pub name: String,
    /// The unit that defines it, or the helper that it is.
    pub unit: String,
    /// Whether somebody has to say who calls it. That goes for what stands under no name of its own, and for a definition that words link to and whose links
    /// are all in words that are written. A link in words that nobody has written yet becomes a call, and a definition without a link is there for others.
    pub is_loose: bool,
}

/// Whether only steps can call an algorithm. A program calls the members of an interface, whoever makes an object gives it its state (`initial X`), and
/// ECMA-262 calls what it leaves to a host.
fn is_for_steps(header: &Header) -> bool {
    header.kind == Kind::Operation && !header.name.contains(['.', ' '])
}

/// Whether some steps are left out.
pub fn leaves_out(lines: &[Line]) -> bool {
    lines.iter().any(|line| line.step.is(UNTRANSCRIBED) || leaves_out(&line.body))
}

/// The algorithm of an entry.
fn algorithm(entry: &Entry) -> Option<(&Header, &[Line])> {
    match entry.clause.items.as_slice() {
        [Item::Algorithm(header, lines)] => Some((header, lines)),
        _ => None,
    }
}

impl<'a> Names<'a> {
    pub fn of(library: &'a Library, root: &Path) -> Result<Names<'a>> {
        let calls = in_parallel(&library.webs, |web| web.calls().with_context(|| format!("in {}", web.name)));
        let calls = calls.into_iter().collect::<Result<Vec<_>>>()?;
        let calls: BTreeMap<_, _> = library.webs.iter().map(|web| web.name.as_str()).zip(calls).collect();
        let ops = root.join("lean/Web/Ops.lean");
        let ops = if ops.is_file() { edition::read(&ops)? } else { String::new() };
        let (mut helpers, mut defined) = (BTreeMap::new(), BTreeMap::new());
        // What stands as steps in a text comes before what a sentence of another one says.
        let mut by_steps: BTreeSet<String> = BTreeSet::new();
        for web in &library.webs {
            let readings = Readings::at(&web.data)?;
            for entry in web.sections()?.into_iter().flat_map(|section| section.entries) {
                let Some((header, lines)) = algorithm(&entry) else { continue };
                let name = header.name.clone();
                if let Source::Helper | Source::Own = entry.source {
                    let mut helper = Helper {
                        text: web.name.clone(),
                        shown: show(std::slice::from_ref(&entry)),
                        called: calls[web.name.as_str()].get(&name).cloned().unwrap_or_default(),
                        is_read: false,
                        leaves_out: leaves_out(lines),
                    };
                    helper.is_read = readings.has(&Helper::line(&name), helper.number());
                    helpers.insert(name, helper);
                    continue;
                }
                let is_by_steps = entry.source == Source::Clause;
                if !defined.contains_key(&name) || is_by_steps && !by_steps.contains(&name) {
                    let unit = match (is_by_steps, &web.standard) {
                        (false, Some(page)) => outside::unit_of(page, &entry),
                        // Whoever asks without the pages wants to know which names there are, and not where.
                        _ => entry.clause.id.split('#').next().unwrap_or(&entry.clause.id).to_string(),
                    };
                    defined.insert(name.clone(), format!("{}:{unit}", web.name));
                }
                if is_by_steps {
                    by_steps.insert(name);
                }
            }
            for (id, header) in &web.book.host {
                let name = file::header(header)?.name;
                if ops.contains(&format!("(n%\"{name}\", ")) {
                    defined.entry(name).or_insert_with(|| format!("{}:{id}", web.name));
                }
            }
        }
        Ok(Names { calls, helpers, defined, language: library.defined()? })
    }

    /// What an entry of a text calls.
    pub fn called_by(&self, text: &str, entry: &Entry) -> BTreeSet<Name> {
        let own = algorithm(entry).and_then(|(header, _)| self.calls.get(text)?.get(&header.name));
        own.cloned().unwrap_or_default()
    }

    /// The units that define a name. None when nothing does.
    fn units_of(&self, name: &Name) -> Option<Vec<String>> {
        if name.0 == Sort::Operation
            && let Some(unit) = self.defined.get(&name.1)
        {
            return Some(vec![unit.clone()]);
        }
        let (units, unknown) = calls::units_of(&[self.language], &BTreeSet::from([name.clone()]));
        unknown.is_empty().then(|| units.into_iter().collect())
    }

    fn helper(&self, name: &Name) -> Option<&Helper> {
        (name.0 == Sort::Operation).then(|| self.helpers.get(&name.1)).flatten()
    }

    /// What the links in some words of a text lead to: the operations and conditions of the web's texts, and the units of ECMA-262. An id that
    /// ECMA-262 does not have is no unit, and what links to it is not closed.
    pub fn linked(&self, words: &Vocabulary, standard: &str, texts: &[Text]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for target in texts.iter().flat_map(|text| vocabulary::targets(standard, text)) {
            if let Some(id) = target.strip_prefix("ecma262#") {
                match self.language.ids.get(id) {
                    Some(units) => out.extend(units.iter().map(|unit| format!("ecma262:{unit}"))),
                    None => drop(out.insert(format!("ecma262:{id}"))),
                }
            } else if let Some(Meaning::Operation(_) | Meaning::Condition(_) | Meaning::Kind(_)) =
                words.meaning(&target)
            {
                out.insert(target.replacen('#', ":", 1));
            }
        }
        out
    }

    /// What some calls rest on, whether the words link to it or not. What a helper calls, its callers call.
    pub fn under(&self, called: &BTreeSet<Name>) -> Rests {
        let mut out = Rests::default();
        let mut seen = BTreeSet::new();
        let mut open: Vec<&Name> = called.iter().collect();
        while let Some(name) = open.pop() {
            if !seen.insert(name) || name.1.starts_with(LEFT_OUT_AT) {
                continue;
            }
            if let Some(helper) = self.helper(name) {
                open.extend(&helper.called);
                out.is_unread |= !helper.is_read;
                out.leaves_out |= helper.leaves_out;
                continue;
            }
            match self.units_of(name) {
                Some(units) => out.uses.extend(units),
                None => drop(out.uses.insert(format!("{}{}", units::UNDEFINED, calls::show(name)))),
            }
        }
        out
    }

    /// What the algorithms of a text call and nothing defines, each with those that call it.
    pub fn missing(&self, text: &str) -> BTreeMap<String, BTreeSet<&str>> {
        let mut out: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
        for (algorithm, called) in self.calls.get(text).into_iter().flatten() {
            for name in called.iter().filter(|name| !self.is_defined(name)) {
                out.entry(calls::show(name)).or_default().insert(algorithm);
            }
        }
        out
    }

    fn is_defined(&self, name: &Name) -> bool {
        name.1.starts_with(LEFT_OUT_AT) || self.helper(name).is_some() || self.units_of(name).is_some()
    }

    /// The same for the count (spec 004 FR25): each stands once in all of the web's texts, in the first one whose algorithms call it. `texts` are all of them in the order
    /// of their names.
    pub fn missing_here(&self, text: &str) -> BTreeMap<String, BTreeSet<&str>> {
        let mut own = self.missing(text);
        for earlier in self.calls.keys().filter(|other| **other < text) {
            self.missing(earlier).keys().for_each(|name| drop(own.remove(name)));
        }
        own
    }

    /// The operations that no steps call, by their texts: neither before the corrections nor with them, in whatever text, but for those of the operation itself.
    pub fn uncalled<'l>(&self, library: &'l Library) -> Result<BTreeMap<&'l str, Vec<Uncalled>>> {
        let words = vocabulary(library)?;
        let of_each = in_parallel(&library.webs, |web| {
            let entries: Vec<Entry> =
                web.sections()?.into_iter().flat_map(|section| section.entries).collect();
            let mut called = BTreeSet::new();
            for (header, lines) in entries.iter().filter_map(algorithm) {
                let (mut terms, mut names) = (Vec::new(), BTreeSet::new());
                all_steps(lines, &mut terms);
                terms.iter().for_each(|term| names_in(term, &mut names));
                names.extend(self.calls[web.name.as_str()].get(&header.name).into_iter().flatten().cloned());
                let others = names.into_iter().filter(|(_, name)| *name != header.name);
                called.extend(others.filter(|(sort, _)| *sort == Sort::Operation).map(|(_, name)| name));
            }
            let links = Links::of(web, &entries).with_context(|| format!("in {}", web.name))?;
            anyhow::Ok((entries, called, links))
        });
        let of_each = of_each.into_iter().collect::<Result<Vec<_>>>()?;
        let is_called = |name: &str| of_each.iter().any(|(_, called, _)| called.contains(name));
        let mut out = BTreeMap::new();
        for (web, (entries, ..)) in library.webs.iter().zip(&of_each) {
            let mut uncalled = Vec::new();
            for entry in entries {
                let Some((Header { name, .. }, _)) =
                    algorithm(entry).filter(|(header, _)| is_for_steps(header) && !is_called(&header.name))
                else {
                    continue;
                };
                let own =
                    self.defined.get(name).and_then(|unit| unit.strip_prefix(&format!("{}:", web.name)));
                let unit = match entry.source {
                    Source::Helper | Source::Own => Helper::line(name),
                    _ => own.unwrap_or(&entry.clause.id).to_string(),
                };
                let target = format!("{}#{unit}", web.name);
                // Whoever links to it means it. Nobody can link to a list or a paragraph without an id.
                let is_meant = web.standard.as_ref().is_some_and(|page| page.has(&unit))
                    && matches!(
                        words.meaning(&target),
                        Some(Meaning::Operation(op) | Meaning::Condition(op)) if op.name == *name
                    );
                let is_linked = |written: bool| of_each.iter().any(|(.., links)| links.has(&target, written));
                let is_loose = !is_meant || is_linked(true) && !is_linked(false);
                uncalled.push(Uncalled { name: name.clone(), unit, is_loose });
            }
            out.insert(web.name.as_str(), uncalled);
        }
        Ok(out)
    }
}

/// The definitions that the words of a text link to, but for the words of the definition itself.
#[derive(Default)]
struct Links {
    /// In words that have an entry or a mark, and in the others.
    written: BTreeSet<String>,
    open: BTreeSet<String>,
}

impl Links {
    fn of(web: &Web, entries: &[Entry]) -> Result<Links> {
        let mut out = Links::default();
        let Some(page) = &web.standard else { return Ok(out) };
        let marks = outside::marks_of(web)?;
        let ids: BTreeSet<&str> = entries.iter().map(|entry| entry.clause.id.as_str()).collect();
        for listed in page.lists() {
            let mut texts = Vec::new();
            texts_of(&listed.algorithm.steps, &mut texts);
            let of_it = if ids.contains(listed.id.as_str()) { &mut out.written } else { &mut out.open };
            let targets = texts.iter().flat_map(|text| vocabulary::targets(&web.name, text));
            of_it.extend(targets.filter(|target| *target != format!("{}#{}", web.name, listed.id)));
        }
        let quoted: BTreeSet<usize> =
            entries.iter().flat_map(|entry| outside::quoted_by(page, entry)).collect();
        for (at, other) in page.said().iter().enumerate().filter(|(_, other)| other.aside.is_none()) {
            let mut targets = vocabulary::targets(&web.name, &other.text);
            targets.retain(|target| other.ids.iter().all(|id| *target != format!("{}#{id}", web.name)));
            if targets.is_empty() {
                continue;
            }
            let is_marked = other.name.as_ref().is_some_and(|name| marks.contains_key(name));
            let has_steps = other.ids.iter().any(|id| ids.contains(id.as_str()));
            let is_written = is_marked || has_steps || quoted.contains(&at);
            if is_written { &mut out.written } else { &mut out.open }.extend(targets);
        }
        Ok(out)
    }

    fn has(&self, target: &str, written: bool) -> bool {
        if written { &self.written } else { &self.open }.contains(target)
    }
}

/// What is wrong with who the phrasebook of a text says has to call its operations: a line goes when something calls the operation.
pub fn wrong_callers(library: &Library, web: &Web, uncalled: &[Uncalled]) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (name, by) in &web.book.callers {
        if !seen.insert(name) {
            out.push(format!("[callers] has {name} twice"));
        }
        if !uncalled.iter().any(|one| one.name == *name) {
            out.push(format!("[callers] has {name}, which something calls or no entry defines"));
        }
        let (text, id) = by.split_once('#').unwrap_or_default();
        let page = library.webs.iter().find(|web| web.name == text).and_then(|web| web.standard.as_ref());
        if !page.is_some_and(|page| page.has(id)) {
            out.push(format!("[callers] has {name} with {by}, which no text has"));
        }
    }
    out
}
