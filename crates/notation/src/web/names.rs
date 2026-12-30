//! What the steps of the web's texts call, and what defines it (spec 004 FR25).
//!
//! A call counts when it leads to something that somebody has to read: a unit of a text, or a helper of ours, which has a second reader too.
//! An operation that the host has is what a text says of it: its phrasebook declares it under `[host]` with the definition that asks for it, and
//! `lean/Web/Ops.lean` has it. What is called and defined nowhere is `operations:<name>` in the uses of a unit, so that nothing that calls it is
//! closed, and is listed in `missing.txt`.

use super::*;
use crate::calls::{self, Defined, Name, Sort};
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
                    let id = entry.clause.id.split('#').next().unwrap_or(&entry.clause.id);
                    defined.insert(name.clone(), format!("{}:{id}", web.name));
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
}
