//! The units of a page, and which of them the library has (spec 004 FR25): each table, each piece of code, and each paragraph. One is done
//! when all that it says is read here, or quoted by the library in its words (`rfc_text::reading`).

use std::collections::{BTreeMap, BTreeSet};

use rfc_text::reading::{Account, Reading};
use units::sentences::{Form, Passage};
use units::{Kind, Tree, Unit};

use crate::page::{Page, Place, Role};

/// What a paragraph waits for in which no word says that it asks for something.
const PROSE: &str = "somebody to look at it";

/// Why what an element calls a note, an example or informative asks for nothing.
fn asks_for_nothing(role: Role) -> Option<&'static str> {
    match role {
        Role::Note => Some("the text says that notes ask for nothing"),
        Role::Example => Some("the text says that examples ask for nothing"),
        Role::Informative => Some("the text says that its section is informative"),
        Role::Term | Role::Title => None,
    }
}

/// The units of a text, which comments cite by this name. Titles belong to what is below them, and terms to what defines them.
pub fn units(name: &str, page: &Page, reading: &Reading, tree: &Tree) -> Vec<Unit> {
    let accounts = reading.accounts(name, tree.quotations(name), |_| false);
    let sections: BTreeMap<&str, usize> =
        page.text.sections.iter().enumerate().map(|(i, section)| (section.name.as_str(), i)).collect();
    let mut counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let mut names: BTreeMap<Place, String> = BTreeMap::new();
    let mut found: Vec<(Place, Unit)> = Vec::new();
    for account in &accounts {
        let place = (sections[account.section.as_str()], Some(account.number - 1));
        let role = page.roles.get(&place).copied();
        if matches!(role, Some(Role::Term | Role::Title)) {
            continue;
        }
        let what = match account.form {
            Form::Notation => "table",
            Form::Code => "code",
            Form::Prose => "paragraph",
        };
        let count = counts.entry((&account.section, what)).or_default();
        *count += 1;
        let unit = format!("{}.{what}-{count}", account.section);
        names.insert(place, unit.clone());
        let (kind, waits) = kind(account);
        let is_open = !waits.is_empty();
        let left_out = account.left_out.clone();
        let excluded = left_out.or(role.and_then(asks_for_nothing).filter(|_| is_open).map(str::to_string));
        let waits = if excluded.is_some() { BTreeSet::new() } else { waits };
        found.push((
            place,
            Unit {
                text: name.to_string(),
                unit,
                kind,
                waits: waits.into_iter().map(str::to_string).collect(),
                uses: Vec::new(),
                excluded,
            },
        ));
    }
    // What a paragraph has links to: another one by its name, and a section by its number, which means all that is in it. What is left out
    // is nothing to wait for.
    let left_out: BTreeSet<String> =
        found.iter().filter(|(_, unit)| unit.excluded.is_some()).map(|(_, unit)| unit.unit.clone()).collect();
    let has_units: BTreeSet<&str> = counts.keys().map(|(section, _)| *section).collect();
    for (place, unit) in &mut found {
        let links = page.links.get(place).into_iter().flatten().filter_map(|id| page.ids.get(id));
        let uses = links.filter_map(|(section, paragraph)| {
            let next =
                |i: usize| names.range((*section, Some(i))..).next().filter(|((own, _), _)| own == section);
            match paragraph {
                // A term is defined by the next paragraph.
                Some(i) => next(*i).map(|(_, name)| name.clone()),
                None => Some(page.text.sections[*section].name.clone()),
            }
        });
        let is_there = |name: &String| {
            let is_section = sections.contains_key(name.as_str());
            !left_out.contains(name)
                && (!is_section || has_units.iter().any(|own| own.starts_with(name.as_str())))
        };
        let own = unit.unit.clone();
        let is_other = |name: &String| *name != own && !own.starts_with(&format!("{name}."));
        let uses: BTreeSet<String> = uses.filter(|name| is_there(name) && is_other(name)).collect();
        unit.uses = uses.into_iter().collect();
    }
    found.into_iter().map(|(_, unit)| unit).collect()
}

/// The kind of a paragraph, and what it waits for.
fn kind(account: &Account) -> (Kind, BTreeSet<&'static str>) {
    let is_open = !account.open.is_empty();
    match account.form {
        Form::Notation => (Kind::Table, is_open.then_some("a table").into_iter().collect()),
        Form::Code => (Kind::Algorithm, is_open.then_some("code or a formula").into_iter().collect()),
        Form::Prose => {
            let binding = |text: &str| -> BTreeSet<&'static str> {
                let mut passage = Passage::default();
                passage.push(text, Form::Prose);
                passage.sentences().into_iter().map(|(binding, _)| binding.waits()).collect()
            };
            let kind = if binding(&account.text).is_empty() { Kind::Prose } else { Kind::Requirement };
            let mut waits: BTreeSet<&str> =
                account.open.iter().flat_map(|sentence| binding(sentence)).collect();
            if is_open && kind == Kind::Requirement && waits.is_empty() {
                waits.insert("a definition in words");
            } else if is_open && kind == Kind::Prose {
                waits.insert(PROSE);
            }
            (kind, waits)
        }
    }
}
