//! The grammars of UTS #35 as Lean, for `Intl.Syntax.Grammar` (spec 017 FR3).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use unicode::read::{self, Range};

use crate::ebnf::{self, Expression, Item, Production, Set};
use crate::html::{self, What};

/// Where UTS #35 defines a syntax by productions: the page, the anchors that they stand under, and what the grammar is called in Lean, with what it is of.
/// A place of a page that has a production and isn't here is an error, so that no grammar of the text goes missing.
const PLACES: [(&str, &[&str], &str, &str); 3] = [
    (
        "spec.html",
        &["Unicode_language_identifier", "Unicode_locale_identifier"],
        "core",
        "identifiers of languages and locales",
    ),
    ("spec.html", &["UnicodeSet_syntax"], "sets", "sets of characters"),
    ("tr35-numbers.html", &["Plural_rules_syntax"], "numbers", "plural rules"),
];

/// The grammars that are not generated, each with why.
const NOT_TAKEN: [(&str, &str, &str); 4] = [
    ("spec.html", "CODEPOINTS", "they are values of the key `vt`, which no program reads"),
    ("spec.html", "Old_Locale_Extension_Syntax", "the keywords behind `@` are refused by every engine"),
    ("tr35-general.html", "Choice_Patterns", "the text has given them up, and CLDR has none"),
    (
        "tr35-general.html",
        "Unit_Syntax",
        "ECMA-402 has a list of units and an algorithm for quotients of two",
    ),
];

/// The pages that can have a grammar.
const PAGES: [&str; 6] = [
    "spec.html",
    "tr35-general.html",
    "tr35-numbers.html",
    "tr35-dates.html",
    "tr35-collation.html",
    "tr35-info.html",
];

/// A grammar of the text.
pub struct Part {
    page: &'static str,
    name: &'static str,
    what: &'static str,
    productions: Vec<Production>,
}

/// The grammars of a version, with the corrections of a file.
pub fn read(directory: &Path, corrections: &Path) -> Result<Vec<Part>> {
    let text =
        std::fs::read_to_string(corrections).with_context(|| format!("reading {}", corrections.display()))?;
    let mut corrected = corrected(&text).with_context(|| format!("{}", corrections.display()))?;
    let mut parts: Vec<Part> = PLACES
        .iter()
        .map(|&(page, _, name, what)| Part { page, name, what, productions: Vec::new() })
        .collect();
    for page in PAGES {
        let path = directory.join(page);
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        for piece in html::pieces(&text).with_context(|| page.to_string())? {
            if NOT_TAKEN.iter().any(|(own, under, _)| *own == page && *under == piece.under) {
                continue;
            }
            let written = ebnf::of_piece(&piece.what).with_context(|| format!("{page}#{}", piece.under))?;
            let place = PLACES
                .iter()
                .position(|(own, under, ..)| *own == page && under.contains(&piece.under.as_str()));
            for one in written {
                let own = corrected.remove(&(page.to_string(), one.name.clone()));
                let Some(place) = place else {
                    // A paragraph elsewhere that begins with a word on a line of its own is none.
                    if matches!(piece.what, What::Paragraph(_)) && one.right.is_err() {
                        continue;
                    }
                    bail!("{page}#{} has a production `{}`, and no grammar takes it", piece.under, one.name);
                };
                let right = match (own, one.right) {
                    (Some(changes), said) => {
                        let text = changes.iter().try_fold(one.text, |text, change| change.apply(&text));
                        let right = text.and_then(|text| ebnf::right_side(&text));
                        let right = right.with_context(|| format!("{page}: {}", one.name))?;
                        ensure!(
                            said != Ok(right.clone()),
                            "{page}: {} says what its correction says",
                            one.name
                        );
                        right
                    }
                    (None, Ok(said)) => said,
                    (None, Err(why)) => bail!("{page}#{}: {}: {why}", piece.under, one.name),
                };
                parts[place].productions.push(Production { name: one.name, also: one.also, right });
            }
        }
    }
    if let Some((page, name)) = corrected.keys().next() {
        bail!("{page} has no production `{name}` to correct");
    }
    for part in &parts {
        ensure!(!part.productions.is_empty(), "{} has no production of {}", part.page, part.what);
        let mut known = BTreeSet::new();
        for name in part.productions.iter().flat_map(|one| std::iter::once(&one.name).chain(&one.also)) {
            ensure!(known.insert(name), "{}: `{name}` has two productions", part.page);
        }
    }
    Ok(parts)
}

/// What a file of corrections has, by the page and the name: `correction <page of docs/spec-issues/> in <page>`, and then a line for each piece of a
/// production that is another one here.
type Corrections = BTreeMap<(String, String), Vec<Change>>;

/// A piece of a right side as the page has it, and what stands for it here. An empty one is the place in front of all.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Change {
    from: String,
    to: String,
}

impl Change {
    /// `«a» becomes «b»`
    fn read(text: &str) -> Result<Change> {
        let (from, to) = text.split_once(" becomes ").context("no `becomes`")?;
        let own = |text: &str| -> Result<String> {
            let own = text.trim().strip_prefix('«').and_then(|own| own.strip_suffix('»'));
            Ok(own.context("a piece stands in « and »")?.to_string())
        };
        Ok(Change { from: own(from)?, to: own(to)? })
    }

    /// The right side with this piece as it is here. It has to be there once: a page that has changed needs another correction, or none.
    fn apply(&self, right: &str) -> Result<String> {
        if self.from.is_empty() {
            return Ok(format!("{}{right}", self.to));
        }
        let count = right.matches(self.from.as_str()).count();
        ensure!(count == 1, "`{}` is there {count} times", self.from);
        Ok(right.replacen(self.from.as_str(), &self.to, 1))
    }
}

fn corrected(text: &str) -> Result<Corrections> {
    let mut found = Corrections::new();
    let mut page = None;
    for (i, line) in
        text.lines().enumerate().filter(|(_, line)| !line.trim().is_empty() && !line.starts_with('#'))
    {
        let mut read = || -> Result<()> {
            if let Some(correction) = line.strip_prefix("correction ") {
                page = Some(correction.split_once(" in ").context("a correction of no page")?.1.to_string());
                return Ok(());
            }
            let (name, change) = line.trim().split_once(": ").context("no production")?;
            let page = page.clone().context("a production of no correction")?;
            found.entry((page, name.to_string())).or_default().push(Change::read(change)?);
            Ok(())
        };
        read().with_context(|| format!("line {}", i + 1))?;
    }
    Ok(found)
}

/// The properties of characters that a grammar can name, by all their names.
pub struct Properties(BTreeMap<String, Vec<Range>>);

impl Properties {
    /// Those of a version of the Unicode Character Database.
    pub fn of(ucd: &Path, version: &str) -> Result<Properties> {
        let files = read::Files::new(ucd, version);
        let mut found = files.properties("PropList.txt")?;
        found.extend(files.properties("DerivedCoreProperties.txt")?);
        for line in files.text("PropertyAliases.txt")?.lines() {
            let fields: Vec<&str> = line.split('#').next().unwrap_or("").split(';').map(str::trim).collect();
            let [short, long, ..] = &fields[..] else { continue };
            if let Some(ranges) = found.get(*long).cloned() {
                found.insert(short.to_string(), ranges);
            }
        }
        Ok(Properties(found))
    }
}

/// The module of a version.
pub fn module(version: &str, parts: &[Part], properties: &Properties) -> Result<String> {
    let mut lean = format!(
        "import Intl.Syntax.Grammar\n\n/-! The grammars of UTS #35 for version {version}, as its pages have them. -/\n\n\
         namespace Intl.Data.Gen.Syntax.{0}\n\nopen Ecma (Name)\nopen Intl.Syntax\n",
        namespace(version)
    );
    for Part { page, name, what, productions } in parts {
        let known = Known { right: Known::names(productions), properties };
        let mut lines = Vec::new();
        for production in productions {
            let right = known.expression(&production.right).with_context(|| production.name.clone())?;
            lines.push(format!("(n%\"{}\", {right})", production.name));
            for other in &production.also {
                lines.push(format!("(n%\"{other}\", .name n%\"{}\")", production.name));
            }
        }
        let undefined: Vec<String> =
            known.undefined(productions).iter().map(|name| format!("n%\"{name}\"")).collect();
        // A set such as that of all letters has hundreds of ranges, and Lean reads a list item by item.
        let longest = lines.iter().map(|line| line.matches("), (").count()).max().unwrap_or(0);
        let deep = if longest > 200 {
            format!("set_option maxRecDepth {} in\n", 8 * longest)
        } else {
            String::new()
        };
        write!(
            lean,
            "\n{deep}/-- The productions of {what} (`{page}`). -/\ndef {name}Productions : Productions := [\n  {}]\n\n\
             /-- The names that these have in a production and that the text gives no meaning, so they match nothing. -/\n\
             def {name}Undefined : List Name := [{}]\n\n\
             {deep}/-- The grammar of {what}. -/\ndef {name} : Grammar := ⟨{name}Productions, by decide +kernel⟩\n",
            lines.join(",\n  "),
            undefined.join(", ")
        )?;
    }
    writeln!(lean, "\nend Intl.Data.Gen.Syntax.{}", namespace(version))?;
    Ok(lean)
}

/// How a version is called in Lean: `49.1` is `V49_1`.
pub fn namespace(version: &str) -> String {
    format!("V{}", version.replace(['.', '-'], "_"))
}

/// What the names of a grammar mean.
struct Known<'a> {
    right: BTreeMap<&'a str, &'a Expression>,
    properties: &'a Properties,
}

impl<'a> Known<'a> {
    fn names(productions: &'a [Production]) -> BTreeMap<&'a str, &'a Expression> {
        let names = |one: &'a Production| std::iter::once(&one.name).chain(&one.also);
        let right = |one: &'a Production| names(one).map(|name| (name.as_str(), &one.right));
        productions.iter().flat_map(right).collect()
    }

    /// The names that these productions have and that none defines. They match nothing.
    fn undefined(&self, productions: &'a [Production]) -> BTreeSet<String> {
        fn names(one: &Expression, found: &mut BTreeSet<String>) {
            match one {
                Expression::Text(..) | Expression::Set(_) => (),
                Expression::Name(name) => drop(found.insert(name.clone())),
                Expression::Sequence(all) | Expression::Choice(all) => {
                    all.iter().for_each(|one| names(one, found))
                }
                Expression::Repeated(one, ..) => names(one, found),
            }
        }
        let mut used = BTreeSet::new();
        productions.iter().for_each(|production| names(&production.right, &mut used));
        used.into_iter().filter(|name| !self.right.contains_key(name.as_str())).collect()
    }

    fn expression(&self, one: &Expression) -> Result<String> {
        let joined = |all: &[Expression], how: &str| -> Result<String> {
            let (first, rest) = all.split_first().context("an empty list")?;
            let first = self.expression(first)?;
            if rest.is_empty() {
                return Ok(first);
            }
            let rest = match how {
                "sequence" => self.expression(&Expression::Sequence(rest.to_vec()))?,
                _ => self.expression(&Expression::Choice(rest.to_vec()))?,
            };
            Ok(format!(".{how} ({first}) ({rest})"))
        };
        let text = |text: &str| {
            let points: Vec<String> = text.chars().map(|c| u32::from(c).to_string()).collect();
            format!(".text [{}]", points.join(", "))
        };
        Ok(match one {
            Expression::Text(own, _) => text(own),
            Expression::Set(set) => {
                let ranges = self.set(set)?;
                let ranges: Vec<String> = ranges.iter().map(|(from, to)| format!("({from}, {to})")).collect();
                format!(".set [{}]", ranges.join(", "))
            }
            Expression::Name(name) => format!(".name n%\"{name}\""),
            Expression::Sequence(all) => joined(all, "sequence")?,
            Expression::Choice(all) => joined(all, "choice")?,
            Expression::Repeated(one, least, most) => {
                let most = most.map_or("none".to_string(), |most| format!("(some {most})"));
                format!(".repeated ({}) {least} {most}", self.expression(one)?)
            }
        })
    }

    /// The code points in a pair of brackets.
    fn set(&self, set: &Set) -> Result<Vec<Range>> {
        let mut found: Vec<Range> = Vec::new();
        for item in &set.items {
            match item {
                Item::Range(from, to) => found.push((u32::from(*from), u32::from(*to))),
                Item::Of(name) => match self.right.get(name.as_str()) {
                    Some(Expression::Set(set)) => found.extend(self.set(set)?),
                    _ => bail!("`{name}` is no set of characters"),
                },
                Item::Property(name) => {
                    let own = self.properties.0.get(name).with_context(|| format!("no property `{name}`"))?;
                    found.extend(own);
                }
                Item::Inside(set) => found.extend(self.set(set)?),
            }
        }
        let mut found = read::joined(found);
        if set.is_negated {
            found = read::complement(&found);
        }
        match &set.without {
            Some(without) => Ok(read::without(&found, &self.set(without)?)),
            None => Ok(found),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR7: a correction names a piece that stands once in a right side; one that is not there, or that is there twice, is refused.
    #[test]
    fn corrections_replace_one_piece() {
        let text =
            "# why\ncorrection hats in hats.html\n  hat: «cap+» becomes «cap*»\n  hat: «» becomes «= »\n";
        let found = corrected(text).unwrap();
        let changes = &found[&("hats.html".to_string(), "hat".to_string())];
        let right = changes.iter().try_fold("cap+ | lid".to_string(), |right, change| change.apply(&right));
        assert_eq!(right.unwrap(), "= cap* | lid");
        assert!(changes[0].apply("cap*").is_err() && changes[0].apply("cap+ cap+").is_err());
        for wrong in [
            "  hat: «a» becomes «b»\n",
            "correction hats in hats.html\n  hat «a»\n",
            "correction hats in hats.html\n  hat: a becomes «b»\n",
        ] {
            assert!(corrected(wrong).is_err(), "{wrong}");
        }
    }
}
