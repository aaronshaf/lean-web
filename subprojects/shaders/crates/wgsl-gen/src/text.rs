//! The whole of WGSL that is formal: its grammar, its lists of words, its tables and its declarations, each printed back and compared
//! with the page as it is read.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::book::{self, Part};
use crate::corrections::{self, Correction};
use crate::examples::{Example, examples};
use crate::grammar::{self, Grammar, Line};
use crate::grid::Grid;
use crate::identifiers::Letters;
use crate::lalr::{self, Plain, State};
use crate::lean::{Enumeration, Module};
use crate::names::Tokens;
use crate::page::{Blocks, Kind, Page, squeezed, words};
use crate::phrases::Phrases;
use crate::tables::{self, Rows, Tables};

pub struct Text {
    pub grammar: Grammar,
    /// How many rules the page has, and how many of them are corrected.
    pub rules: (usize, usize),
    /// The lines of the rules as the page has them, by the names of the rules.
    pub lines: BTreeMap<String, Vec<Line>>,
    pub tokens: Tokens,
    pub plain: Plain,
    pub states: Vec<State>,
    pub enumerations: Vec<Enumeration>,
    pub modules: Vec<Module>,
    pub tables: Tables,
    /// The declarations and other pieces of code outside of the examples, by their places.
    pub codes: Vec<String>,
    pub letters: Letters,
    pub examples: Vec<Example>,
}

/// The files that it is read from.
pub struct Files<'a> {
    pub page: &'a Path,
    pub phrasebook: &'a Path,
    /// Where a rule of the grammar is not what the text means.
    pub corrections: &'a Path,
    pub letters: &'a Path,
}

fn file(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

impl Text {
    pub fn read(files: &Files) -> Result<Text> {
        Text::of(
            &file(files.page)?,
            &file(files.phrasebook)?,
            &file(files.corrections)?,
            &file(files.letters)?,
        )
    }

    fn of(page: &str, phrasebook: &str, corrections: &str, letters: &str) -> Result<Text> {
        let page = Page::read(page)?;
        let blocks = page.blocks()?;
        let corrections = corrections::read(corrections)?;
        let (grammar, tokens, lines) = read_grammar(&blocks, &corrections)?;
        let plain = Plain::new(&grammar);
        let states = lalr::states(&plain).context("the grammar is not LALR(1)")?;
        let grids = blocks.of(Kind::Table).map(|block| Grid::read(&block)).collect::<Result<Vec<_>>>()?;
        let parts = book::read(phrasebook)?;
        let mut enumerations = Vec::new();
        let mut kinds = Vec::new();
        for part in &parts {
            match part.name.split_once(' ') {
                Some(("enumeration", name)) => enumerations.push(enumeration(part, name, &grids, &tokens)?),
                Some(("module" | "table" | "code", _)) => {}
                _ => kinds.push(part.clone()),
            }
        }
        let names = enumerations.iter().map(|one| (one.name.clone(), one.names.clone())).collect();
        let phrases = Phrases::new(&kinds, names)?;
        let mut tables = tables::read(&grids, &parts, &phrases)?;
        let codes = read_codes(&blocks, &parts, &phrases, &mut tables)?;
        let unused: Vec<String> =
            phrases.lines().filter(|line| !tables.lines.contains(line)).map(|n| n.to_string()).collect();
        ensure!(
            unused.is_empty(),
            "the text has nothing for these lines of the phrasebook: {}",
            unused.join(", ")
        );
        let modules = modules(&parts, &tables)?;
        let letters = Letters::read(letters)?;
        Ok(Text {
            // The reserved words are a rule on the page and none of the grammar.
            rules: (lines.len() - 1, corrections.len()),
            lines,
            grammar,
            tokens,
            plain,
            states,
            enumerations,
            modules,
            tables,
            codes,
            letters,
            examples: examples(page.root()),
        })
    }
}

/// The rules of the grammar with their corrections, the lists of words that it needs, and the lines of the rules.
fn read_grammar(
    blocks: &Blocks,
    corrections: &[Correction],
) -> Result<(Grammar, Tokens, BTreeMap<String, Vec<Line>>)> {
    let (mut rules, mut lines) = (Vec::new(), BTreeMap::new());
    for block in blocks.of(Kind::Rule) {
        let (rule, own) = grammar::read(&block)?;
        let (printed, text) = (rule.to_string(), words(&block.element.children));
        ensure!(squeezed(&printed) == squeezed(&text), "the rule `{}` is printed as `{printed}`", rule.name);
        ensure!(lines.insert(rule.name.clone(), own).is_none(), "two rules are called `{}`", rule.name);
        rules.push(rule);
    }
    // §16.2: the reserved words are written as a rule that no other one names.
    let place =
        rules.iter().position(|rule| rule.name == "_reserved").context("no rule has the reserved words")?;
    let reserved = rules.remove(place);
    // The first rule is what a module is.
    let first = rules
        .iter()
        .position(|rule| rule.name == "translation_unit")
        .context("no rule is `translation_unit`")?;
    rules[..=first].rotate_right(1);
    corrections::correct(&mut rules, corrections)?;
    let grammar = Grammar::new(rules)?;
    let tokens = Tokens::read(blocks, &reserved)?;
    tokens.check(&grammar)?;
    Ok((grammar, tokens, lines))
}

/// The names that a table or a list of the text has.
fn enumeration(part: &Part, name: &str, grids: &[Grid], tokens: &Tokens) -> Result<Enumeration> {
    let whole = || format!("`[{}]`", part.name);
    let [entry] = part.entries.as_slice() else { bail!("{} has more than one meaning", whole()) };
    let [(_, place)] = entry.words.as_slice() else { bail!("{} has more than one place", whole()) };
    let (kind, place) =
        place.split_once(' ').with_context(|| format!("{}: `{place}` has no kind", whole()))?;
    let names = match kind {
        "table" => tables::first_column(grids, place)?,
        "list" => {
            let found = tokens.names.iter().find(|list| list.place == place);
            found.with_context(|| format!("{}: no list is {place}", whole()))?.names.clone()
        }
        _ => bail!("{}: `{kind}` is neither a table nor a list", whole()),
    };
    Ok(Enumeration { name: name.to_string(), about: entry.meaning.clone(), place: place.to_string(), names })
}

/// The pieces of code that are no examples: `[code <list> : <type>]` says of a section, or of all that a number like `17.8.` begins,
/// as what its code is read.
fn read_codes(
    blocks: &Blocks,
    parts: &[Part],
    phrases: &Phrases,
    tables: &mut Tables,
) -> Result<Vec<String>> {
    let mut schemas = Vec::new();
    for part in parts {
        let Some(name) = part.name.strip_prefix("code ") else { continue };
        let (name, of) = name.split_once(" : ").with_context(|| format!("`[{}]` has no type", part.name))?;
        tables.lists.push(tables::List {
            name: name.to_string(),
            of: of.to_string(),
            about: part.about.clone(),
            tables: vec![],
        });
        for entry in &part.entries {
            for (line, words) in &entry.words {
                let (section, kind) =
                    words.split_once(' ').with_context(|| format!("line {line} has no kind"))?;
                schemas.push((section, kind, &entry.meaning, tables.lists.len() - 1));
            }
        }
    }
    let mut out = Vec::new();
    for block in blocks.of(Kind::Code) {
        let number = block.section.number.as_str();
        let place = format!("{}/code-{}", block.section.id, block.number);
        let is_of =
            |section: &str| section == number || section.ends_with('.') && number.starts_with(section);
        let mut own = schemas.iter().filter(|(section, ..)| is_of(section));
        let (_, kind, meaning, list) =
            own.next().with_context(|| format!("no `[code …]` is about {place}"))?;
        ensure!(own.next().is_none(), "two `[code …]` are about {place}");
        let text = words(&block.element.children);
        let read = phrases.one(kind, &text).with_context(|| format!("in the code {place}"))?;
        ensure!(squeezed(&read.words) == squeezed(&text), "{place} is printed as `{}`", read.words);
        tables.lines.extend(read.lines);
        tables.lists[*list].tables.push(Rows {
            place: place.clone(),
            section: number.to_string(),
            caption: String::new(),
            rows: vec![meaning.replace("{0}", &read.lean)],
        });
        out.push(place);
    }
    Ok(out)
}

/// The lists by the modules that they go to: `[module …]` begins one.
fn modules(parts: &[Part], tables: &Tables) -> Result<Vec<Module>> {
    let mut out: Vec<Module> = Vec::new();
    let mut lists = BTreeMap::new();
    for list in &tables.lists {
        ensure!(lists.insert(list.name.as_str(), list).is_none(), "two lists are called {}", list.name);
    }
    let mut seen = BTreeSet::new();
    for part in parts {
        let Some((what, name)) = part.name.split_once(' ') else { continue };
        if what == "module" {
            let entry = part.entries.first().context("a module says what is in it")?;
            let import = entry.words.first().context("a module says what it imports")?;
            out.push(Module {
                name: name.to_string(),
                about: entry.meaning.clone(),
                import: import.1.clone(),
                lists: vec![],
            });
        }
        if let ("table" | "code", Some((name, _))) = (what, name.split_once(" : ")) {
            let module = out.last_mut().with_context(|| format!("the list {name} is in no module"))?;
            let list = lists.get(name).with_context(|| format!("nothing became of the list {name}"))?;
            ensure!(!list.tables.is_empty(), "no table is for the list {name}");
            seen.insert(name);
            module.lists.push((*list).clone());
        }
    }
    ensure!(seen.len() == lists.len(), "a list is in no module");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAGE: &str = "<h2 class=heading data-level=3.2 id=blankspace-and-line-breaks>3.2. B</h2>\
        <p>The following is the set of code points in Pattern_White_Space:</p><ul><li>space (U+0020)</ul>\
        <h2 class=heading data-level=3.8.1 id=names>3.8.1. N</h2><p>Names:</p><ul><li><code>'align'</code></ul>\
        <h2 class=heading data-level=5 id=decl>5. D</h2><div class=syntax><dfn id=syntax-one>one</dfn> :\
        <p><span class=choice></span> <a href='#syntax_kw-if'><code>'if'</code></a> <a href='#syntax_sym-at'><code>'@'</code></a> \
        <code>'align'</code></p></div>\
        <div class=syntax><dfn id=syntax-translation_unit>translation_unit</dfn> :<p><span class=choice></span> \
        <a href=#syntax-one>one</a> *</p></div>\
        <table><tr><th>Type<th>Size<tr><td>i32<td>4</table><pre>fn f() -> i32</pre>\
        <h2 class=heading data-level=16.1 id=keyword-summary>16.1. K</h2><ul><li>if</ul>\
        <h2 class=heading data-level=16.2 id=reserved-words>16.2. R</h2><div class=syntax><dfn id=syntax-_reserved>_reserved</dfn> :\
        <p><span class=choice>|</span> <code>'goto'</code></p></div>\
        <h2 class=heading data-level=16.3 id=syntactic-tokens>16.3. S</h2><p>The syntactic tokens are:</p><ul>\
        <li><dfn id=syntax_sym-at><code>'@'</code></dfn> (Code point: U+0040)</ul>";

    const BOOK: &str = "[enumeration Name]\nThe names.\n  list names/1\n\n[module All]\nAll.\n  Shaders.Wgsl.Type\n\n[type]\n.i32\n  i32\n\n\
        [declaration]\n{t}\n  fn f() -> {t:type}\n\n[table sizes : Ty × Nat]\n({0}, {1})\n  Type: type | Size: number\n\n\
        [code functions : Ty]\n{0}\n  5 declaration\n";

    const LETTERS: &str = "0041 ; XID_Start\n0041 ; XID_Continue\n";

    /// spec 067 FR3: a whole text is read: its grammar with the lists of words, its names, its tables and its code.
    #[test]
    fn a_text_is_read_whole() {
        let text = Text::of(PAGE, BOOK, "", LETTERS).unwrap();
        assert_eq!((text.rules, text.plain.tokens.len(), text.tokens.reserved.len()), ((2, 0), 3, 1));
        assert_eq!(text.grammar.rules[0].name, "translation_unit");
        assert_eq!(text.enumerations[0].names, ["align"]);
        let lists: Vec<_> = text.modules[0]
            .lists
            .iter()
            .map(|list| (list.name.as_str(), list.tables[0].rows.clone()))
            .collect();
        assert_eq!(
            lists,
            [("sizes", vec!["(.i32, 4)".to_string()]), ("functions", vec![".i32".to_string()])]
        );
        assert_eq!(text.codes, ["decl/code-1"]);
    }

    /// spec 067 FR3: what one side has and the other does not stops the reader: words without a use, a table, a rule, a piece of code or a
    /// name without its place.
    #[test]
    fn both_sides_have_the_same() {
        for (from, to) in [
            ("[type]\n", "[type]\n.u32\n  u32\n"),
            ("[table sizes : Ty × Nat]\n({0}, {1})\n  Type: type | Size: number\n", ""),
            ("  5 declaration", "  6 declaration"),
            ("  list names/1", "  list names/2"),
            ("[module All]\nAll.\n  Shaders.Wgsl.Type\n", ""),
        ] {
            assert_eq!(BOOK.matches(from).count(), 1, "{from}");
            assert!(Text::of(PAGE, &BOOK.replace(from, to), "", LETTERS).is_err(), "{from}");
        }
        for (from, to) in [
            ("syntax-translation_unit>translation_unit", "syntax-other>other"),
            ("<li>if", "<li>if<li>else"),
            ("U+0040", "U+0041"),
            ("<code>'goto'", "<code>'if'"),
            ("fn f()", "fn g()"),
            ("_reserved>_reserved", "words>words"),
        ] {
            assert_eq!(PAGE.matches(from).count(), 1, "{from}");
            assert!(Text::of(&PAGE.replace(from, to), BOOK, "", LETTERS).is_err(), "{from}");
        }
    }
}
