//! `notation coverage --input <name>=<directory> …`: the units of the texts, and what each waits for (spec 004 FR25).
//!
//! A unit is a list of steps, a definition, a paragraph outside a list that says what must be, a table, a production, or a block of
//! IDL. They are counted from the text itself, and nothing is counted that the text says is not to be done: notes, examples and
//! informative sections. Each is a line of JSON:
//!
//! ```text
//! {"text":"dom","unit":"concept-node-append","kind":"algorithm","waits":[],"uses":["dom:concept-node-pre-insert"]}
//! ```
//!
//! `waits` has the constructs that hold it back, with names taken out, so that equal ones add up over all texts. One without anything
//! there is transcribed. The texts of the web have no transcription here yet: each unit of theirs waits. `uses` names what it calls,
//! so that `cargo xtask coverage` can say what is closed. `excluded` has the reason why a list of steps is no algorithm. A line for each text
//! says which of its files were read, and how many units are from each: `{"text":"dom","read":{"spec.html":893}}`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use versions::{VersionSet, Versions};

use notation::library::{self, called, excluded, in_parallel, targets};
use notation::prose::{Text, sentences};
use notation::whatwg::{Listed, OtherKind, Standard, Step};

use crate::clauses::Units;
use crate::edition::Edition;

/// What a unit waits for that somebody has read once.
pub const SECOND: &str = "a second reader";

/// What a paragraph outside a list waits for.
pub const SENTENCE: &str = "a sentence outside a list";

/// What a paragraph waits for that asks for nothing in so many words: it can define something, or only tell.
pub const PROSE: &str = "somebody to look at it";

/// The words with which a text says what must be (RFC 2119).
const ASKS: &[&str] = &["must", "shall", "should", "may", "required", "recommended", "optional"];

/// A unit.
pub struct Unit {
    pub text: String,
    pub unit: String,
    pub kind: &'static str,
    pub waits: BTreeSet<String>,
    pub uses: BTreeSet<String>,
    pub excluded: Option<&'static str>,
    pub subsystem: Option<&'static str>,
    /// The file that it is in.
    pub page: PathBuf,
    /// Its text, and what is said about it in the layout, for who looks at it.
    pub says: String,
    pub mark: Option<String>,
}

impl Unit {
    fn line(&self) -> Value {
        let mut out = json!({"text": self.text, "unit": self.unit, "kind": self.kind, "waits": self.waits, "uses": self.uses});
        if let Some(why) = self.excluded {
            out = json!({"text": self.text, "unit": self.unit, "kind": self.kind, "excluded": why});
        }
        if let Some(subsystem) = self.subsystem {
            out["subsystem"] = json!(subsystem);
        }
        out
    }
}

/// Whether a sentence says what must be.
pub fn asks(sentence: &str) -> bool {
    sentence
        .split(|c: char| !c.is_ascii_alphabetic())
        .any(|word| ASKS.contains(&word.to_ascii_lowercase().as_str()))
}

/// Print the units of the inputs that this crate reads: ECMA-262, and the texts of the web.
pub fn print(versions: &Versions, inputs: &[&str]) -> Result<bool> {
    let set = versions.set(versions::DEFAULT_SET)?;
    let mut wanted: BTreeMap<&str, PathBuf> = BTreeMap::new();
    for input in inputs {
        let (name, directory) =
            input.split_once('=').with_context(|| format!("`{input}` is no <name>=<directory>"))?;
        wanted.insert(name, PathBuf::from(directory));
    }
    let same =
        |a: &Path, b: &Path| a.canonicalize().ok().zip(b.canonicalize().ok()).is_some_and(|(a, b)| a == b);
    for (name, directory) in &wanted {
        let ours = set.directory(name)?;
        ensure!(
            same(directory, &ours),
            "{name} is read at {}, and {} was asked for",
            ours.display(),
            directory.display()
        );
    }
    let mut out = Vec::new();
    // The files of each text that are read, by their paths in it, each with how many units are from it.
    let mut read: BTreeMap<String, BTreeMap<PathBuf, usize>> = BTreeMap::new();
    // The edition of ECMA-262, and the texts that add to it.
    let edition = Edition::new(set.version("ecma262")?, &set.directory("ecma262")?);
    let ours: Vec<Edition> = [edition.clone()].into_iter().chain(edition.later_texts(versions)?).collect();
    let project = crate::clauses::project(versions)?;
    for text in ours.iter().filter(|text| wanted.contains_key(text.input.as_str())) {
        out.extend(Units::new(&project, text)?.all()?);
        let spec = text.text()?;
        let files = spec.imports.iter().map(String::as_str).chain([text.file.as_str()]);
        read.insert(text.input.clone(), files.map(|name| (name.into(), 0)).collect());
    }
    let is_ours = |name: &str| ours.iter().any(|text| text.input == name);
    let names: BTreeSet<&str> = wanted.keys().copied().filter(|name| !is_ours(name)).collect();
    out.extend(of_the_web(versions, &set, &names)?);
    for text in library::pinned(versions, &set)?.into_iter().filter(|text| names.contains(&text.name[..])) {
        let directory = set.directory(&text.name)?;
        let own = text.pages.iter().map(|page| Ok((page.strip_prefix(&directory)?.to_path_buf(), 0)));
        read.insert(text.name, own.collect::<Result<_>>()?);
    }
    for unit in &out {
        let files = read.get_mut(&unit.text).with_context(|| format!("nothing is read of {}", unit.text))?;
        let count = files.iter_mut().find(|(file, _)| unit.page.ends_with(file));
        *count.with_context(|| format!("{} of {} is from no file", unit.unit, unit.text))?.1 += 1;
    }
    let mut text = String::new();
    for (name, files) in read {
        text.push_str(&format!("{}\n", json!({"text": name, "read": files})));
    }
    for unit in &out {
        text.push_str(&unit.line().to_string());
        text.push('\n');
    }
    print!("{text}");
    Ok(true)
}

/// The units of the texts of the web with these names. Nothing of them is transcribed here yet, so each waits for its construct.
fn of_the_web(versions: &Versions, set: &VersionSet, names: &BTreeSet<&str>) -> Result<Vec<Unit>> {
    let texts = library::pinned(versions, set)?;
    let pages = library::read(versions, set, &texts)?;
    let read: Vec<(&str, &Standard)> = texts.iter().map(|text| text.name.as_str()).zip(&pages).collect();
    // The first who asks computes it, and here all processors do.
    in_parallel(&read, |(_, page)| page.lists().len());
    let called = called(&read);
    let wanted: Vec<(&str, &Standard)> = read.into_iter().filter(|(name, _)| names.contains(name)).collect();
    Ok(in_parallel(&wanted, |(name, page)| of_a_text(&called, name, page)).into_iter().flatten().collect())
}

/// The units of a text: its lists of steps, and what it says outside of them.
fn of_a_text(called: &BTreeSet<String>, name: &str, page: &Standard) -> Vec<Unit> {
    let unit =
        |unit: String, kind: &'static str, waits: BTreeSet<String>, under: &[String], file: &str| Unit {
            text: name.to_string(),
            page: PathBuf::from(file),
            unit,
            kind,
            waits,
            uses: BTreeSet::new(),
            excluded: None,
            says: String::new(),
            mark: None,
            subsystem: (name == "html" && under.iter().any(|id| CANVAS.contains(&id.as_str())))
                .then_some("Canvas, SVG and frames"),
        };
    let of_list = |listed: &Listed| {
        let mut waits = BTreeSet::new();
        constructs(&listed.algorithm.steps, &mut waits);
        Unit {
            uses: links(name, &listed.algorithm.steps),
            excluded: excluded(called, name, listed),
            ..unit(listed.id.clone(), "algorithm", waits, &listed.under, &listed.page)
        }
    };
    let mut out: Vec<Unit> = page.lists().iter().map(of_list).collect();
    let known: BTreeSet<&str> = page
        .lists()
        .iter()
        .flat_map(|listed| [listed.id.as_str(), listed.id.split('+').next().unwrap_or_default()])
        .collect();
    let intros: BTreeSet<&str> = page.lists().iter().map(|listed| &*listed.algorithm.intro).collect();
    let mut counts: BTreeMap<(String, &'static str), usize> = BTreeMap::new();
    for other in page.others() {
        // What introduces a list of steps belongs to it.
        if other.aside.is_some() || intros.contains(&*other.text) {
            continue;
        }
        let mut numbered = |kind: &'static str, waits: &str| {
            let n = counts.entry((other.heading.clone(), kind)).or_default();
            *n += 1;
            unit(
                format!("{}/{kind}-{n}", other.heading),
                kind,
                BTreeSet::from([waits.to_string()]),
                &other.under,
                &other.page,
            )
        };
        match other.kind {
            OtherKind::Idl => out.push(numbered("structure", "a block of IDL")),
            OtherKind::Production => out.push(numbered("production", "a production of another grammar")),
            OtherKind::Property => out.push(numbered("structure", "the table of a property or an element")),
            OtherKind::Table => out.push(numbered("table", "a table")),
            OtherKind::Css => out.push(numbered("data", "a style sheet")),
            OtherKind::Code => {
                out.push(Unit { excluded: Some("it is code for the reader"), ..numbered("data", "") })
            }
            OtherKind::Paragraph => {
                let ids: Vec<&String> = other.ids.iter().filter(|id| !known.contains(id.as_str())).collect();
                let asks = sentences(&other.text).iter().any(|sentence| asks(sentence));
                match asks {
                    _ if !ids.is_empty() => {}
                    true => out.push(numbered("requirement", SENTENCE)),
                    false => out.push(numbered("prose", PROSE)),
                }
                for id in ids {
                    // Two definitions in one heading have the heading's id.
                    let n = counts.entry((id.clone(), "definition")).or_default();
                    *n += 1;
                    let id = if *n == 1 { id.clone() } else { format!("{id}+{n}") };
                    out.push(unit(
                        id,
                        "definition",
                        BTreeSet::from(["a definition".to_string()]),
                        &other.under,
                        &other.page,
                    ));
                }
            }
        }
    }
    out
}

/// The headings of HTML's sections about `canvas`, which another subsystem has.
const CANVAS: &[&str] =
    &["the-canvas-element", "offscreencanvas", "2dcontext", "the-offscreencanvas-interface", "images-2"];

/// The definitions that some steps link to.
fn links(name: &str, steps: &[Step]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for step in steps {
        out.extend(
            targets(name, &step.text)
                .into_iter()
                .filter(|target| !target.contains("://"))
                .map(|target| target.replacen('#', ":", 1)),
        );
        out.extend(links(name, &step.body));
    }
    out
}

/// The constructs of some steps.
fn constructs(steps: &[Step], out: &mut BTreeSet<String>) {
    for step in steps {
        out.extend(sentences(&step.text).iter().map(|sentence: &Text| construct(sentence)));
        constructs(&step.body, out);
    }
}

/// What a sentence is: how it begins, with names, values and numbers taken out.
fn construct(sentence: &str) -> String {
    if sentence.trim().is_empty() {
        return "cases with nothing in front of them".to_string();
    }
    general(sentence).split_whitespace().take(3).collect::<Vec<_>>().join(" ")
}

/// A text whose names, code, values and numbers are `_x_`, `` `c` ``, `"s"` and `0`.
fn general(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '_' | '`' | '"' => {
                // What is inside of the mark, with the character that closes it.
                chars.by_ref().find(|next| *next == c);
                out.push_str(match c {
                    '_' => "_x_",
                    '`' => "`c`",
                    _ => "\"s\"",
                });
            }
            '*' => {}
            c if c.is_ascii_digit() => {
                while chars.peek().is_some_and(|c| c.is_ascii_digit() || *c == '.') {
                    chars.next();
                }
                out.push('0');
            }
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: equal constructs have the same words, whatever they are about.
    #[test]
    fn constructs_have_no_names() {
        for sentence in ["Set _a_ to 1.", "Set _longName_ to `b`."] {
            assert_eq!(construct(sentence), "Set _x_ to");
        }
        assert_eq!(construct("↪ If *\"a\"*:"), "↪ If \"s\":");
        assert_eq!(construct("  "), "cases with nothing in front of them");
    }

    /// spec 004 FR25: the units of a page are its lists of steps, definitions, requirements, tables, blocks of IDL and of grammars. What
    /// it says for the reader is none, and a list in an informative section is one that is not to be done, unless an algorithm calls it.
    #[test]
    fn coverage_counts_units_from_the_text() {
        let page = notation::whatwg::page(
            "<h2 id=a>A <dfn id=title>title</dfn></h2>\
             <p>To <dfn id=run>run</dfn> it, run these steps:</p><ol><li><p>Return.<li><p><a href=#other>Do</a> it.</ol>\
             <p>A <dfn id=thing>thing</dfn> is a string.</p><p>It must be so.<p>It is so.\
             <dl><dt><dfn id=term>term</dfn><dd>What it is.</dl><div>It must be <b>loose</b>.<p>It is.</div>\
             <p class=note>It must not.<div class=example><p>It must not.</div><p class=advisement>It must be.\
             <table><tr><th><dfn id=cell>One</dfn><tr><td>1</table><table class=\"def propdef\"><tr><th>Name:<td>x</table>\
             <pre class=\"def idl\">interface A {};</pre><pre class=\"prod\">x = y</pre>\
             <pre><code class=css>p { }</code></pre><pre>p</pre><aside class=dfn-panel>It must not.</aside>\
             <h2 id=b>B</h2><p><em>This section is not normative.</em></p><p>It must be so.</p>\
             <p>To <dfn id=other>do</dfn> it:</p><ol><li><p>Return 1.</ol><p>To <dfn id=third>do more</dfn>:</p><ol><li><p>Return 2.</ol>\
             <h2 id=index>Index</h2><ul><li>It must not.</ul>",
        )
        .map(Standard::of)
        .expect("a page");
        let units = of_a_text(&called(&[("x", &page)]), "x", &page);
        let shown: Vec<(&str, &str, bool)> =
            units.iter().map(|unit| (unit.unit.as_str(), unit.kind, unit.excluded.is_none())).collect();
        assert_eq!(
            shown,
            [
                ("run", "algorithm", true),
                ("other", "algorithm", true),
                ("third", "algorithm", false),
                ("title", "definition", true),
                ("thing", "definition", true),
                ("a/requirement-1", "requirement", true),
                ("a/prose-1", "prose", true),
                ("term", "definition", true),
                ("a/prose-2", "prose", true),
                ("a/requirement-2", "requirement", true),
                ("a/prose-3", "prose", true),
                ("a/requirement-3", "requirement", true),
                ("a/table-1", "table", true),
                ("a/structure-1", "structure", true),
                ("a/structure-2", "structure", true),
                ("a/production-1", "production", true),
                ("a/data-1", "data", true),
                ("a/data-2", "data", false),
            ]
        );
        assert_eq!(units[0].uses, BTreeSet::from(["x:other".to_string()]));
        assert!(units.iter().all(|unit| !unit.waits.is_empty()));
    }

    /// spec 004 FR25: of a text of several pages, each unit is from the page that it is in, one under a heading without an id too, whose
    /// name says nothing about the page.
    #[test]
    fn units_say_which_page_they_are_from() {
        let root = std::env::temp_dir().join(format!("lean-web-pages-of-units-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let pages = [
            ("spec.html", "<h1>Shapes</h1><nav><a href=\"b.html\">B</a> <a href=\"a.html\">A</a></nav>"),
            ("a.html", "<h1>Appendix A</h1><p>Do this:</p><ol><li>Return 1.</ol><p>It must be round.</p>"),
            (
                "b.html",
                "<h1 id=b>B</h1><p>A <dfn id=shape>shape</dfn> is a string.</p><div><p>It must be so.</div>",
            ),
            ("c.html", "<h1>Changes</h1>"),
        ];
        let mut own = Vec::new();
        for (name, text) in pages {
            std::fs::write(root.join(name), text).unwrap();
            own.push(root.join(name));
        }
        let page = library::tree(&own).map(Standard::of).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        let units = of_a_text(&called(&[("x", &page)]), "x", &page);
        let shown: Vec<(&str, &str)> = units
            .iter()
            .map(|unit| (unit.unit.as_str(), unit.page.file_name().and_then(|name| name.to_str()).unwrap()))
            .collect();
        assert_eq!(
            shown,
            [
                ("appendix-a/1", "a.html"),
                ("shape", "b.html"),
                ("b/requirement-1", "b.html"),
                ("appendix-a/requirement-1", "a.html"),
            ]
        );
    }
}
