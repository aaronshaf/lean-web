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
//! there is transcribed. The texts of the web have no transcription here yet: each unit of theirs waits. `uses` names what it links to,
//! so that `cargo xtask coverage` can say what is closed. `excluded` has the reason why a list of steps is no algorithm.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use versions::{VersionSet, Versions};

use crate::edition::Transcribed;
use crate::spec::Spec;
use notation::library::{self, called, excluded, in_parallel, targets};
use notation::prose::{Text, sentences};
use notation::whatwg::{Listed, OtherKind, Standard, Step};

/// What a paragraph outside a list waits for.
const SENTENCE: &str = "a sentence outside a list";

/// What a paragraph waits for that asks for nothing in so many words: it can define something, or only tell.
const PROSE: &str = "somebody to look at it";

/// The words with which a text says what must be (RFC 2119).
const ASKS: &[&str] = &["must", "shall", "should", "may", "required", "recommended", "optional"];

/// A unit.
struct Unit {
    text: String,
    unit: String,
    kind: &'static str,
    waits: BTreeSet<String>,
    uses: BTreeSet<String>,
    excluded: Option<&'static str>,
    subsystem: Option<&'static str>,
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
fn asks(sentence: &str) -> bool {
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
    if wanted.contains_key("ecma262") {
        out.extend(of_the_language(&crate::edition::Edition::new(
            set.version("ecma262")?,
            &set.directory("ecma262")?,
        ))?);
    }
    let names: BTreeSet<&str> = wanted.keys().copied().collect();
    out.extend(of_the_web(versions, &set, &names)?);
    let mut text = String::new();
    for unit in &out {
        text.push_str(&unit.line().to_string());
        text.push('\n');
    }
    print!("{text}");
    Ok(true)
}

/// A part of a clause: what it is, its lines, and whether the layout has a hole in its place.
struct Part {
    kind: &'static str,
    text: String,
    is_data: bool,
}

/// The parts of a clause's own lines, in order, without notes and examples.
fn parts(lines: &[String]) -> Vec<Part> {
    let mut out: Vec<Part> = Vec::new();
    let mut note = false;
    // The part that is open, and the tag that ends it.
    let mut open: Option<(Part, &'static str)> = None;
    for line in lines {
        let tag = line.trim();
        if note {
            note = !tag.contains("</emu-note>");
            continue;
        }
        if tag.starts_with("<emu-note") {
            note = !tag.contains("</emu-note>");
            continue;
        }
        if open.is_none() {
            let is_example = tag.contains(" example");
            let started = [
                ("<emu-alg", "algorithm", "</emu-alg>"),
                ("<emu-grammar type=\"definition\"", "production", "</emu-grammar>"),
                ("<emu-table", "table", "</emu-table>"),
                ("<p>", "requirement", "</p>"),
                ("<li>", "requirement", "</li>"),
                ("<dt", "requirement", "</dt>"),
                ("<dd>", "requirement", "</dd>"),
                ("<emu-eqn", "definition", "</emu-eqn>"),
            ];
            let Some((_, kind, end)) =
                started.iter().find(|(start, ..)| tag.starts_with(start)).filter(|_| !is_example)
            else {
                continue;
            };
            open = Some((Part { kind, text: String::new(), is_data: false }, end));
        }
        let Some((part, end)) = &mut open else { continue };
        part.is_data |= tag.contains("{{");
        part.text.push_str(tag);
        part.text.push(' ');
        if tag.contains(*end) || *end == "</li>" && tag.starts_with("<ul") {
            out.extend(open.take().map(|(part, _)| part));
        }
    }
    out
}

/// The names that a block of grammar defines: `Name[Yield] :`, `Name ::`, `Name :::`.
fn productions(text: &str) -> usize {
    let is_name = |word: &str| {
        word.starts_with(|c: char| c.is_ascii_uppercase())
            && word.chars().all(|c| c.is_ascii_alphanumeric() || "[],?~+_".contains(c))
    };
    let words: Vec<&str> = text.split_whitespace().collect();
    // `Name[Yield, Await] :` has its parameters in several words.
    let starts = words.iter().enumerate().filter(|(i, word)| {
        matches!(**word, ":" | "::" | ":::") && *i > 0 && {
            let before = words[..*i].iter().rev().take(6).copied().collect::<Vec<_>>();
            is_name(before[0]) || before[0].ends_with(']')
        }
    });
    starts.count().max(1)
}

/// The units of ECMA-262: the algorithms, productions, tables and requirements of each clause. What the transcription has is a hole in
/// the layout, and `gen --check` compares it with the text byte for byte.
fn of_the_language(edition: &crate::edition::Edition) -> Result<Vec<Unit>> {
    let transcribed: Vec<Transcribed> = edition.read()?;
    let spec = Spec::read(&edition.source.join("spec.html"))?;
    let own = own_lines(spec.lines.iter().cloned());
    let layout = own_lines(transcribed.iter().flat_map(|part| part.layout.lines().map(str::to_string)));
    let missing: BTreeMap<String, usize> = crate::check::missing(&spec, &transcribed).into_iter().collect();
    let mut out = Vec::new();
    for clause in spec.all() {
        let text = own.get(&clause.id).map(|lines| parts(lines)).unwrap_or_default();
        // A clause without a layout has nothing that is data.
        let kept = layout.get(&clause.id).map(|lines| parts(lines));
        let has_layout = kept.is_some();
        let kept = kept.unwrap_or_default();
        // The paragraphs that the layout has as they are.
        let mut left: BTreeMap<&str, usize> = BTreeMap::new();
        kept.iter().filter(|part| !part.is_data).for_each(|part| *left.entry(&part.text).or_default() += 1);
        let mut count: BTreeMap<&str, usize> = BTreeMap::new();
        for part in &text {
            let defines = part.text.contains("<dfn");
            let of_text = left.get_mut(part.text.as_str()).filter(|n| **n > 0);
            let is_left = of_text.map(|n| *n -= 1).is_some() || !has_layout;
            let asks = asks(&without_tags(&part.text)) || part.text.contains("Syntax Error");
            let kind = match part.kind {
                "requirement" if defines => "definition",
                // What it says is data in the transcription.
                "requirement" if asks || !is_left => "requirement",
                "requirement" => "prose",
                kind => kind,
            };
            let waits = match kind {
                _ if !is_left => None,
                "algorithm" => Some("an algorithm that is no data yet"),
                "production" => Some("a production that is no data yet"),
                "table" => Some("a table"),
                "prose" => Some(PROSE),
                _ => Some(SENTENCE),
            };
            for _ in 0..if kind == "production" { productions(&part.text) } else { 1 } {
                let n = count.entry(kind).or_default();
                *n += 1;
                let unit = match (kind, *n) {
                    ("algorithm", 1) => clause.id.clone(),
                    (kind, n) => format!("{}/{kind}-{n}", clause.id),
                };
                out.push(Unit {
                    text: "ecma262".to_string(),
                    unit,
                    kind,
                    waits: waits.into_iter().map(str::to_string).collect(),
                    uses: BTreeSet::new(),
                    excluded: None,
                    subsystem: None,
                });
            }
        }
        // A function that the text has only sentences about, such as `Set.prototype.keys`, which is another function.
        let is_function = !text.iter().any(|part| part.kind == "algorithm")
            && spec.lines[clause.start].contains(" type=\"");
        if is_function {
            let waits =
                missing.contains_key(&clause.id).then(|| "a function that sentences define".to_string());
            out.push(Unit {
                text: "ecma262".to_string(),
                unit: clause.id.clone(),
                kind: "algorithm",
                waits: waits.into_iter().collect(),
                uses: BTreeSet::new(),
                excluded: None,
                subsystem: None,
            });
        }
    }
    // What `gen --check` says is missing (`missing.txt`) has a unit here that waits.
    let waiting: BTreeSet<&str> = out
        .iter()
        .filter(|unit| !unit.waits.is_empty())
        .filter_map(|unit| unit.unit.split('/').next())
        .collect();
    let unseen: Vec<Unit> = missing
        .keys()
        .filter(|id| !waiting.contains(id.as_str()))
        .map(|id| Unit {
            text: "ecma262".to_string(),
            unit: format!("{id}/part-1"),
            kind: "requirement",
            waits: BTreeSet::from(["a part of a clause that is no data yet".to_string()]),
            uses: BTreeSet::new(),
            excluded: None,
            subsystem: None,
        })
        .collect();
    out.extend(unseen);
    Ok(out)
}

/// A text without its tags.
fn without_tags(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for c in text.chars() {
        match c {
            '<' => inside = true,
            '>' => inside = false,
            _ if !inside => out.push(c),
            _ => {}
        }
    }
    out
}

/// The lines of each clause that are in no clause inside it.
fn own_lines(lines: impl Iterator<Item = String>) -> BTreeMap<String, Vec<String>> {
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut open: Vec<String> = Vec::new();
    for line in lines {
        let tag = line.trim_start();
        if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
            open.push(crate::spec::attribute(tag, "id").unwrap_or_default().to_string());
            continue;
        }
        if matches!(tag, "</emu-clause>" | "</emu-annex>") {
            open.pop();
            continue;
        }
        if let Some(id) = open.last() {
            out.entry(id.clone()).or_default().push(line);
        }
    }
    out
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
    let unit = |unit: String, kind: &'static str, waits: BTreeSet<String>, under: &[String]| Unit {
        text: name.to_string(),
        unit,
        kind,
        waits,
        uses: BTreeSet::new(),
        excluded: None,
        subsystem: (name == "html" && under.iter().any(|id| CANVAS.contains(&id.as_str())))
            .then_some("Canvas, SVG and frames"),
    };
    let of_list = |listed: &Listed| {
        let mut waits = BTreeSet::new();
        constructs(&listed.algorithm.steps, &mut waits);
        Unit {
            uses: links(name, &listed.algorithm.steps),
            excluded: excluded(called, name, listed),
            ..unit(listed.id.clone(), "algorithm", waits, &listed.under)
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

    /// spec 004 FR25: the units of a clause are its algorithms, productions, tables, and the paragraphs that ask for something, without
    /// notes; one that is data in the layout is another one than one that is there as it was.
    #[test]
    fn coverage_counts_units_of_a_clause() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let found = parts(&lines(
            "<p>It must be so.</p>\n<p>It is so.</p>\n<emu-note>\n<p>It must not.</p>\n</emu-note>\n<emu-alg>\n1. Return.\n</emu-alg>\n\
             <emu-grammar type=\"definition\">\nA[Yield, Await] :\n`a`\nB ::\n`b`\n</emu-grammar>\n<emu-alg example>\n1. No.\n</emu-alg>\n<emu-alg>\n{{steps}}\n</emu-alg>",
        ));
        let shown: Vec<(&str, bool)> = found.iter().map(|part| (part.kind, part.is_data)).collect();
        assert_eq!(
            shown,
            [
                ("requirement", false),
                ("requirement", false),
                ("algorithm", false),
                ("production", false),
                ("algorithm", true)
            ]
        );
        assert_eq!(productions(&found[3].text), 2);
        assert!(asks(&found[0].text) && !asks(&found[1].text));
    }
}
