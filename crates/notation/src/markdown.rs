//! Proposals that are written in Markdown (docs/notation.md, "Later texts"): RegExp Legacy Features, in its `README.md`, and Legacy reflection features for functions.
//!
//! What is made of one is a text as the standard writes it, with the line of the file for each line, and everything behind this stays as it is.
//!
//! ```text
//! ## [RegExpAlloc ( _newTarget_ )](https://tc39.github.io/ecma262/#sec-regexpalloc)
//!
//! 1. **Let _thisRealm_ be the current Realm Record.**
//! ```
//!
//! | In the file | Here |
//! |---|---|
//! | `#### set RegExp.input = _val_` | a clause with the standard's sentence for the argument of a setter |
//! | `## A heading` | a clause, which ends before the next heading that is as high. Its id is that of the clause that the heading is a link to, or the anchor that the heading has on GitHub's page; "Introduction" and "Current status" are no clauses |
//! | `1. A step` | a step of an algorithm, when the heading names one. Under any other heading steps are words about an algorithm elsewhere, and go on in their paragraph |
//! | `* An item` | an item of a list, or, under a step, words of that |
//! | `> NOTE. …` | a note |
//! | another paragraph | a paragraph |
//! | `[IsCallable]\(_x_)`, `[a List](https://…)` | their words |
//!
//! `**…**` is what a step has that is new, where the text says that "changes … are marked in **bold**". Otherwise it is a value of the standard, `*true*`, which `**empty**` is in both.
//! `1. ...` stands for steps that are not shown, and `(current step 23)` says which one of the edition a step was: neither is a step.

use std::collections::BTreeMap;

use anyhow::{Result, ensure};

/// How a text says itself that `**` and `**` are around what is new.
const IN_BOLD: &str = "are marked in **bold**";
/// The headings of what is no clause: a standard has them in its `<emu-intro>`.
const INTRODUCES: &[&str] = &["Current status", "Introduction"];

/// What a line of a file is.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Line<'a> {
    /// How many `#` it has, and what stands behind them.
    Heading(usize, &'a str),
    /// How deep it stands.
    Step(usize, &'a str),
    Item(&'a str),
    Note(&'a str),
    Words(&'a str),
    /// An empty line, a rule, or `[IsCallable]: https://…`, where a link leads.
    Nothing,
}

fn line(text: &str) -> Line<'_> {
    let bare = text.trim();
    let deep = text.len() - text.trim_start().len();
    let hashes = bare.len() - bare.trim_start_matches('#').len();
    let leads = |to: &str| to.starts_with("http") || to.starts_with('#');
    let is_address = bare.starts_with('[') && bare.split_once("]: ").is_some_and(|(_, to)| leads(to));
    if bare.chars().all(|c| c == '-') || is_address {
        return Line::Nothing;
    }
    if hashes > 0 && deep == 0 {
        return Line::Heading(hashes, bare[hashes..].trim());
    }
    match bare.split_once(". ") {
        Some((number, step)) if !number.is_empty() && number.chars().all(|c| c.is_ascii_digit()) => {
            return Line::Step(deep, step.trim());
        }
        _ => {}
    }
    match (bare.strip_prefix("* "), bare.strip_prefix('>')) {
        (Some(item), _) => Line::Item(item.trim()),
        (_, Some(note)) => Line::Note(note.trim()),
        _ => Line::Words(bare),
    }
}

/// The anchor that GitHub gives a heading: its words in lower case, with `-` between them and without other marks than that and `_`. One that is there already gets a number.
fn anchor(title: &str, known: &mut BTreeMap<String, usize>) -> String {
    let kept = title.trim().to_lowercase();
    let kept: String = kept.chars().filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_')).collect();
    let anchor = kept.replace(' ', "-");
    let before = known.entry(anchor.clone()).or_insert(0);
    *before += 1;
    if *before == 1 { anchor } else { format!("{anchor}-{}", *before - 1) }
}

/// Words without the links in them, `[a List](https://…)` and `[IsCallable]\(_x_)`, and where the first of those leads that have an address. What has two brackets is a name, `[[Realm]]`.
fn unlinked(text: &str) -> (String, Option<String>) {
    let (mut out, mut leads, mut rest) = (String::new(), None, text);
    while let Some(at) = rest.find('[') {
        out += &rest[..at];
        rest = &rest[at..];
        if rest.starts_with("[[") {
            let end = rest.find("]]").map_or(rest.len(), |end| end + 2);
            out += &rest[..end];
            rest = &rest[end..];
            continue;
        }
        let Some(end) = rest.find(']') else { break };
        out += &rest[1..end];
        rest = &rest[end + 1..];
        if let Some((address, behind)) = rest.strip_prefix('(').and_then(|rest| rest.split_once(')')) {
            leads.get_or_insert(address.to_string());
            rest = behind;
        }
    }
    (out + rest, leads)
}

/// The values of a step that has no marks for them, `is true` and `"0"`, with those of the standard, and a List and a Record with a space on both sides of what is in it.
fn with_values(text: &str) -> String {
    let marked = |word: &str| matches!(word, "true" | "false" | "null" | "undefined" | "TypeError");
    let mut out = String::new();
    let mut word = String::new();
    let mut in_string = false;
    let mut before = ' ';
    for c in text.chars().chain([' ']) {
        if in_string || c == '"' {
            out += &word;
            word.clear();
            in_string ^= c == '"';
            match (c, in_string) {
                ('"', true) => out += "*\"",
                ('"', false) => out += "\"*",
                _ => out.push(c),
            }
            before = c;
            continue;
        }
        if c.is_alphanumeric() {
            word.push(c);
            continue;
        }
        let is_name = matches!(before, '_' | '*' | '~' | '%' | '[' | '.')
            || matches!(c, '_' | '*' | '~' | '%' | '(' | ']');
        out += &if marked(&word) && !is_name { format!("*{word}*") } else { std::mem::take(&mut word) };
        word.clear();
        out.push(c);
        before = c;
    }
    out.pop();
    let out = out
        .replace("the this value", "the *this* value")
        .replace("this value", "the *this* value")
        .replace("the *the *this* value", "the *this* value")
        .replace("the the *this*", "the *this*");
    [("«[", "« ["), ("]»", "] »"), ("{[", "{ ["), ("*}", "* }"), (" ,", ","), ("  ", " ")]
        .iter()
        .fold(out, |out, (from, to)| out.replace(from, to))
}

/// The words of a line as the standard has them. `is_new` says whether what is in bold is what a step has that is new.
fn words(text: &str, is_new: bool) -> String {
    let (text, _) = unlinked(text);
    // Two spaces are one, where a line of the page was cut.
    let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let text = text.replace("\\(", "(").replace("**empty**", "~empty~").replace('’', "'");
    let text = if is_new { with_values(&text) } else { text };
    let mut out = String::new();
    for (i, part) in text.split("**").enumerate() {
        out += &match (i % 2, is_new) {
            (0, _) => part.to_string(),
            (_, true) => format!("<ins>{part}</ins>"),
            (_, false) => format!("*{part}*"),
        };
    }
    // A whole sentence in italics is no name.
    let italic = out.strip_prefix('_').and_then(|rest| rest.strip_suffix("._"));
    italic.filter(|words| !words.contains('_')).map_or(out.clone(), |words| format!("{words}."))
}

/// What a heading is about.
struct Heading {
    title: String,
    /// Whether it is an abstract operation.
    is_operation: bool,
    /// Whether steps under it are an algorithm.
    has_steps: bool,
    /// What a setter takes, `_val_`.
    takes: Option<String>,
}

impl Heading {
    fn of(title: &str) -> Heading {
        let title = title.trim().trim_end_matches('.').trim_end();
        let plain = Heading { title: title.to_string(), is_operation: false, has_steps: false, takes: None };
        if let Some((name, value)) = title.split_once('=').filter(|(name, _)| name.starts_with("set ")) {
            return Heading {
                title: name.trim().to_string(),
                has_steps: true,
                takes: Some(value.trim().to_string()),
                ..plain
            };
        }
        if title.starts_with("get ") {
            return Heading { has_steps: true, ..plain };
        }
        let Some((name, params)) = title.strip_suffix(')').and_then(|title| title.split_once('(')) else {
            return plain;
        };
        Heading {
            title: format!("{} ( {} )", name.trim(), params.trim()),
            is_operation: !name.contains('.'),
            has_steps: true,
            takes: None,
        }
    }
}

/// A step without what only says where it stands, or nothing for what stands for others.
fn step(text: &str) -> Option<&str> {
    let text = match text.strip_prefix("(current step ").and_then(|rest| rest.split_once(") ")) {
        Some((_, step)) => step.trim(),
        None => text,
    };
    (text != "...").then_some(text)
}

/// The lines of a text in Markdown as the standard would have them, each with the line of the file that it begins on.
pub fn as_the_standard(text: &str) -> Result<Vec<(usize, String)>> {
    let is_new = text.contains(IN_BOLD);
    let lines: Vec<Line> = text.lines().map(line).collect();
    let mut out: Vec<(usize, String)> = Vec::new();
    let mut anchors = BTreeMap::new();
    // The headings that are open, how high each is and what its element is called, and whether the last one names an algorithm.
    let mut open: Vec<(usize, &str)> = Vec::new();
    let mut is_algorithm = false;
    let mut i = 0;
    while i < lines.len() {
        let at = i + 1;
        // The lines that go on: those of one kind, and for words and notes all up to an empty line or another kind.
        let run =
            |goes_on: &dyn Fn(&Line) -> bool| lines[i..].iter().take_while(|line| goes_on(line)).count();
        match &lines[i] {
            Line::Nothing => i += 1,
            Line::Heading(high, title) => {
                while open.last().is_some_and(|(above, _)| above >= high) {
                    out.extend(open.pop().map(|(_, element)| (at, format!("</{element}>"))));
                }
                let (title, leads) = unlinked(title);
                let own = anchor(&title, &mut anchors);
                let of_standard = leads.as_deref().and_then(|to| to.split_once("ecma262/#"));
                let id = of_standard.map_or(own, |(_, id)| id.to_string());
                let Heading { title, is_operation, has_steps, takes } = Heading::of(&title);
                let element = if INTRODUCES.contains(&title.as_str()) { "emu-intro" } else { "emu-clause" };
                let kind = if is_operation { " type=\"abstract operation\"" } else { "" };
                open.push((*high, element));
                is_algorithm = has_steps;
                out.push((at, format!("<{element} id=\"{id}\"{kind}>")));
                out.push((at, format!("<h1>{title}</h1>")));
                // The standard has what a setter takes in a sentence.
                let takes = takes.map(|value| format!("<p>The value of the [[Set]] attribute is a built-in function that takes an argument {value}. It performs the following steps when called:</p>"));
                out.extend(takes.map(|sentence| (at, sentence)));
                i += 1;
            }
            Line::Step(..) => {
                let long = run(&|line| matches!(line, Line::Step(..) | Line::Item(_)));
                let mut steps: Vec<(usize, usize, String)> = Vec::new();
                for (k, line) in lines[i..i + long].iter().enumerate() {
                    match line {
                        Line::Step(deep, text) => {
                            steps.extend(step(text).map(|step| (at + k, *deep, words(step, is_new))))
                        }
                        // The items of a list under a step are its last words.
                        Line::Item(item) => {
                            let last = steps.last_mut().map(|(.., last)| last);
                            let is_first = matches!(lines[i + k - 1], Line::Step(..));
                            last.into_iter().for_each(|last| {
                                *last +=
                                    &format!("{}{}", if is_first { " " } else { ", " }, words(item, false))
                            });
                        }
                        _ => {}
                    }
                }
                if is_algorithm {
                    out.push((at, "<emu-alg>".to_string()));
                    out.extend(
                        steps
                            .into_iter()
                            .map(|(at, deep, step)| (at, format!("{}1. {step}", " ".repeat(deep + 2)))),
                    );
                    out.push((at + long - 1, "</emu-alg>".to_string()));
                } else {
                    let steps: Vec<String> =
                        steps.into_iter().map(|(.., step)| format!("1. {step}")).collect();
                    match out
                        .last_mut()
                        .and_then(|(_, last)| Some((last.strip_suffix("</p>")?.to_string(), last)))
                    {
                        Some((before, last)) => *last = format!("{before} {}</p>", steps.join(" ")),
                        None => out.push((at, format!("<p>{}</p>", steps.join(" ")))),
                    }
                }
                i += long;
            }
            Line::Item(_) => {
                let long = run(&|line| matches!(line, Line::Item(_)));
                out.push((at, "<ul>".to_string()));
                for (k, line) in lines[i..i + long].iter().enumerate() {
                    if let Line::Item(item) = line {
                        out.push((at + k, format!("  <li>{}</li>", words(item, false))));
                    }
                }
                out.push((at + long - 1, "</ul>".to_string()));
                i += long;
            }
            Line::Note(_) | Line::Words(_) => {
                let is_note = matches!(lines[i], Line::Note(_));
                let long = 1 + lines[i + 1..]
                    .iter()
                    .take_while(|line| {
                        matches!(line, Line::Words(_)) || is_note && matches!(line, Line::Note(_))
                    })
                    .count();
                let said = lines[i..i + long].iter().filter_map(|line| match line {
                    Line::Note(words) | Line::Words(words) if !words.is_empty() => Some(*words),
                    _ => None,
                });
                let said = words(&said.collect::<Vec<_>>().join(" "), false);
                let paragraph = format!("<p>{said}</p>");
                if is_note {
                    out.push((at, "<emu-note>".to_string()));
                    out.push((at, format!("  {paragraph}")));
                    out.push((at + long - 1, "</emu-note>".to_string()));
                } else {
                    out.push((at, paragraph));
                }
                i += long;
            }
        }
    }
    let end = lines.len();
    out.extend(open.into_iter().rev().map(|(_, element)| (end, format!("</{element}>"))));
    ensure!(!out.is_empty(), "there is nothing in it");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Vec<String> {
        as_the_standard(text).expect("it reads").into_iter().map(|(_, line)| line).collect()
    }

    const HATS: &str = "# Old hats\n\n## Introduction\n\nHats of [the last century](https://example.com/hats),\nwhich many have. Changes relative to existing algorithms are marked in **bold**.\n\n\
                        ## [Wear ( _hat_ )](https://tc39.github.io/ecma262/#sec-wear)\n\nIt puts a hat on.\n\n1. Let _size_ be the value of _hat_'s [[Size]] internal slot.\n1. ...\n1. **If _size_ is \"0\", return false.**\n\
                        1. (current step 7) For each _x_ of _hat_,\n    1. Return true.\n\n> NOTE. Nobody has to.\n> Not even you.\n\n#### get Hat.size\n\n1. Return the this value.\n\n#### set Hat.size = _val_\n\n\
                        1. Return undefined.\n\n#### get Hat.size\n\n---\n\n## Other words\n\nIt also changes a step:\n\n1. Return **empty**.\n\n* A hat is _old_.\n* A cap is not.\n\n[Wear]: https://example.com/wear\n";

    /// spec 010 FR10: a proposal in Markdown is a text as the standard writes it: a heading that leads to a clause of the edition is that clause, and another one has the anchor of its page; steps
    /// under the heading of an algorithm are an algorithm, and else words of the paragraph; what is new is in `<ins>` where the text says that this is in bold, and values have the marks of the standard.
    #[test]
    fn a_text_can_be_in_markdown() {
        assert_eq!(
            read(HATS),
            [
                "<emu-clause id=\"old-hats\">",
                "<h1>Old hats</h1>",
                "<emu-intro id=\"introduction\">",
                "<h1>Introduction</h1>",
                "<p>Hats of the last century, which many have. Changes relative to existing algorithms are marked in *bold*.</p>",
                "</emu-intro>",
                "<emu-clause id=\"sec-wear\" type=\"abstract operation\">",
                "<h1>Wear ( _hat_ )</h1>",
                "<p>It puts a hat on.</p>",
                "<emu-alg>",
                "  1. Let _size_ be the value of _hat_'s [[Size]] internal slot.",
                "  1. <ins>If _size_ is *\"0\"*, return *false*.</ins>",
                "  1. For each _x_ of _hat_,",
                "      1. Return *true*.",
                "</emu-alg>",
                "<emu-note>",
                "  <p>NOTE. Nobody has to. Not even you.</p>",
                "</emu-note>",
                "<emu-clause id=\"get-hatsize\">",
                "<h1>get Hat.size</h1>",
                "<emu-alg>",
                "  1. Return the *this* value.",
                "</emu-alg>",
                "</emu-clause>",
                "<emu-clause id=\"set-hatsize--_val_\">",
                "<h1>set Hat.size</h1>",
                "<p>The value of the [[Set]] attribute is a built-in function that takes an argument _val_. It performs the following steps when called:</p>",
                "<emu-alg>",
                "  1. Return *undefined*.",
                "</emu-alg>",
                "</emu-clause>",
                "<emu-clause id=\"get-hatsize-1\">",
                "<h1>get Hat.size</h1>",
                "</emu-clause>",
                "</emu-clause>",
                "<emu-clause id=\"other-words\">",
                "<h1>Other words</h1>",
                "<p>It also changes a step: 1. Return ~empty~.</p>",
                "<ul>",
                "  <li>A hat is _old_.</li>",
                "  <li>A cap is not.</li>",
                "</ul>",
                "</emu-clause>",
                "</emu-clause>",
            ]
        );
    }

    /// spec 010 FR10: where a text does not say that bold is what is new, it is a value of the standard.
    #[test]
    fn bold_is_a_value_unless_the_text_says_more() {
        let steps = "# F ( _x_ )\n\n1. If _x_ is **true**, return **\"no\"**.\n";
        assert!(read(steps).contains(&"  1. If _x_ is *true*, return *\"no\"*.".to_string()));
        assert!(as_the_standard("\n\n").is_err());
    }

    /// spec 010 FR10, spec 004 FR16: no word of a file is lost but what says where a step stands and where a link leads.
    #[test]
    fn no_word_is_lost() {
        let words = |text: &str| -> Vec<String> {
            text.split(|c: char| !c.is_alphanumeric())
                .filter(|word| !word.is_empty())
                .map(str::to_string)
                .collect()
        };
        let shown = read(HATS).join("\n");
        let mut left = words(&shown);
        for line in HATS.lines().filter(|line| !line.starts_with("[Wear]: ")) {
            let line = line
                .replace("(https://example.com/hats)", "")
                .replace("(https://tc39.github.io/ecma262/#sec-wear)", "")
                .replace("(current step 7)", "");
            for word in words(&line) {
                let at = left
                    .iter()
                    .position(|one| *one == word)
                    .unwrap_or_else(|| panic!("`{word}` of `{line}` is lost"));
                left.remove(at);
            }
        }
    }
}
