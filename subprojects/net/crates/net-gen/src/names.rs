//! A list of everything that the other modules define, so that a program can ask for a structure, a rule or a table by its name.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::lean::{Files, module};

/// A definition in the files: its name in Lean, what it takes, and its type.
struct Definition<'a> {
    name: String,
    space: String,
    arguments: Vec<(&'a str, &'a str)>,
    is: &'a str,
}

/// What a definition is, by its type.
enum Kind {
    Structure,
    Rule,
    Table,
    Range,
}

impl Kind {
    fn of(is: &str) -> Option<Kind> {
        let is_one_of = |starts: &[&str]| starts.iter().any(|start| is.starts_with(start));
        match is {
            "Abnf" => Some(Kind::Rule),
            "Bool" => Some(Kind::Range),
            "Bytes" | "Nat" | "Step" | "Block where" => Some(Kind::Table),
            _ if is_one_of(&["List ", "Array "]) => Some(Kind::Table),
            _ if is_one_of(&["Codec ", "Whole ", "Part "]) => Some(Kind::Structure),
            // A value that a text shows, of one of its own types.
            _ if is.starts_with(|c: char| c.is_ascii_uppercase())
                && is.chars().all(char::is_alphanumeric) =>
            {
                Some(Kind::Table)
            }
            _ => None,
        }
    }
}

/// The module with the names of what is defined in these files.
pub fn module_of(files: &Files) -> Result<(String, String)> {
    let mut imports = vec!["Net.Wire.Named".to_string()];
    let (mut all, mut types, mut codes) = (Vec::new(), BTreeMap::new(), Vec::new());
    for (path, lean) in files {
        imports.push(format!("Net.Gen.{}", path.trim_end_matches(".lean").replace('/', ".")));
        let mut spaces: Vec<&str> = Vec::new();
        let mut lines = lean.lines().peekable();
        while let Some(line) = lines.next() {
            if let Some(space) = line.strip_prefix("namespace ") {
                spaces.push(space);
            } else if line.starts_with("end ") {
                spaces.pop();
            } else if let Some((name, _)) =
                line.strip_prefix("@[match_pattern] abbrev ").and_then(|own| own.split_once(" : "))
            {
                let name = format!("{}.{name}", spaces.join("."));
                codes.push(format!("  (\"{}\", {name}.value)", said(&name)));
            } else if let Some(own) = line.strip_prefix("def ") {
                let space = spaces.join(".");
                all.extend(definition(own, space).with_context(|| format!("{path}: {line}"))?);
            } else if let Some((kind, name)) =
                line.split_once(' ').and_then(|(kind, own)| Some((kind, own.strip_suffix(" where")?)))
            {
                let name = format!("{}.{name}", spaces.join("."));
                match kind {
                    // A code is a number.
                    "structure" if lines.peek() == Some(&"  value : Nat") => {
                        _ = types.insert(name, Vec::new())
                    }
                    "inductive" => {
                        let cases = std::iter::from_fn(|| lines.next_if(|line| line.starts_with("  ")));
                        let names: Vec<String> =
                            cases.filter_map(|line| line.strip_prefix("  | ")).map(str::to_string).collect();
                        // One whose cases have values is none that somebody could name.
                        if names.iter().all(|name| !name.contains(' ')) {
                            types.insert(name, names);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(module(
        "Names",
        &imports,
        "What the texts define, by its name (`Net.Wire.Named`).",
        "Net.Names",
        &[],
        &(body(&all, &types)? + &pieces("codes", "(String × Nat)", "The codes of the registries.", &codes)),
    ))
}

/// A definition behind its `def`, if it is one of a structure, a rule or a table.
fn definition(own: &str, space: String) -> Result<Option<Definition<'_>>> {
    let own = own.split(" :=").next().unwrap_or(own);
    // The type stands behind the last colon outside of parentheses.
    let mut deep = 0;
    let mut at = None;
    for (i, c) in own.char_indices() {
        match c {
            '(' | '{' | '[' => deep += 1,
            ')' | '}' | ']' => deep -= 1,
            ':' if deep == 0 => at = Some(i),
            _ => {}
        }
    }
    let Some(at) = at else { return Ok(None) };
    let (left, is) = (own[..at].trim(), own[at + 1..].trim());
    let (name, left) = left.split_once(' ').unwrap_or((left, ""));
    let mut arguments = Vec::new();
    for one in left.split('(').skip(1) {
        let (name, is) =
            one.trim().trim_end_matches(')').split_once(" : ").context("an argument has a type")?;
        arguments.push((name, is));
    }
    let is_codec = name == "codec" || name.ends_with(".codec");
    let is_one = match Kind::of(is) {
        Some(Kind::Structure) => is_codec,
        // Whether a code is one of a range.
        Some(Kind::Range) => matches!(arguments[..], [("code", _)]),
        kind => kind.is_some(),
    };
    Ok(is_one.then(|| Definition { name: format!("{space}.{name}"), space, arguments, is }))
}

/// A name for people: without `Net` and what Lean needs around some words.
fn said(own: &str) -> String {
    own.trim_start_matches("Net.").trim_start_matches("Grammar.").replace(['«', '»'], "")
}

/// The name of a rule, which has hyphens in its text and cannot have them in Lean.
fn rule(own: &str) -> String {
    said(own).replace('_', "-")
}

fn body(all: &[Definition<'_>], types: &BTreeMap<String, Vec<String>>) -> Result<String> {
    let mut asked: BTreeMap<String, &Vec<String>> = BTreeMap::new();
    let (mut structures, mut rules, mut tables, mut ranges) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for own in all {
        let Definition { name, space, arguments, is } = own;
        match Kind::of(is) {
            // A list of something is a function of rules, and none by itself.
            // One whose lists look different for who writes and for who reads them.
            Some(Kind::Rule) if matches!(arguments[..], [("who", "Side")]) => {
                rules.push(format!("  (\"{}\", {name} .recipient)", rule(name)));
                rules.push(format!("  (\"{} of a sender\", {name} .sender)", rule(name)));
            }
            Some(Kind::Rule | Kind::Table) if !arguments.is_empty() => {}
            Some(Kind::Rule) => rules.push(format!("  (\"{}\", {name})", rule(name))),
            Some(Kind::Table) => {
                tables.push(format!("  (\"{}\", fun _ => toString (repr {name}))", said(name)));
            }
            Some(Kind::Range) => ranges.push(format!("  (\"{}\", fun code => {name} ⟨code⟩)", said(name))),
            _ => {
                for (_, is) in arguments.iter().filter(|(_, is)| *is != "Nat") {
                    let mut around = space.as_str();
                    let full = loop {
                        let full = format!("{around}.{is}");
                        if types.contains_key(&full) {
                            break full;
                        }
                        around =
                            around.rsplit_once('.').with_context(|| format!("no type `{is}` for {name}"))?.0;
                    };
                    asked.insert(full.clone(), &types[&full]);
                }
                let short = said(name.trim_end_matches(".codec"));
                let words: Vec<String> = arguments
                    .iter()
                    .map(|(name, _)| format!("\"{}\"", name.replace(['«', '»'], "")))
                    .collect();
                let letters: Vec<String> = (1..=arguments.len()).map(|i| format!("a{i}")).collect();
                let given: String = letters.iter().map(|own| format!(" (← argument {own})")).collect();
                structures.push(if letters.is_empty() {
                format!("  {{ name := \"{short}\", read := fun _ bytes => some ({name}.shown bytes) }}")
            } else {
                format!(
                    "  {{ name := \"{short}\", arguments := [{}], read := fun own bytes => match own with\n    | [{}] => do return ({name}{given}).shown bytes\n    | _ => none }}",
                    words.join(", "),
                    letters.join(", ")
                )
            });
            }
        }
    }
    let count = [&structures, &rules, &tables, &ranges].iter().filter(|own| !own.is_empty()).count();
    ensure!(count == 4, "there is a kind without anything");
    let mut out = String::new();
    for (name, cases) in &asked {
        let read = if cases.is_empty() {
            format!("fun own => own.toNat?.map {name}.mk")
        } else {
            let all: Vec<String> =
                cases.iter().map(|case| format!("(\"{}\", .{case})", case.replace(['«', '»'], ""))).collect();
            format!("fun own => ([{}] : List (String × {name})).lookup own", all.join(", "))
        };
        out += &format!("\ninstance : Argument {name} := ⟨{read}⟩\n");
    }
    // Lean takes a list of a few hundred as one term, which is slow, so it stands in pieces.
    out += &pieces("structures", "Named", "The structures, each with what it depends on.", &structures);
    out += &pieces("rules", "(String × Abnf)", "The rules of the grammars.", &rules);
    out += &pieces(
        "tables",
        "(String × (Unit → String))",
        "The tables, codes and examples, as Lean shows them.",
        &tables,
    );
    out +=
        &pieces("ranges", "(String × (Nat → Bool))", "The ranges of codes: whether one is in it.", &ranges);
    Ok(out)
}

/// A list in pieces of at most fifty.
fn pieces(name: &str, of: &str, about: &str, all: &[String]) -> String {
    let mut out = String::new();
    let count = all.chunks(50).len();
    for (i, piece) in all.chunks(50).enumerate() {
        out += &format!("\nprivate def {name}{i} : List {of} := [\n{}]\n", piece.join(",\n"));
    }
    let names: Vec<String> = (0..count).map(|i| format!("{name}{i}")).collect();
    out + &format!("\n/-- {about} -/\ndef {name} : List {of} :=\n  {}\n", names.join(" ++ "))
}
