//! The plain instructions of the text format in the form in which the parser reads them: a row for each production of `Tplaininstr_` by its
//! keyword, with what follows it and the instruction that it is.
//!
//! The productions that are abbreviations only say that an index is left out, and are read by hand (`Wasm.Text.Instructions`), as are the few
//! instructions whose operands no other has.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use anyhow::{Context, Result, bail, ensure};

use super::con::{Con, Item};

/// The keywords whose operands are read by hand.
const BY_HAND: &[&str] = &[
    "select",
    "br_table",
    "br_on_cast",
    "br_on_cast_fail",
    "call_indirect",
    "return_call_indirect",
    "ref.null",
    "ref.test",
    "ref.cast",
    "array.new_fixed",
    "i32.const",
    "i64.const",
    "f32.const",
    "f64.const",
    "v128.const",
    "i8x16.shuffle",
];

/// The conditions of an instruction that name what is read. They have to be unfolded to see that they hold for every value.
const OF_OPERANDS: &str = "Instr.";

/// The spaces of indices that a production names, as `Tfuncidx_` does.
fn space(premise: &str) -> Option<&str> {
    let grammar = premise.strip_prefix("Spec.T")?.split(' ').next()?;
    grammar.strip_suffix('_').filter(|name| name.ends_with("idx"))
}

/// The keyword of a production, and the instruction that it is, which ends its conclusion.
fn conclusion(con: &Con) -> Result<(&str, &str)> {
    let rest = con.conclusion.split_once("[\"").context("no keyword")?.1;
    let (keyword, rest) = rest.split_once('"').context("a keyword without its end")?;
    let at = rest.find(" (Instr.").or_else(|| rest.find(" Instr.")).context("no instruction")?;
    Ok((keyword, rest[at + 1..].trim()))
}

/// A term with a proof where its name stands.
fn put(term: &str, name: &str, proof: &str) -> String {
    let is_letter = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = term;
    while let Some(at) = rest.find(is_letter) {
        out += &rest[..at];
        let word = &rest[at..];
        let end = word.find(|c| !is_letter(c)).unwrap_or(word.len());
        out += if &word[..end] == name { proof } else { &word[..end] };
        rest = &word[end..];
    }
    out + rest
}

/// The row of a production, or none if it is read by hand.
pub fn row(con: &Con) -> Result<Option<String>> {
    let (keyword, instruction) = conclusion(con)?;
    if BY_HAND.contains(&keyword) {
        return Ok(None);
    }
    let mut instruction = instruction.to_string();
    let mut operands: Vec<(String, &str)> = vec![];
    for item in &con.items {
        match item {
            Item::Binder(..) => {}
            Item::Proof(name, prop) => {
                let unfolded = prop.split(' ').next().filter(|name| name.starts_with(OF_OPERANDS));
                let by = unfolded.map(|name| format!("unfold {name}; ")).unwrap_or_default();
                instruction = put(&instruction, name, &format!("(by {by}decide +kernel)"));
            }
            Item::Premise(premise) => {
                let variable = premise.rsplit(' ').next().context("an empty premise")?;
                let kind = if let Some(space) = space(premise) {
                    format!(".{space}")
                } else if let Some(rest) = premise.strip_prefix("Spec.Tmemarg_ ") {
                    format!("(.memarg {})", rest.split(' ').next().unwrap_or_default())
                } else if premise.starts_with("Spec.Tlaneidx ") {
                    ".lane".to_string()
                } else if premise.starts_with("Spec.Tfieldidx__ ") {
                    ".field".to_string()
                } else {
                    bail!("an operand that no row has: {premise}")
                };
                operands.push((kind, variable));
            }
        }
    }
    let kinds: Vec<&str> = operands.iter().map(|(kind, _)| kind.as_str()).collect();
    let variables: String = operands.iter().map(|(_, variable)| format!(" {variable}")).collect();
    let row = match kinds.as_slice() {
        [] => format!(".alone ({instruction})"),
        [".lane"] => format!(".lane fun{variables} => {instruction}"),
        [first, ".field"] if *first == ".typeidx" => format!(".field fun{variables} => {instruction}"),
        [_, memarg, ".lane"] => {
            let natural = memarg.trim_matches(['(', ')']).trim_start_matches(".memarg ");
            format!(".memoryLane {natural} fun{variables} => {instruction}")
        }
        [_, memarg] if memarg.starts_with("(.memarg") => {
            let natural = memarg.trim_matches(['(', ')']).trim_start_matches(".memarg ");
            format!(".memory {natural} fun{variables} => {instruction}")
        }
        [one] => format!(".index {one} fun{variables} => {instruction}"),
        [one, two] => format!(".indices {one} {two} fun{variables} => {instruction}"),
        _ => bail!("{} operands", kinds.len()),
    };
    Ok(Some(format!("  (\"{keyword}\", {row})")))
}

/// The module with the rows of these productions, which are all of `Tplaininstr_` but its abbreviations, and with every word of the grammars: "only those
/// tokens are defined to be keywords that occur as a terminal symbol in literal form" (`text/lexical.rst`).
pub fn module(cons: &[Con], words: &BTreeSet<String>) -> Result<String> {
    let mut rows = vec![];
    let mut by_hand = vec![];
    for con in cons {
        match row(con).with_context(|| con.name.clone())? {
            Some(row) => rows.push(row),
            None => by_hand.push(conclusion(con)?.0),
        }
    }
    by_hand.dedup();
    for keyword in BY_HAND {
        ensure!(by_hand.contains(keyword), "no production has the keyword {keyword}");
    }
    let mut out = String::from(
        "import Wasm.Text.Operands\n\n/-!\nThe plain instructions of the text format, by their keyword: what follows it, and which instruction it is.\nGenerated from the productions of `Tplaininstr_` in the WebAssembly specification. Do not edit.\n-/\n\nset_option maxRecDepth 8000\nset_option linter.unusedVariables false\n\nnamespace Wasm.Text\n\n",
    );
    // One list of all of them is more than the compiler takes at once.
    let parts: Vec<&[String]> = rows.chunks(100).collect();
    for (i, part) in parts.iter().enumerate() {
        writeln!(out, "private def rows_{i} : List (String × Row) := [\n{}]\n", part.join(",\n"))?;
    }
    let all = (0..parts.len()).map(|i| format!("rows_{i}")).collect::<Vec<_>>().join(" ++ ");
    let words: Vec<String> = words
        .iter()
        .filter(|word| word.starts_with(|c: char| c.is_ascii_lowercase()))
        .map(|word| format!("\"{word}\""))
        .collect();
    let quoted: Vec<String> = by_hand.iter().map(|keyword| format!("\"{keyword}\"")).collect();
    writeln!(
        out,
        "/-- The keywords of plain instructions with their operands. -/\ndef plainRows : List (String × Row) := {all}\n\n/-- The keywords whose operands are read by hand. -/\ndef keywordsByHand : List String := [{}]\n\n/-- Every word that stands in a grammar. -/\ndef keywords : List String := [\n  {}]\n\nend Wasm.Text",
        quoted.join(", "),
        words.chunks(12).map(|line| line.join(", ")).collect::<Vec<_>>().join(",\n  ")
    )?;
    Ok(out)
}
