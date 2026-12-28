//! The comparison with the official tool. Its repository has what the tool prints for the source, as the
//! expected output of its own tests; what we read has to print the same, byte for byte.
//!
//! What this cannot see:
//!
//! - **What is not printed:** the number type of an operator, the type of an expression (only its name shows, and
//!   only for cases, their contents, fields and paths), whether a value is checked, the quantifiers of a case or a
//!   field without premises, hints, the size of a symbol (`||BX||`, printed as 0) and the equations of grammars.
//! - **What the source never uses:** about two thirds of the evaluator (`eval.rs`), much of the arithmetic
//!   (`num.rs`), and `+-` (`lower.rs`). They are held to the official tool by reading, and by the tests of the crate.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result};
use spectec::print::Printer;
use spectec::source::Files;

use crate::source::Source;

/// The expected outputs of the tests of the tool's front end.
const EXPECTED: &str = "spectec/test-frontend/TEST.md";

/// The directory that the tool was run in, as it names the files.
const FROM: &str = "../../../../";

/// Whether the internal form of the source is the official one.
pub fn check(source: &Source, directory: &Path) -> Result<bool> {
    let text = fs::read_to_string(directory.join(EXPECTED)).with_context(|| format!("reading {EXPECTED}"))?;
    let theirs = internal_form(&text).with_context(|| format!("no internal form in {EXPECTED}"))?;
    let files = Files(source.files.0.iter().map(|name| format!("{FROM}{name}")).collect());
    let ours = Printer { files: &files }.script(&source.defs);
    match difference(&ours, theirs) {
        None => {
            println!("the internal form is the official tool's: {} lines", ours.lines().count());
            Ok(true)
        }
        Some((line, ours, theirs)) => {
            println!("the internal form differs from the official tool's in line {line}:");
            println!("  ours:   {ours}");
            println!("  theirs: {theirs}");
            Ok(false)
        }
    }
}

/// What the tool prints between saying that it elaborates and that it validates.
fn internal_form(text: &str) -> Option<&str> {
    let (_, text) = text.split_once("\n== Elaboration...\n")?;
    Some(text.split_once("\n== IL Validation...\n")?.0)
}

/// The first line that differs, and the line in each.
fn difference<'a>(ours: &'a str, theirs: &'a str) -> Option<(usize, &'a str, &'a str)> {
    if ours == theirs {
        return None;
    }
    let (mut a, mut b) = (ours.split('\n'), theirs.split('\n'));
    for line in 1.. {
        let end = "(the end)";
        match (a.next(), b.next()) {
            (x, y) if x != y => return Some((line, x.unwrap_or(end), y.unwrap_or(end))),
            _ => {}
        }
    }
    unreachable!("a difference in no line")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR1: a line that differs, is missing or is one too many is found, and so is the part of the
    /// expected output to compare with.
    #[test]
    fn differences_are_found() {
        assert_eq!(difference("a\nb\n", "a\nb\n"), None);
        assert_eq!(difference("a\nb\n", "a\nc\n"), Some((2, "b", "c")));
        assert_eq!(difference("a\n", "a"), Some((2, "", "(the end)")));
        assert_eq!(difference("a", "a\nb"), Some((2, "(the end)", "b")));
        let text = "$ x\n== Parsing...\n== Elaboration...\n\n;; a\nb\n\n== IL Validation...\n== Complete.\n";
        assert_eq!(internal_form(text), Some("\n;; a\nb\n"));
        assert_eq!(internal_form("== Elaboration...\n"), None);
    }
}
