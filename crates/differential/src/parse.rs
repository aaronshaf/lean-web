//! Programs that are only parsed (spec 015 FR7): the semantics and each engine say whether they take them for one.
//!
//! They come from three places: the files of test262, the same files with a few tokens changed, and texts that are
//! written from the productions of the standard's grammar. A changed file is a program that is wrong in one place, and
//! that is where parsers differ.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Metadata, Mode, Skips, modes, tests};
use numbers::Random;

use crate::productions::{Productions, below};
use crate::tokens::{TOKENS, tokens};

/// Where they come from.
pub struct Programs {
    /// The files of test262, each in the modes in which it runs.
    runs: Vec<(PathBuf, &'static str)>,
    /// Those that are about the language, and not about its library: their syntax is what they test.
    language: Vec<usize>,
    productions: Productions,
}

/// Of so many seeds, one is a file as it is and the next ones are changed files. The others are written.
const TURNS: u64 = 8;
const CHANGED: u64 = 3;

impl Programs {
    /// From a test262, but for what the suite leaves out by this list, and the transcription of an edition. A test of what
    /// came after the edition has syntax that only engines know.
    pub fn load(suite: &Path, skips: &Path, edition: &Path) -> Result<Programs> {
        let read = |path: &Path| -> Result<String> {
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
        };
        let skips = Skips::read(&read(skips)?, &read(&suite.join("features.txt"))?)?;
        let name = edition.file_name().and_then(|name| name.to_str()).context("an edition is a directory")?;
        let mut runs = Vec::new();
        let mut language = Vec::new();
        for test in tests(suite, "")? {
            let path = suite.join("test").join(&test);
            let metadata = Metadata::read(&read(&path)?).with_context(|| test.clone())?;
            if skips.reason(&test, &metadata, name).with_context(|| test.clone())?.is_some() {
                continue;
            }
            for mode in modes(&metadata) {
                let mode = if mode == Mode::Raw { Mode::NonStrict } else { mode };
                if test.starts_with("language/") || test.starts_with("annexB/language/") {
                    language.push(runs.len());
                }
                runs.push((path.clone(), mode.name()));
            }
        }
        ensure!(!language.is_empty(), "{} has no tests of the language", suite.display());
        Ok(Programs { runs, language, productions: Productions::load(edition)? })
    }

    /// The program of a seed, and its mode.
    pub fn program(&self, seed: u64) -> Result<(String, &'static str)> {
        let mut random = Random(seed);
        let file = |(path, mode): &(PathBuf, &'static str)| -> Result<(String, &'static str)> {
            Ok((std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?, *mode))
        };
        match seed % TURNS {
            0 => {
                let (text, mode) = file(&self.runs[usize::try_from(seed / TURNS % self.runs.len() as u64)?])?;
                Ok((text, mode))
            }
            1..=CHANGED => {
                let (text, mode) = file(&self.runs[self.language[below(&mut random, self.language.len())]])?;
                // What it says about itself is a comment, and takes longer to parse than the rest.
                let text = match text.split_once("---*/\n") {
                    Some((_, rest)) => rest,
                    None => &text,
                };
                let mut tokens = tokens(text);
                for _ in 0..=below(&mut random, 3) {
                    change(&mut tokens, &mut random);
                }
                Ok((tokens.concat(), mode))
            }
            _ => {
                let (goal, mode) = [
                    ("Script", "non-strict"),
                    ("Script", "non-strict"),
                    ("Script", "strict"),
                    ("Module", "module"),
                ][below(&mut random, 4)];
                let size = 1 + below(&mut random, 14);
                let mut tokens =
                    spaced(self.productions.text(goal, size, &mut random), &self.productions, &mut random);
                if below(&mut random, 4) == 0 {
                    change(&mut tokens, &mut random);
                }
                Ok((tokens.concat(), mode))
            }
        }
    }
}

/// Tokens written one after the other, each with what separates it from the next.
fn spaced(tokens: Vec<String>, productions: &Productions, random: &mut Random) -> Vec<String> {
    // As close as they can be, in lines, or as people write.
    let style = below(random, 5);
    let is_word =
        |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || matches!(c, '_' | '$' | '\\' | '#'));
    let mut out = Vec::new();
    let mut tokens = tokens.into_iter().peekable();
    while let Some(token) = tokens.next() {
        let next = tokens.peek().and_then(|next| next.chars().next());
        let is_needed = is_word(token.chars().last()) && is_word(next);
        let is_left_out = token == ";" && below(random, 6) == 0;
        if !is_left_out {
            out.push(token);
        }
        if next.is_none() {
            break;
        }
        out.push(match (style, below(random, 60)) {
            (_, 0) => productions.comment(random),
            (0, _) if !is_needed => continue,
            (1, 1..20) | (_, 1..4) => "\n".to_string(),
            _ => " ".to_string(),
        });
    }
    out
}

/// Change one token.
fn change(tokens: &mut Vec<String>, random: &mut Random) {
    let places: Vec<usize> = (0..tokens.len()).filter(|i| !tokens[*i].trim().is_empty()).collect();
    let new = TOKENS[below(random, TOKENS.len())];
    let Some(at) = places.get(below(random, places.len())).copied() else {
        tokens.push(new.to_string());
        return;
    };
    match below(random, 6) {
        0 => drop(tokens.remove(at)),
        1 => tokens.insert(at, format!("{} ", tokens[at])),
        2 => {
            let other = places[below(random, places.len())];
            tokens.swap(at, other);
        }
        // Between two words there has to be something.
        3 => tokens.insert(at, format!(" {new} ")),
        4 => {
            // What is between two tokens.
            let breaks: Vec<usize> = (0..tokens.len()).filter(|i| tokens[*i].trim().is_empty()).collect();
            match breaks.get(below(random, breaks.len())) {
                Some(at) if tokens[*at].contains('\n') => tokens[*at] = " ".to_string(),
                Some(at) => tokens[*at] = "\n".to_string(),
                None => tokens.insert(at, "\n".to_string()),
            }
        }
        _ => tokens[at] = new.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR7: a changed text differs from the text most of the time, and the same seed changes it the same way.
    #[test]
    fn changes_depend_on_the_seed_only() {
        let text = "let a = b;\nfor (const c of a) { c.d(); }\n";
        let changed = |seed| {
            let mut tokens = tokens(text);
            change(&mut tokens, &mut Random(seed));
            tokens.concat()
        };
        let all: Vec<String> = (0..200).map(changed).collect();
        assert_eq!(all, (0..200).map(changed).collect::<Vec<_>>());
        assert!(all.iter().filter(|other| **other != text).count() > 180);
        // An empty text gets a token.
        let mut none = Vec::new();
        change(&mut none, &mut Random(1));
        assert_eq!(none.len(), 1);
    }
}
