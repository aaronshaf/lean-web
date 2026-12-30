//! The phrasebook as a file: its parts, each with lines of Lean and lines of words.
//!
//! What stands in `spec-data/wgsl/<version>/phrasebook.txt` is explained at its top.

use anyhow::{Context as _, Result, ensure};

/// A line at the margin, with the lines below it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// `.oneOf {x} {t}`.
    pub meaning: String,
    /// What means it, each with the number of its line.
    pub words: Vec<(usize, String)>,
}

/// A part: `[premise]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    /// `premise`, `table rules : Rule`.
    pub name: String,
    pub line: usize,
    /// The comment right above it.
    pub about: String,
    pub entries: Vec<Entry>,
}

pub fn read(text: &str) -> Result<Vec<Part>> {
    let mut out: Vec<Part> = Vec::new();
    let mut about: Vec<&str> = Vec::new();
    for (at, line) in text.lines().enumerate() {
        let whole = || format!("line {} of the phrasebook", at + 1);
        if let Some(comment) = line.strip_prefix('#') {
            about.push(comment.trim());
            continue;
        }
        let above = std::mem::take(&mut about).join(" ");
        if line.trim().is_empty() {
            continue;
        }
        if let Some(name) = line.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
            // A meaning can be a list: `[.concrete, .scalar]`. The name of a part is not one.
            if !name.contains(['.', '{', '[']) && !name.is_empty() {
                out.push(Part { name: name.to_string(), line: at + 1, about: above, entries: vec![] });
                continue;
            }
        }
        let part =
            out.last_mut().with_context(|| format!("{}: nothing is before the first `[…]`", whole()))?;
        match line.strip_prefix("  ") {
            None => part.entries.push(Entry { meaning: line.to_string(), words: vec![] }),
            Some(words) => {
                let entry = part.entries.last_mut();
                let entry = entry.with_context(|| format!("{}: words without a meaning", whole()))?;
                ensure!(words.trim() == words, "{}: a space too many", whole());
                entry.words.push((at + 1, words.to_string()));
            }
        }
    }
    for part in &out {
        let empty = part.entries.iter().find(|entry| entry.words.is_empty());
        ensure!(empty.is_none(), "`[{}]`: nothing means `{}`", part.name, empty.map_or("", |e| &e.meaning));
        ensure!(!part.entries.is_empty(), "`[{}]` is empty", part.name);
        let is_twice = out.iter().filter(|other| other.name == part.name).count() > 1;
        ensure!(!is_twice, "`[{}]` is there twice", part.name);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR3: the phrasebook has parts, with meanings and their words.
    #[test]
    fn a_phrasebook_has_parts() {
        let all =
            read("# Of the file.\n\n# What.\n[a]\n.x\n  y\n  z\n\n[.w]\n  w\n[table b : B]\n{0}\n  A: a\n")
                .unwrap();
        let names: Vec<_> =
            all.iter().map(|part| (part.name.as_str(), part.line, part.about.as_str())).collect();
        assert_eq!(names, [("a", 4, "What."), ("table b : B", 11, "")]);
        assert_eq!(all[0].entries[0].words, [(6, "y".to_string()), (7, "z".to_string())]);
        assert_eq!(all[0].entries[1].meaning, "[.w]");
    }

    /// spec 067 FR3: what is not in its place is refused.
    #[test]
    fn a_phrasebook_out_of_order_is_refused() {
        for text in [
            "  x\n",
            ".x\n",
            "[a]\n  x\n",
            "[a]\n.x\n",
            "[a]\n",
            "[a]\n.x\n  x\n[a]\n.y\n  y\n",
            "[a]\n.x\n   x\n",
        ] {
            assert!(read(text).is_err(), "{text}");
        }
    }
}
