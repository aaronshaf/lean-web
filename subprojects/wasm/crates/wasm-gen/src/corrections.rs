//! Corrections of the source: places that do not say what they mean (spec 016 FR1, spec 002 FR1).
//!
//! The reader is held to the official tool on the source as it is written. The generated Lean is from the source with these
//! changes. Each has a name, a page in `docs/spec-issues/`, and an entry in `DIFFERENCES.md`:
//!
//! ```text
//! correction identifiers-are-names
//!   in 6.1-text.values.spectec
//!     grammar Tsign : int =
//!   becomes
//!     var id : name
//!
//!     grammar Tsign : int =
//! ```
//!
//! What a correction quotes has to be in the file exactly once, or as often as it says (`in <file>, 3 times`), so one that no longer
//! fits a new version stops the generator. A correction can have several places, each with its `in` and `becomes`.
//!
//! `proposals.txt` has the same form. It says what the proposals change that are in one language with the core (spec 016 FR4), and is
//! applied after the corrections. A version of the source that no proposal of ours is for has no such file.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};

const PROPOSALS: &str = "proposals.txt";

/// The files with changes of the source in this directory, in the order in which they are made.
pub fn files(data: &Path) -> Vec<PathBuf> {
    let proposals = data.join(PROPOSALS);
    let is_there = proposals.exists();
    std::iter::once(data.join("corrections.txt")).chain(is_there.then_some(proposals)).collect()
}

/// The changes of the source in this directory: the corrections, and then what the proposals change.
pub fn read(data: &Path) -> Result<Vec<Correction>> {
    let mut out = Vec::new();
    for path in files(data) {
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let own = parse(&text).with_context(|| format!("in {}", path.display()))?;
        for correction in &own {
            let is_right = correction.is_of_a_proposal() == path.ends_with(PROPOSALS);
            ensure!(is_right, "{}: only a change of a proposal is called `proposal-…`", correction.name);
        }
        out.extend(own);
    }
    Ok(out)
}

#[derive(Debug, PartialEq, Eq)]
pub struct Correction {
    pub name: String,
    pub places: Vec<Place>,
}

impl Correction {
    /// Whether it brings a part of a proposal into the source. By its name, so that who has the changes knows whether the source has the proposals.
    pub fn is_of_a_proposal(&self) -> bool {
        self.name.starts_with("proposal-")
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Place {
    /// The name of the file, without its directory.
    pub file: String,
    /// How often the file has it.
    pub times: usize,
    pub written: String,
    pub becomes: String,
}

/// The corrections in a text. Lines that start with `#` say something to the reader.
pub fn parse(text: &str) -> Result<Vec<Correction>> {
    let mut out: Vec<Correction> = Vec::new();
    // Whether the lines that follow are what is written or what it becomes.
    let mut is_after = false;
    for (i, line) in text.lines().enumerate() {
        let at = || format!("line {}", i + 1);
        if line.starts_with('#') {
            continue;
        }
        if let Some(name) = line.strip_prefix("correction ") {
            ensure!(out.iter().all(|c| c.name != name), "{}: a second correction {name}", at());
            out.push(Correction { name: name.to_string(), places: vec![] });
            continue;
        }
        let Some(correction) = out.last_mut() else {
            ensure!(line.trim().is_empty(), "{}: before the first correction", at());
            continue;
        };
        if let Some(file) = line.strip_prefix("  in ") {
            let (file, times) = match file.strip_suffix(" times").and_then(|rest| rest.rsplit_once(", ")) {
                Some((file, times)) => (file, times.parse().with_context(at)?),
                None => (file, 1),
            };
            let (written, becomes) = (String::new(), String::new());
            let place = Place { file: file.to_string(), times, written, becomes };
            correction.places.push(place);
            is_after = false;
        } else if line == "  becomes" {
            ensure!(!is_after && !correction.places.is_empty(), "{}: becomes of nothing", at());
            is_after = true;
        } else if line.is_empty() || line.starts_with("    ") {
            let text = line.strip_prefix("    ").unwrap_or_default();
            match correction.places.last_mut() {
                Some(place) if is_after => place.becomes += &format!("{text}\n"),
                Some(place) => place.written += &format!("{text}\n"),
                None => ensure!(line.is_empty(), "{}: in no file", at()),
            }
        } else {
            bail!("{}: neither `in`, `becomes` nor a line of the source", at());
        }
    }
    for correction in &mut out {
        ensure!(!correction.places.is_empty(), "{} corrects nothing", correction.name);
        for place in &mut correction.places {
            // A blank line at the end only separates.
            for text in [&mut place.written, &mut place.becomes] {
                text.truncate(text.trim_end_matches('\n').len());
                *text += "\n";
            }
            ensure!(!place.written.trim().is_empty(), "{}: nothing is quoted", correction.name);
            ensure!(place.written != place.becomes, "{}: it changes nothing", correction.name);
        }
    }
    Ok(out)
}

/// Make the changes in the files, each a name and its text.
pub fn apply(texts: &mut [(String, String)], corrections: &[Correction]) -> Result<()> {
    for Correction { name, places } in corrections {
        for Place { file, times, written, becomes } in places {
            let is_it = |path: &str| path.rsplit('/').next() == Some(file);
            let (_, text) = texts
                .iter_mut()
                .find(|(path, _)| is_it(path))
                .with_context(|| format!("{name}: no file {file}"))?;
            // Whole lines, so that a part of one is no place.
            let lines = format!("\n{text}");
            let quoted = format!("\n{written}");
            let count = lines.matches(&quoted).count();
            ensure!(count == *times, "{name}: what it quotes is {count} times in {file}, and not {times}");
            *text = lines.replace(&quoted, &format!("\n{becomes}"))[1..].to_string();
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "# About them.\ncorrection a\n  in x.spectec\n    one\n      two\n  becomes\n    three\n\n    four\n\ncorrection b\n  in x.spectec\n    five\n  becomes\n    six\n";

    fn corrected(source: &str) -> Result<String> {
        let mut texts = vec![("d/x.spectec".to_string(), source.to_string())];
        apply(&mut texts, &parse(TEXT)?)?;
        Ok(texts.remove(0).1)
    }

    /// spec 016 FR1, spec 010 FR7, spec 002 FR1: every correction in the repository has a page that explains it, with its row in the list
    /// of pages, an entry in DIFFERENCES.md that leads there, and a theorem about what it changes; and there is no entry for another.
    #[test]
    fn corrections_have_a_page_and_an_entry() {
        let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let read = |path: &str| {
            std::fs::read_to_string(project.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
        };
        let (list, theorems) =
            (read("../../docs/spec-issues/README.md"), read("lean/Wasm/Test/Corrections.lean"));
        let differences = read("../../DIFFERENCES.md");
        let section = differences.split("\n## ").find(|s| s.starts_with("WebAssembly\n")).expect("a section");
        let mut entries: Vec<&str> = section
            .split("(docs/spec-issues/")
            .skip(1)
            .filter_map(|s| s.split_once(".md)"))
            .map(|s| s.0)
            .collect();
        let mut names = Vec::new();
        for version in std::fs::read_dir(project.join("spec-data/wasm")).expect("there are versions") {
            let path = version.expect("the entry reads").path().join("corrections.txt");
            let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            names.extend(parse(&text).expect("the corrections read").into_iter().map(|c| c.name));
        }
        for name in &names {
            assert!(project.join(format!("../../docs/spec-issues/{name}.md")).is_file(), "no page {name}");
            assert!(list.contains(&format!("\n| [{name}]({name}.md) | ")), "no row for {name}");
            assert!(theorems.contains(&format!("(`{name}`)")), "no theorem names {name}");
        }
        // The generator does this one itself: it is about the form that the official tool prints (`LARGER` in `lean/hand.rs`).
        let of_the_form = "wasm-conversions-in-sums";
        assert!(project.join(format!("../../docs/spec-issues/{of_the_form}.md")).is_file());
        assert!(read("lean/Wasm/Test/Conversions.lean").contains(&format!("(`{of_the_form}`)")));
        assert!(list.contains(&format!("\n| [{of_the_form}]({of_the_form}.md) | ")));
        names.push(of_the_form.to_string());
        names.sort();
        names.dedup();
        entries.sort_unstable();
        assert!(!names.is_empty());
        assert_eq!(entries, names);
    }

    /// spec 016 FR1: a correction changes the lines that it quotes, and nothing else.
    #[test]
    fn corrections_change_what_they_quote() {
        assert_eq!(corrected("zero\none\n  two\nfive\n").unwrap(), "zero\nthree\n\nfour\nsix\n");
    }

    /// spec 016 FR1, FR4: the proposals come after the corrections, and a version without them has the corrections alone. These have to be there. Each file has changes of its
    /// own kind, by their names.
    #[test]
    fn a_version_can_have_no_proposals() {
        let data = std::env::temp_dir().join(format!("wasm-gen-changes-{}", std::process::id()));
        std::fs::create_dir_all(&data).unwrap();
        let write = |file: &str, name: &str| {
            let text = format!("correction {name}\n  in x\n    one\n  becomes\n    two\n");
            std::fs::write(data.join(file), text).unwrap();
        };
        let names = || -> Result<Vec<String>> { Ok(read(&data)?.into_iter().map(|c| c.name).collect()) };
        assert!(names().is_err());
        write("corrections.txt", "a");
        assert_eq!(names().unwrap(), ["a"]);
        write(PROPOSALS, "proposal-b");
        assert_eq!(names().unwrap(), ["a", "proposal-b"]);
        write(PROPOSALS, "b");
        assert!(names().is_err());
        write("corrections.txt", "proposal-a");
        std::fs::remove_file(data.join(PROPOSALS)).unwrap();
        assert!(names().is_err());
        std::fs::remove_dir_all(&data).unwrap();
    }

    /// spec 016 FR1: a correction stops the generator when the source does not have what it quotes, or has it twice.
    #[test]
    fn corrections_that_do_not_fit_are_refused() {
        for (source, why) in [
            ("one\nfive\n", "a: what it quotes is 0 times"),
            ("one\n  two\nfive\none\n  two\n", "a: what it quotes is 2 times"),
            ("one\n  two\nfive and more\n", "b: what it quotes is 0 times"),
        ] {
            let error = corrected(source).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
        assert!(parse("correction a\n").is_err());
        assert!(parse("correction a\n  in x\n    one\n  becomes\n    one\n").is_err());
        assert!(parse("correction a\n  in x\n    one\n  becomes\n    two\ncorrection a\n").is_err());
    }
}
