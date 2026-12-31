//! What the generators have written, by all that they read for it (spec 003 FR8, spec 004 FR10). Every command that looks at the Lean of the project has them write first, for git has
//! none of what they make; that takes six to nine seconds, and nearly always each of them writes what is there. So a generator is left out when its program, its data, its inputs
//! and what stands in its directories are those of the last time that it wrote.
//!
//! What it reads is what its place in `test-knowledge` has, where each generator has to write the same: the pins, the inputs of its `reads`, and `spec-data/` of its own part of
//! the project, without the files that say what somebody has written or read of a text (`is_about_units`), for these change with every sentence that is written. `cargo xtask gen`
//! and a machine that lands (`counts::is_own`) have every generator write, so that nothing that lands rests on this.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use versions::{DEFAULT_SET, Versions};

use crate::programs::Programs;
use crate::repo::Repo;
use crate::tree::Tree;
use crate::{counts, fetch, generate, layout, modules};

/// The record, for each generator the number of what it read and wrote.
const RECORD: &str = "target/gen/written.json";

/// Whether a file of `spec-data/` with this name is about units: what makes each true, who has read that, which sections do not count, and what examples say.
pub fn is_about_units(name: &str) -> bool {
    ["marks.txt", "readings.txt", "scope.txt", "examples.txt"].contains(&name)
}

/// The files that every generator finds its inputs by.
const PINS: [&str; 2] = ["external.toml", "versions.toml"];

/// What is known of the generators of a checkout.
#[derive(Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Remembered(BTreeMap<String, String>);

/// A generator as this module knows it: its package, the directories that it writes and the inputs that it reads.
#[derive(Clone, Copy)]
pub struct Own<'a> {
    pub package: &'a str,
    pub writes: &'a [String],
    pub reads: &'a [String],
}

impl Remembered {
    /// The record of a checkout; an empty one on a machine that lands, where each has to write.
    pub fn at(repo: &Repo) -> Remembered {
        if counts::is_own() { Remembered::default() } else { Remembered::read(repo) }
    }

    fn read(repo: &Repo) -> Remembered {
        let text = std::fs::read_to_string(repo.path(RECORD)).unwrap_or_default();
        serde_json::from_str(&text).unwrap_or_default()
    }

    /// Whether what a generator would write is there already.
    pub fn has(&self, repo: &Repo, tree: &Tree, programs: &Programs, own: Own<'_>) -> Result<bool> {
        let Some(before) = self.0.get(own.package) else { return Ok(false) };
        Ok(number(repo, tree, programs, own)?.is_some_and(|now| now == *before))
    }

    /// Remember what a generator has read and written now.
    pub fn put(&mut self, repo: &Repo, tree: &Tree, programs: &Programs, own: Own<'_>) -> Result<()> {
        match number(repo, tree, programs, own)? {
            Some(now) => drop(self.0.insert(own.package.to_string(), now)),
            None => drop(self.0.remove(own.package)),
        }
        Ok(())
    }

    pub fn keep(&self, repo: &Repo) -> Result<()> {
        let path = repo.path(RECORD);
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        // Another command may keep its own at the same time: each is there whole.
        let part = path.with_extension(format!("{}", std::process::id()));
        std::fs::write(&part, serde_json::to_string_pretty(self)?)
            .with_context(|| format!("writing {}", part.display()))?;
        std::fs::rename(&part, &path).with_context(|| format!("writing {}", path.display()))
    }
}

/// What the generators of a commit write.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Written {
    /// For each the hashes of its modules, by their names.
    pub modules: BTreeMap<String, BTreeMap<String, String>>,
    /// Those that wrote nothing, for their text was not here.
    pub without_text: BTreeSet<String>,
}

/// Where that is kept for commits that this machine has looked at, by their trees, and of how many: the base of a landing is nearly always one of the last.
const OF_COMMITS: &str = "target/gen/commits";
const MOST: usize = 24;

/// What stands in a checkout now.
pub fn written(repo: &Repo) -> Result<Written> {
    let lacking = generate::lacking(repo)?;
    let (without_text, there): (Vec<_>, Vec<_>) =
        generate::packages(&Tree::load(repo)?)?.into_iter().partition(|(package, _)| lacking.has(package));
    let modules = modules::load(repo)?;
    let of = |(package, writes): (String, Vec<String>)| {
        let own = modules.iter().filter(|module| writes.iter().any(|writes| module.path.starts_with(writes)));
        let own = own.map(|module| (module.name.clone(), fetch::sha256(module.text.as_bytes())));
        (package, own.collect())
    };
    let without_text = without_text.into_iter().map(|(package, _)| package).collect();
    Ok(Written { modules: there.into_iter().map(of).collect(), without_text })
}

/// Keep that for the commit that is checked out, when nothing has changed since: right after the generators have written.
pub fn keep_written(repo: &Repo) -> Result<()> {
    if !repo.is_clean()? {
        return Ok(());
    }
    let place = repo.path(OF_COMMITS);
    std::fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
    let path = place.join(format!("{}.json", repo.tree_of("HEAD")?));
    std::fs::write(&path, serde_json::to_string(&written(repo)?)?)
        .with_context(|| format!("writing {}", path.display()))?;
    let mut all = Vec::new();
    for entry in std::fs::read_dir(&place).with_context(|| format!("reading {}", place.display()))? {
        let entry = entry?;
        all.push((entry.metadata()?.modified()?, entry.path()));
    }
    all.sort();
    for (_, old) in all.iter().rev().skip(MOST) {
        std::fs::remove_file(old).with_context(|| format!("removing {}", old.display()))?;
    }
    Ok(())
}

/// What the generators of a commit have written here; none when nobody has looked at it, or when a text has come since that one of them reads.
pub fn written_at(repo: &Repo, commit: &str) -> Result<Option<Written>> {
    let path = repo.path(OF_COMMITS).join(format!("{}.json", repo.tree_of(commit)?));
    let Ok(text) = std::fs::read_to_string(&path) else { return Ok(None) };
    let kept: Written = serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))?;
    let lacking = generate::lacking(repo)?;
    Ok(kept.without_text.iter().all(|package| lacking.has(package)).then_some(kept))
}

/// A number for what a generator reads and for what stands where it writes. None when an input is there without its hash: nobody knows then whether it is the same.
fn number(repo: &Repo, tree: &Tree, programs: &Programs, own: Own<'_>) -> Result<Option<String>> {
    let mut hash = Sha256::new();
    let mut add = |name: &str, content: &[u8]| {
        for part in [name.as_bytes(), content] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    };
    let program = programs.path(own.package);
    add("program", &std::fs::read(&program).with_context(|| format!("reading {}", program.display()))?);
    let text = |path: &str| tree.files.get(path).map(String::as_str).unwrap_or_default();
    PINS.iter().for_each(|path| add(path, text(path).as_bytes()));
    let folders: Vec<&str> = own.writes.iter().map(|writes| layout::part(writes).0).collect();
    for (path, text) in &tree.files {
        let (folder, inside) = layout::part(path);
        let is_data =
            inside.starts_with("spec-data/") && !inside.rsplit('/').next().is_some_and(is_about_units);
        if folders.contains(&folder) && is_data {
            add(path, text.as_bytes());
        }
    }
    let versions = Versions::load(&repo.root)?;
    let pinned = versions.set(DEFAULT_SET)?;
    for (input, about) in versions.inputs().filter(|(name, _)| own.reads.iter().any(|own| own == name)) {
        // An error of an input that has to be there is for the generator to say.
        if pinned.if_there(input).is_err() {
            return Ok(None);
        }
        for version in about.versions.keys() {
            let place = versions.directory(input, version);
            match versions::stamp(&place) {
                Some(stamp) => add(&format!("{input} {version}"), stamp.as_bytes()),
                None if place.is_dir() => return Ok(None),
                None => add(&format!("{input} {version}"), b"not here"),
            }
        }
    }
    for directory in own.writes {
        add_files(&repo.path(directory), directory, &mut add)?;
    }
    Ok(Some(hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()))
}

/// The files below a directory, in the order of their names; one that is not there has none.
fn add_files(directory: &Path, inside: &str, add: &mut dyn FnMut(&str, &[u8])) -> Result<()> {
    if !directory.is_dir() {
        return Ok(());
    }
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut names = entries
        .map(|entry| Ok(entry?.file_name().to_string_lossy().into_owned()))
        .collect::<Result<Vec<String>>>()?;
    names.sort();
    for name in names {
        let (path, inside) = (directory.join(&name), format!("{}/{name}", inside.trim_end_matches('/')));
        if path.is_dir() {
            add_files(&path, &inside, add)?;
        } else {
            add(&inside, &std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 004 FR10: what the generators of a commit have written here is known by its tree, so that a change on top of it is compared without writing that again; of what is in no
    /// commit nothing is kept, and neither does it count when a text has come since that one of the generators had not.
    #[test]
    fn what_a_commit_has_written_is_kept() {
        let scratch = Scratch::new("written-at");
        let repo = &scratch.0;
        let own = "lean/Node/Gen";
        std::fs::create_dir_all(repo.path(own)).unwrap();
        let first =
            scratch.commit(&[(".gitignore", Some("target/\nlean/Node/Gen/")), ("a", Some("1"))], "One");
        std::fs::write(repo.path(own).join("A.lean"), "def a := 1").unwrap();
        assert_eq!(written_at(repo, &first).unwrap(), None);
        // Not everything is in the commit.
        std::fs::write(repo.path("b"), "").unwrap();
        keep_written(repo).unwrap();
        assert_eq!(written_at(repo, &first).unwrap(), None);
        std::fs::remove_file(repo.path("b")).unwrap();
        keep_written(repo).unwrap();
        let kept = written_at(repo, &first).unwrap().unwrap();
        assert_eq!(kept.modules["node-source"]["Node.Gen.A"], fetch::sha256(b"def a := 1"));
        assert!(kept.modules["notation"].is_empty() && kept.without_text.is_empty());
        // Another commit with the same files has the same tree, and one with other files another one.
        let same = scratch.commit(&[], "Two");
        assert_eq!(written_at(repo, &same).unwrap(), Some(kept.clone()));
        let other = scratch.commit(&[("a", Some("2"))], "Three");
        assert_eq!(written_at(repo, &other).unwrap(), None);
        // One of them had no text then, and it is here now.
        let path = repo.path(OF_COMMITS).join(format!("{}.json", repo.tree_of(&first).unwrap()));
        let without = Written { without_text: ["pdf-tables".to_string()].into(), ..kept };
        std::fs::write(&path, serde_json::to_string(&without).unwrap()).unwrap();
        assert_eq!(written_at(repo, &first).unwrap(), None);
    }

    /// spec 003 FR8: a generator is left out only while its program, its data, its inputs and all that it wrote are what they were; and what somebody marks in a text
    /// makes nobody write.
    #[test]
    fn who_has_written_the_same_is_left_out() {
        let scratch = Scratch::new("remembered");
        let repo = &scratch.0;
        let write = |path: &str, text: &str| {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        for (path, text) in [
            ("external.toml", ""),
            ("versions.toml", "[latest]\n"),
            ("spec-data/a/1/table.txt", "1"),
            ("spec-data/a/1/marks.txt", "1 reader"),
            ("subprojects/b/spec-data/b.txt", "b"),
            ("lean/A/Gen/One.lean", "def one := 1"),
            ("target/release/a-gen", "program"),
        ] {
            write(path, text);
        }
        let (writes, reads) = (["lean/A/Gen/".to_string()], []);
        let own = Own { package: "a-gen", writes: &writes, reads: &reads };
        let programs = Programs::as_they_are(repo);
        let has = |all: &Remembered| all.has(repo, &Tree::load(repo).unwrap(), &programs, own).unwrap();
        let mut all = Remembered::default();
        assert!(!has(&all));
        all.put(repo, &Tree::load(repo).unwrap(), &programs, own).unwrap();
        all.keep(repo).unwrap();
        let all = Remembered::read(repo);
        assert!(has(&all));
        for (path, before, now, is_same) in [
            ("spec-data/a/1/marks.txt", "1 reader", "1 head", true),
            ("spec-data/a/1/readings.txt", "", "1 00ff b", true),
            ("subprojects/b/spec-data/b.txt", "b", "c", true),
            ("spec-data/a/1/table.txt", "1", "2", false),
            ("external.toml", "", "# another", false),
            ("target/release/a-gen", "program", "programs", false),
            ("lean/A/Gen/One.lean", "def one := 1", "def one := 2", false),
        ] {
            write(path, now);
            assert_eq!(has(&all), is_same, "{path}");
            write(path, before);
        }
        write("lean/A/Gen/Two.lean", "def two := 2");
        assert!(!has(&all));
        std::fs::remove_file(repo.path("lean/A/Gen/Two.lean")).unwrap();
        assert!(has(&all));
        std::fs::remove_file(repo.path("lean/A/Gen/One.lean")).unwrap();
        assert!(!has(&all));
    }
}
