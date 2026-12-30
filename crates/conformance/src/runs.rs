//! From test262 files to runs: which files are tests, how often and how each one runs, and which are
//! not run and why (spec 004 FR1, FR16).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::expectations::{Cause, NO_EDITION, is_in};
use crate::metadata::{Flag, Metadata};

/// How a run executes its test.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Mode {
    NonStrict,
    Strict,
    Module,
    /// As a non-strict script, without the harness.
    Raw,
    /// The one way of a case that has no modes: those of the sub-projects' suites.
    Only,
}

impl Mode {
    pub const ALL: [Mode; 4] = [Mode::NonStrict, Mode::Strict, Mode::Module, Mode::Raw];

    pub fn name(self) -> &'static str {
        match self {
            Mode::NonStrict => "non-strict",
            Mode::Strict => "strict",
            Mode::Module => "module",
            Mode::Raw => "raw",
            Mode::Only => "only",
        }
    }
}

/// The runs a test asks for: strict and non-strict, unless its flags say otherwise.
pub fn modes(metadata: &Metadata) -> Vec<Mode> {
    // Before `raw`: a module can be one that nothing is added to, which `preludes` sees to.
    if metadata.has(Flag::Module) {
        vec![Mode::Module]
    } else if metadata.has(Flag::Raw) {
        vec![Mode::Raw]
    } else if metadata.has(Flag::OnlyStrict) {
        vec![Mode::Strict]
    } else if metadata.has(Flag::NoStrict) {
        vec![Mode::NonStrict]
    } else {
        vec![Mode::NonStrict, Mode::Strict]
    }
}

/// The files of `harness/` that run before a test, in order.
pub fn preludes(metadata: &Metadata) -> Vec<&str> {
    if metadata.has(Flag::Raw) {
        return Vec::new();
    }
    let mut files = vec!["assert.js", "sta.js"];
    if metadata.has(Flag::Async) {
        files.push("doneprintHandle.js");
    }
    files.extend(metadata.includes.iter().map(String::as_str));
    files
}

/// The tests under `test/<slice>`, a directory or one file, sorted, as paths from `test/`. Files
/// named `_FIXTURE` belong to tests and are not tests themselves.
pub fn tests(suite: &Path, slice: &str) -> Result<Vec<String>> {
    let root = suite.join("test");
    let start = root.join(slice);
    ensure!(start.exists(), "test262 has no `test/{slice}`");
    let mut found = Vec::new();
    let mut open = vec![start];
    while let Some(path) = open.pop() {
        if path.is_dir() {
            for entry in std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))? {
                open.push(entry?.path());
            }
            continue;
        }
        let name = path.strip_prefix(&root)?.to_str().context("a test's path is not UTF-8")?;
        if name.ends_with(".js") && !name.contains("_FIXTURE") {
            found.push(name.replace('\\', "/"));
        }
    }
    found.sort();
    Ok(found)
}

/// What is not run, and why: the committed skip list, and test262's own list of features.
#[derive(Clone, Debug)]
pub struct Skips {
    directories: BTreeMap<String, String>,
    /// The first edition that has a feature, for the features newer than some edition we keep.
    editions: BTreeMap<String, String>,
    /// Features that are in no edition, although test262 does not say that they are proposed.
    foreign: BTreeMap<String, String>,
    /// Features that are in no published edition.
    proposals: BTreeSet<String>,
    /// Every feature test262 knows.
    known: BTreeSet<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SkipList {
    directories: BTreeMap<String, String>,
    features: BTreeMap<String, String>,
    editions: BTreeMap<String, Vec<String>>,
    /// The proposals that we have, each with the input that is its text.
    proposals: BTreeMap<String, String>,
}

impl Skips {
    /// `list` is `tests/expectations/test262/skip.toml`, `features` is test262's `features.txt`.
    pub fn read(list: &str, features: &str) -> Result<Skips> {
        let list: SkipList = toml::from_str(list).context("reading the skip list")?;
        let mut skips = Skips {
            directories: list.directories,
            editions: BTreeMap::new(),
            foreign: list.features,
            proposals: BTreeSet::new(),
            known: BTreeSet::new(),
        };
        let mut section = "";
        for line in features.lines() {
            if let Some(title) = line.strip_prefix("## ") {
                // A comment inside a section starts with `##` too, in lower case.
                section = if title.starts_with(char::is_uppercase) { title.trim() } else { section };
                continue;
            }
            let name = line.split('#').next().unwrap_or_default().trim();
            if name.is_empty() {
                continue;
            }
            skips.known.insert(name.to_string());
            match section {
                "Proposed language features" => drop(skips.proposals.insert(name.to_string())),
                "Standard language features" | "Test-Harness Features" => {}
                other => bail!("features.txt has an unknown section `{other}`"),
            }
        }
        for (edition, features) in list.editions {
            skips.editions.extend(features.into_iter().map(|feature| (feature, edition.clone())));
        }
        for feature in skips.editions.keys().chain(skips.foreign.keys()) {
            ensure!(skips.known.contains(feature), "the skip list names `{feature}`, which test262 does not");
        }
        for feature in list.proposals.keys() {
            ensure!(
                skips.proposals.remove(feature),
                "test262 does not list `{feature}` as a proposal any more"
            );
        }
        Ok(skips)
    }

    /// Why a test is not run for where it is: in a directory on the list, or by its own name there.
    pub fn directory(&self, test: &str) -> Option<&str> {
        self.directories.iter().find(|(place, _)| is_in(test, place)).map(|(_, why)| why.as_str())
    }

    /// The places on the list that none of these tests is in.
    pub fn without_a_test(&self, tests: &[String]) -> Vec<&str> {
        let is_empty = |place: &&String| !tests.iter().any(|test| is_in(test, place));
        self.directories.keys().filter(is_empty).map(String::as_str).collect()
    }

    /// Why a test is not run with this edition of ECMA-262, if it is not: for good where no edition has what it is
    /// about. This is the one place where editions are compared; their names sort by year.
    pub fn reason(&self, test: &str, metadata: &Metadata, edition: &str) -> Result<Option<Cause>> {
        if let Some(why) = self.directory(test) {
            return Ok(Some(Cause::left_out(why, None)));
        }
        for feature in &metadata.features {
            ensure!(self.known.contains(feature), "unknown feature `{feature}`");
            if self.proposals.contains(feature) {
                return Ok(Some(Cause::left_out(format!("{feature} is a proposal"), Some(NO_EDITION))));
            }
            if let Some(why) = self.foreign.get(feature) {
                return Ok(Some(Cause::left_out(why, Some(NO_EDITION))));
            }
            if let Some(first) = self.editions.get(feature).filter(|first| first.as_str() > edition) {
                return Ok(Some(Cause::left_out(format!("{feature} is in {first}"), None)));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn metadata(yaml: &str) -> Metadata {
        Metadata::read(&format!("/*---\n{yaml}\n---*/")).unwrap()
    }

    /// spec 004 FR1: strict, module, async and raw tests run as INTERPRETING.md says.
    #[test]
    fn test262_runner_handles_flags() {
        let harness = ["assert.js", "sta.js"];
        for (yaml, expected_modes, more) in [
            ("description: x", vec![Mode::NonStrict, Mode::Strict], vec![]),
            ("flags: [onlyStrict]", vec![Mode::Strict], vec![]),
            ("flags: [noStrict, generated]", vec![Mode::NonStrict], vec![]),
            ("flags: [module]", vec![Mode::Module], vec![]),
            ("flags: [module, async]", vec![Mode::Module], vec!["doneprintHandle.js"]),
            (
                "includes: [b.js, a.js]\nflags: [async]",
                vec![Mode::NonStrict, Mode::Strict],
                vec!["doneprintHandle.js", "b.js", "a.js"],
            ),
        ] {
            let m = metadata(yaml);
            assert_eq!(modes(&m), expected_modes, "for `{yaml}`");
            assert_eq!(preludes(&m), [&harness[..], &more].concat(), "for `{yaml}`");
        }
        let raw = metadata("flags: [raw]\nnegative:\n  phase: parse\n  type: SyntaxError");
        assert_eq!((modes(&raw), preludes(&raw)), (vec![Mode::Raw], vec![]));
    }

    const FEATURES: &str = "## Proposed language features\n#\n# text\n\n# A\n## a note\ndecorators\nIntl.Era-monthcode\n\
        ## Standard language features\niterator-chunking\nlet  # a comment\n## Test-Harness Features\nIsHTMLDDA\n";
    const LIST: &str = "[directories]\nintl402 = \"no ECMA-402\"\n\"harness/one.js\" = \"no harness\"\n[features]\n\
        IsHTMLDDA = \"only browsers have it\"\n\
        [editions]\nes2027 = [\"iterator-chunking\"]\n[proposals]\n\"Intl.Era-monthcode\" = \"tc39-intl-era-monthcode\"\n";

    /// spec 004 FR1: a test with the flags `module` and `raw` is a module without the harness. One of
    /// test262's two expects an error of the resolution phase, which only a module has.
    #[test]
    fn raw_modules_are_modules() {
        let both = metadata("flags: [module, raw]\nnegative:\n  phase: resolution\n  type: SyntaxError");
        assert_eq!((modes(&both), preludes(&both)), (vec![Mode::Module], vec![]));
    }

    /// spec 004 FR16: tests of features after the version set's edition are not run, by test262's
    /// own metadata; the same tests run with an edition that has them.
    #[test]
    fn test262_features_skipped_by_edition() {
        let skips = Skips::read(LIST, FEATURES).unwrap();
        let reason = |test: &str, yaml: &str, edition: &str| {
            let cause = skips.reason(test, &metadata(yaml), edition).unwrap();
            cause.map(|cause| cause.to_string())
        };
        assert_eq!(reason("a.js", "features: [let]", "es2026"), None);
        assert_eq!(
            reason("a.js", "features: [let, iterator-chunking]", "es2026").unwrap(),
            "skip: iterator-chunking is in es2027"
        );
        assert_eq!(reason("a.js", "features: [iterator-chunking]", "es2027"), None);
        // A proposal that we have is run, with every edition.
        assert_eq!(reason("a.js", "features: [let, Intl.Era-monthcode]", "es2026"), None);
        // What no edition has is left out for good, and what a later one has only as long as this one is meant.
        assert_eq!(
            reason("a.js", "features: [decorators]", "es2027").unwrap(),
            "skip (spec 004 FR16): decorators is a proposal"
        );
        assert_eq!(
            reason("a.js", "features: [IsHTMLDDA]", "es2027").unwrap(),
            "skip (spec 004 FR16): only browsers have it"
        );
        assert_eq!(reason("intl402/a.js", "features: [let]", "es2026").unwrap(), "skip: no ECMA-402");
        assert_eq!(reason("intl402x/a.js", "features: [let]", "es2026"), None);
        // A single file can be on the list, too.
        assert_eq!(reason("harness/one.js", "features: [let]", "es2026").unwrap(), "skip: no harness");
        assert_eq!(reason("harness/one.js.js", "features: [let]", "es2026"), None);
        let tests = |names: &[&str]| names.iter().map(ToString::to_string).collect::<Vec<_>>();
        assert_eq!(skips.without_a_test(&tests(&["harness/one.js", "intl402/a.js", "a.js"])), [""; 0]);
        assert_eq!(skips.without_a_test(&tests(&["harness/two.js", "intl402/a.js"])), ["harness/one.js"]);
        assert_eq!(reason("a.js", "flags: [CanBlockIsFalse]", "es2026"), None);
        assert!(skips.reason("a.js", &metadata("features: [lett]"), "es2026").is_err());
    }

    /// spec 004 FR16: the skip list names only features test262 has.
    #[test]
    fn skip_list_names_known_features() {
        assert!(Skips::read(&LIST.replace("iterator-chunking", "iterator-chunks"), FEATURES).is_err());
        // One that test262 lists as standard by now is no proposal.
        assert!(Skips::read(&LIST.replace("Intl.Era-monthcode", "let"), FEATURES).is_err());
        assert!(Skips::read(&LIST.replace("IsHTMLDDA", "IsHTMLDDB"), FEATURES).is_err());
        assert!(Skips::read(LIST, &FEATURES.replace("## Proposed", "## Suggested")).is_err());
    }
}
