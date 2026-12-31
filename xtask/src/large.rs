//! Which modules take more memory than a small machine has when Lean builds them (spec 003 FR17). `lake build Crypto` was killed on a machine with 6 GB on Dec 31 2026, for one module took 12:
//! with a single one of these nobody there can build the library that it is in. They come one at a time, each a theorem by `decide` that got longer, and nobody sees it on a machine with 200 GB.
//!
//! So a build by stock Lean, which has a process for each module, sees what each takes. `xtask/large.toml` has those that were above the limit when this began, and gets no new name: a module that is
//! too large is cut, and whoever cuts one of these takes its line out. What a module took is kept until it is built again, for only then somebody sees it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::UNIX_EPOCH;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

use crate::repo::{self, Repo};
use crate::tree::{Finding, Tree};

/// The list.
pub const LIST: &str = "xtask/large.toml";

/// How much one may take, in MiB.
pub const MOST: u64 = 4_096;

/// What one of the list takes less than when it was cut: it takes some more or less each time.
const CUT: u64 = MOST / 4 * 3;

/// What each module took when it was built last, by its name: only those that somebody could ask about.
const RECORD: &str = "target/stock/memory.json";
const KEPT: u64 = 1_024;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct List {
    /// Each with what it took, in MiB.
    modules: BTreeMap<String, u64>,
}

impl List {
    fn read(text: &str) -> Result<List> {
        toml::from_str(text).with_context(|| format!("reading {LIST}"))
    }

    fn of(tree: &Tree) -> Result<List> {
        tree.files.get(LIST).map_or_else(|| Ok(List::default()), |text| List::read(text))
    }
}

/// What a module took, and when what came of it was written: with another time it was built again.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Took {
    megabytes: u64,
    written: u128,
}

/// Hold what a build has made in this directory of modules to the limit: `took` is what was seen of those that were built now. What is wrong with others that were built before is said again.
pub fn hold(
    repo: &Repo,
    modules: &Path,
    libraries: &[&str],
    took: &BTreeMap<String, u64>,
) -> Result<Vec<Finding>> {
    let record = repo.path(RECORD);
    let before = std::fs::read_to_string(&record).unwrap_or_default();
    let before: BTreeMap<String, Took> = serde_json::from_str(&before).unwrap_or_default();
    let written = |module: &str| -> Option<u128> {
        let path = modules.join(module.replace('.', "/")).with_extension("olean");
        let time = std::fs::metadata(path).ok()?.modified().ok()?;
        Some(time.duration_since(UNIX_EPOCH).ok()?.as_nanos())
    };
    let mut now = BTreeMap::new();
    for (module, took) in before {
        if written(&module) == Some(took.written) {
            now.insert(module, took);
        }
    }
    for (module, megabytes) in took.iter().filter(|(_, megabytes)| **megabytes >= KEPT) {
        if let Some(written) = written(module) {
            now.insert(module.clone(), Took { megabytes: *megabytes, written });
        }
    }
    if let Some(directory) = record.parent().filter(|_| !now.is_empty()) {
        std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
        std::fs::write(&record, serde_json::to_string(&now)?)
            .with_context(|| format!("writing {}", record.display()))?;
    }
    // Another commit can have left what is of a library that this build did not ask for, and what has no source any more.
    let sources: BTreeSet<String> =
        crate::modules::load(repo)?.into_iter().map(|module| module.name).collect();
    let is_own = |module: &str| {
        let is_asked = libraries.is_empty() || libraries.iter().any(|library| is_of(module, library));
        is_asked && sources.contains(module)
    };
    let kept = now.iter().filter(|(module, _)| is_own(module));
    let kept = kept.map(|(module, took)| (module.as_str(), took.megabytes));
    let small = took.iter().filter(|(module, megabytes)| **megabytes < KEPT && written(module).is_some());
    let small = small.map(|(module, megabytes)| (module.as_str(), *megabytes));
    let sizes: Vec<(&str, u64)> = kept.chain(small).collect();
    Ok(judge(&List::of(&Tree::load(repo)?)?, &sizes))
}

/// Whether a module is one of a library, or of what a build is told beside those: `Pdf`, or `Pdf.Text`.
fn is_of(module: &str, library: &str) -> bool {
    module.strip_prefix(library).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// The modules that stock Lean's kernel took more memory for than one may take, and that the list does not have: what `replay` finds.
pub fn above(repo: &Repo, sizes: &[(&str, u64)]) -> Result<Vec<Finding>> {
    if sizes.iter().all(|(_, megabytes)| *megabytes <= MOST) {
        return Ok(Vec::new());
    }
    let list = List::of(&Tree::load(repo)?)?;
    Ok(sizes.iter().filter_map(|(module, megabytes)| too_large(&list, module, *megabytes)).collect())
}

/// What is wrong with a module that takes so much, when it is too much and the list does not have it.
fn too_large(list: &List, module: &str, megabytes: u64) -> Option<Finding> {
    let is_one = megabytes > MOST && !list.modules.contains_key(module);
    is_one.then(|| {
        let what = format!(
            "takes {megabytes} MB, and {MOST} are the most (spec 003 FR17): nobody can build its library on a small machine. Cut it up: a theorem over many cases in one for each part of them, and a \
             long module in several"
        );
        Finding::new(module, 0, what)
    })
}

fn judge(list: &List, sizes: &[(&str, u64)]) -> Vec<Finding> {
    let mut found = Vec::new();
    for (module, megabytes) in sizes {
        found.extend(too_large(list, module, *megabytes));
        if *megabytes < CUT && list.modules.contains_key(*module) {
            found.push(Finding::new(
                LIST,
                0,
                format!("{module} takes {megabytes} MB now: take its line out"),
            ));
        }
    }
    found
}

/// What is wrong with the list by itself, and with what a change has done to it: nothing is added, and what goes out was built again, for something of the Lean is another one. A name of no module is
/// refused.
pub fn check(repo: &Repo, base: &str, tree: &Tree) -> Result<Vec<Finding>> {
    let list = List::of(tree)?;
    let show = format!("{base}:{LIST}");
    let before = repo::output(repo.command("git").args(["show", &show])).ok();
    let before = before.map(|text| List::read(&text)).transpose()?;
    let modules: BTreeSet<String> =
        crate::modules::load(repo)?.into_iter().map(|module| module.name).collect();
    let changed = repo::output(repo.command("git").args(["diff", "--name-only", base]))?;
    let is_built = changed.lines().any(|path| path.ends_with(".lean") || path == "lean-toolchain");
    Ok(wrong(&list, before.as_ref(), &modules, is_built))
}

fn wrong(list: &List, before: Option<&List>, modules: &BTreeSet<String>, is_built: bool) -> Vec<Finding> {
    let mut found = Vec::new();
    let gone = before.iter().flat_map(|before| before.modules.keys());
    for module in gone.filter(|module| !list.modules.contains_key(*module)) {
        if modules.contains(module) && !is_built {
            let what =
                format!("{module} went out, and nothing of the Lean is another one: it takes what it took");
            found.push(Finding::new(LIST, 0, what));
        }
    }
    for module in list.modules.keys() {
        if !modules.contains(module) {
            found.push(Finding::new(LIST, 0, format!("there is no module {module}: take its line out")));
        } else if before.is_some_and(|before| !before.modules.contains_key(module)) {
            let what = format!(
                "{module} is new there, and the list gets no new name (spec 003 FR17): cut the module up"
            );
            found.push(Finding::new(LIST, 0, what));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    fn list(modules: &[&str]) -> List {
        List { modules: modules.iter().map(|module| (module.to_string(), 9_000)).collect() }
    }

    /// spec 003 FR17: a module that takes more than a small machine has is refused, unless the list has it, and one of the list that was cut goes out of it. The list gets no new name.
    #[test]
    fn no_module_takes_more_than_a_small_machine_has() {
        let of = |list: &List, sizes: &[(&str, u64)]| -> Vec<String> {
            judge(list, sizes).iter().map(ToString::to_string).collect()
        };
        let found = of(&list(&["A.B"]), &[("A.B", 9_000), ("A.C", MOST), ("A.D", MOST + 1)]);
        assert!(found.len() == 1 && found[0].starts_with("A.D: takes 4097 MB, and"), "{found:?}");
        // Some more or less each time says nothing of one of the list.
        assert_eq!(of(&list(&["A.B"]), &[("A.B", MOST - 1)]), [""; 0]);
        let found = of(&list(&["A.B"]), &[("A.B", 900)]);
        assert!(
            found.len() == 1 && found[0].ends_with("A.B takes 900 MB now: take its line out"),
            "{found:?}"
        );
        let modules: BTreeSet<String> = ["A.B", "A.C"].map(str::to_string).into();
        let of = |now: &[&str], before: Option<&[&str]>, is_built: bool| {
            wrong(&list(now), before.map(list).as_ref(), &modules, is_built).len()
        };
        assert_eq!(of(&["A.B", "A.C"], None, false), 0);
        assert_eq!(
            (of(&["A.B"], Some(&["A.B", "A.C"]), true), of(&["A.B"], Some(&["A.B", "A.C"]), false)),
            (0, 1)
        );
        assert_eq!(of(&["A.B", "A.C"], Some(&["A.B"]), true), 1);
        assert_eq!(of(&["A.B", "A.Gone"], Some(&["A.B", "A.Gone"]), true), 1);
        assert_eq!(of(&["A.B"], Some(&["A.B", "A.Gone"]), false), 0);
    }

    /// spec 003 FR17: what a module took is said again until it is built again, for a second build sees nothing of what is built already.
    #[test]
    fn what_a_module_took_is_kept_until_it_is_built_again() {
        let scratch = Scratch::new("large");
        let repo = &scratch.0;
        let sources =
            [(".gitignore", Some("target/")), ("lean/A/B.lean", Some("")), ("lean/A/C.lean", Some(""))];
        scratch.commit(&sources, "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        let build = |module: &str, at: u64| {
            let path = built.join(module.replace('.', "/")).with_extension("olean");
            std::fs::write(&path, "built").unwrap();
            let time = UNIX_EPOCH + std::time::Duration::from_secs(at);
            std::fs::File::options().write(true).open(&path).unwrap().set_modified(time).unwrap();
        };
        let hold = |took: &[(&str, u64)]| {
            let took = took.iter().map(|(module, own)| (module.to_string(), *own)).collect();
            super::hold(repo, &built, &[], &took).unwrap().len()
        };
        build("A.B", 1);
        build("A.C", 1);
        assert_eq!(hold(&[("A.B", 5_000), ("A.C", 2_000)]), 1);
        assert_eq!(hold(&[]), 1);
        // It is built again, and went by too quickly for anybody to see it.
        build("A.B", 2);
        assert_eq!(hold(&[]), 0);
        build("A.C", 3);
        assert_eq!(hold(&[("A.C", 6_000)]), 1);
        assert_eq!(hold(&[]), 1);
    }

    /// spec 003 FR17: a build says nothing of a module that it was not asked for, nor of one that has no source: another commit left them there, and nobody knows how they are here.
    #[test]
    fn what_another_commit_left_is_not_judged() {
        let scratch = Scratch::new("large-left");
        let repo = &scratch.0;
        scratch.commit(&[(".gitignore", Some("target/")), ("lean/A/B.lean", Some(""))], "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        for module in ["B", "Gone"] {
            std::fs::write(built.join("A").join(module).with_extension("olean"), "built").unwrap();
        }
        let took: BTreeMap<String, u64> =
            [("A.B", 5_000), ("A.Gone", 9_000)].map(|(module, own)| (module.to_string(), own)).into();
        let of = |libraries: &[&str]| -> Vec<String> {
            super::hold(repo, &built, libraries, &took)
                .unwrap()
                .iter()
                .map(|found| found.path.clone())
                .collect()
        };
        let own = vec!["A.B".to_string()];
        assert_eq!((of(&[]), of(&["A"]), of(&["A.B"])), (own.clone(), own.clone(), own));
        assert_eq!(of(&["B", "Ab"]), Vec::<String>::new());
    }
}
