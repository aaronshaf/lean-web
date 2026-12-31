//! Which modules take more memory than a small machine has when Lean builds them (spec 003 FR17). `lake build Crypto` was killed on a machine with 6 GB on Dec 31 2026, for one module took 12:
//! with a single one of these nobody there can build the library that it is in. They come one at a time, each a theorem by `decide` that got longer, and nobody sees it on a machine with 200 GB.
//!
//! So a build by stock Lean, which has a process for each module, sees what each takes. `xtask/large.toml` has those that were above the limit when this began, and gets no new name: a module that is
//! too large is cut, and whoever cuts one of these takes its line out. What a module took is kept until it is built again, for only then somebody sees it.
//!
//! The same goes for its time. Lean looks at a module from its beginning to its end, so no number of processors helps, and all that imports it waits: on the same day one `#guard`, which asked for the same
//! things thousands of times, kept each landing that reached it waiting for three minutes, and everybody else who built its library.
//!
//! Where every processor is busy a module takes up to two and a half times of what it takes by itself: with that, on the same day, a landing refused two that needed 101 seconds together. So one that is over the limit
//! beside others is built once more when they are done (`Alone`), and what it takes then counts.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::UNIX_EPOCH;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

use crate::processes::Size;
use crate::repo::{self, Repo};
use crate::tree::{Finding, Tree};

/// The list.
pub const LIST: &str = "xtask/large.toml";

/// How much one may take, in MiB.
pub const MOST: u64 = 4_096;

/// What one of the list takes less than when it was cut: it takes some more or less each time.
const CUT: u64 = MOST / 4 * 3;

/// How long a processor may be at one, in seconds. A minute is what it should take (spec 003 FR17); the same module takes a third more on one machine than on another, and nobody is held back by that. On
/// Dec 31 2026 the longest took 81 s by itself.
const LONGEST: u64 = 120;

/// What each module took when it was built last, by its name: only those that somebody could ask about.
const RECORD: &str = "target/stock/memory.json";
const KEPT: u64 = 1_024;
const KEPT_SECONDS: u64 = 30;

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
    #[serde(default)]
    milliseconds: u64,
    written: u128,
    /// Whether its time is what it took by itself.
    #[serde(default)]
    is_alone: bool,
}

impl Took {
    fn size(self) -> Size {
        Size { megabytes: self.megabytes, milliseconds: self.milliseconds }
    }
}

/// Whether somebody could ask about a module that takes so much.
fn is_kept(size: &Size) -> bool {
    size.megabytes >= KEPT || size.milliseconds >= KEPT_SECONDS * 1_000
}

/// What each of these modules takes when it is built, or replayed, by itself, and nothing else beside it.
pub type Alone<'a> = dyn Fn(&str) -> Result<Size> + 'a;

/// Whether a module took longer than one may.
fn is_slow(size: &Size) -> bool {
    size.milliseconds > LONGEST * 1_000
}

/// Measure those again that took too long, by themselves, one after the other: beside others nobody can tell a slow module from a busy machine.
fn alone(sizes: &mut BTreeMap<String, Size>, beside: usize, by_itself: &Alone) -> Result<()> {
    for (module, size) in sizes.iter_mut().filter(|(_, size)| is_slow(size)) {
        let own = by_itself(module).with_context(|| format!("measuring {module} by itself"))?;
        println!(
            "{module} took {} s of a processor beside {beside} others, and {} s by itself, which counts",
            size.milliseconds / 1_000,
            own.milliseconds / 1_000
        );
        size.milliseconds = own.milliseconds;
    }
    Ok(())
}

/// Hold what a build has made in this directory of modules to the limit: `took` is what was seen of those that were built now. What is wrong with others that were built before is said again, once they were
/// measured by themselves too: what an earlier check saw of them can be what they took beside others.
pub fn hold(
    repo: &Repo,
    modules: &Path,
    libraries: &[&str],
    took: &BTreeMap<String, Size>,
    by_itself: &Alone,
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
    for (module, size) in took.iter().filter(|(_, size)| is_kept(size)) {
        if let Some(written) = written(module) {
            let Size { megabytes, milliseconds } = *size;
            now.insert(module.clone(), Took { megabytes, milliseconds, written, is_alone: false });
        }
    }
    // Another commit can have left what is of a library that this build did not ask for, and what has no source any more.
    let sources: BTreeSet<String> =
        crate::modules::load(repo)?.into_iter().map(|module| module.name).collect();
    let is_own = |module: &str| {
        let is_asked = libraries.is_empty() || libraries.iter().any(|library| is_of(module, library));
        is_asked && sources.contains(module)
    };
    // One that was measured by itself already is as slow as it was then.
    let mut slow: BTreeMap<String, Size> = now
        .iter()
        .filter(|(module, own)| !own.is_alone && is_own(module))
        .map(|(module, own)| (module.clone(), own.size()))
        .collect();
    slow.retain(|_, size| is_slow(size));
    alone(&mut slow, took.len().saturating_sub(1), by_itself)?;
    for (module, size) in slow {
        now.entry(module).and_modify(|own| (own.milliseconds, own.is_alone) = (size.milliseconds, true));
    }
    if let Some(directory) = record.parent().filter(|_| !now.is_empty()) {
        std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
        std::fs::write(&record, serde_json::to_string(&now)?)
            .with_context(|| format!("writing {}", record.display()))?;
    }
    let kept = now.iter().filter(|(module, _)| is_own(module));
    let kept = kept.map(|(module, took)| (module.as_str(), took.size()));
    let small = took.iter().filter(|(module, size)| !is_kept(size) && written(module).is_some());
    let small = small.map(|(module, size)| (module.as_str(), *size));
    let sizes: Vec<(&str, Size)> = kept.chain(small).collect();
    Ok(judge(&List::of(&Tree::load(repo)?)?, &sizes))
}

/// Whether a module is one of a library, or of what a build is told beside those: `Pdf`, or `Pdf.Text`.
fn is_of(module: &str, library: &str) -> bool {
    module.strip_prefix(library).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// The modules that stock Lean's kernel took more memory or more time for than one may take, and that the list does not have: what `replay` finds. One that took too long beside others is replayed once more by
/// itself.
pub fn above(repo: &Repo, sizes: &mut BTreeMap<String, Size>, by_itself: &Alone) -> Result<Vec<Finding>> {
    alone(sizes, sizes.len().saturating_sub(1), by_itself)?;
    let is_fine = |size: &Size| size.megabytes <= MOST && !is_slow(size);
    if sizes.values().all(is_fine) {
        return Ok(Vec::new());
    }
    let list = List::of(&Tree::load(repo)?)?;
    Ok(sizes.iter().flat_map(|(module, size)| too_much(&list, module, size)).collect())
}

/// What is wrong with a module that takes so much: more memory than one may take, when the list does not have it, or more time.
fn too_much(list: &List, module: &str, size: &Size) -> Vec<Finding> {
    let Size { megabytes, milliseconds } = *size;
    let mut found = Vec::new();
    if megabytes > MOST && !list.modules.contains_key(module) {
        let what = format!(
            "takes {megabytes} MB, and {MOST} are the most (spec 003 FR17): nobody can build its library on a small machine. Cut it up: a theorem over many cases in one for each part of them, and a \
             long module in several"
        );
        found.push(Finding::new(module, 0, what));
    }
    let seconds = milliseconds / 1_000;
    if is_slow(size) {
        let what = format!(
            "takes {seconds} s of a processor by itself, and {LONGEST} are the most (spec 003 FR17): everybody who builds its library waits for it, and every landing that reaches it. `lean -Dprofiler=true` says \
             what in it takes so long: have a `#guard` ask for each thing once, or cut the module up"
        );
        found.push(Finding::new(module, 0, what));
    }
    found
}

fn judge(list: &List, sizes: &[(&str, Size)]) -> Vec<Finding> {
    let mut found = Vec::new();
    for (module, size) in sizes {
        found.extend(too_much(list, module, size));
        if size.megabytes < CUT && list.modules.contains_key(*module) {
            let what = format!("{module} takes {} MB now: take its line out", size.megabytes);
            found.push(Finding::new(LIST, 0, what));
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
            let sizes: Vec<(&str, Size)> =
                sizes.iter().map(|(module, megabytes)| (*module, size(*megabytes, 0))).collect();
            judge(list, &sizes).iter().map(ToString::to_string).collect()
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

    fn size(megabytes: u64, milliseconds: u64) -> Size {
        Size { megabytes, milliseconds }
    }

    /// spec 003 FR17, spec 004 FR10: a module that a processor is at for longer than one may take is refused, by a build and by `replay`, and no list forgives that.
    #[test]
    fn no_module_keeps_everybody_waiting() {
        let of = |megabytes: u64, milliseconds: u64| -> Vec<String> {
            let found = judge(&list(&["A.B"]), &[("A.B", size(megabytes, milliseconds))]);
            found.iter().map(ToString::to_string).collect()
        };
        assert_eq!(of(4_000, LONGEST * 1_000), [""; 0]);
        let found = of(9_000, LONGEST * 1_000 + 1);
        assert!(
            found.len() == 1 && found[0].starts_with("A.B: takes 120 s of a processor by itself, and"),
            "{found:?}"
        );
        let scratch = Scratch::new("long");
        scratch.commit(&[(LIST, Some("[modules]\n"))], "One");
        let above = |megabytes: u64, milliseconds: u64| {
            let mut sizes = [("A.B".to_string(), size(megabytes, milliseconds))].into();
            let as_slow = |_: &str| Ok(size(megabytes, milliseconds));
            super::above(&scratch.0, &mut sizes, &as_slow).unwrap().len()
        };
        assert_eq!([above(MOST, 9_000), above(MOST + 1, 9_000), above(9, 200_000)], [0, 1, 1]);
        assert_eq!(above(9_000, 200_000), 2);
    }

    /// spec 003 FR17, spec 004 FR10: where every processor is busy a module takes more than twice of what it takes by itself, so one that took too long beside others is built, or replayed, by itself once more, and is
    /// refused by what it takes then. Others are not, and nor is one again that was already.
    #[test]
    fn a_module_is_refused_by_what_it_takes_by_itself() {
        let scratch = Scratch::new("alone");
        let repo = &scratch.0;
        let sources =
            [(".gitignore", Some("target/")), ("lean/A/B.lean", Some("")), ("lean/A/C.lean", Some(""))];
        scratch.commit(&sources, "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        for module in ["A/B.olean", "A/C.olean"] {
            std::fs::write(built.join(module), "built").unwrap();
        }
        let asked = std::cell::RefCell::new(Vec::new());
        let by_itself = |module: &str| {
            asked.borrow_mut().push(module.to_string());
            Ok(size(1, if module == "A.B" { 60_000 } else { 121_000 }))
        };
        let of = |sizes: [u64; 2]| -> BTreeMap<String, Size> {
            ["A.B", "A.C"].map(str::to_string).into_iter().zip(sizes.map(|own| size(100, own))).collect()
        };
        let mut both = of([150_000, 130_000]);
        let found = super::above(repo, &mut both, &by_itself).unwrap();
        assert!(found.len() == 1 && found[0].path == "A.C", "{found:?}");
        assert!(found[0].message.contains("takes 121 s of a processor by itself"), "{found:?}");
        assert_eq!(asked.take(), ["A.B", "A.C"]);
        // What it took of memory is what it took beside others: nobody shares that.
        assert_eq!(both["A.B"], size(100, 60_000));
        assert!(super::above(repo, &mut of([1_000, 119_000]), &by_itself).unwrap().is_empty());
        let hold = |took: &BTreeMap<String, Size>| {
            super::hold(repo, &built, &[], took, &by_itself)
                .unwrap()
                .iter()
                .map(|own| own.path.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!((hold(&of([150_000, 130_000])), asked.take().len()), (vec!["A.C".to_string()], 2));
        // It is refused again without being built again.
        assert_eq!((hold(&BTreeMap::new()), asked.take().len()), (vec!["A.C".to_string()], 0));
        // What a check of before Dec 31 2026 has kept does not say how it was measured.
        let record = repo.path(RECORD);
        let text = std::fs::read_to_string(&record).unwrap().replace(",\"is_alone\":true", "");
        std::fs::write(&record, text).unwrap();
        assert_eq!(
            (hold(&BTreeMap::new()), asked.take()),
            (vec!["A.C".to_string()], vec!["A.C".to_string()])
        );
        // Nobody can say how long one takes that does not build.
        let fails = |_: &str| anyhow::bail!("it does not build");
        let why = super::hold(repo, &built, &[], &of([150_000, 1]), &fails).unwrap_err();
        assert_eq!(format!("{why:#}"), "measuring A.B by itself: it does not build");
    }

    /// Nobody asks for a module by itself here.
    fn nobody(module: &str) -> Result<Size> {
        anyhow::bail!("{module} was fast enough")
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
            let took = took.iter().map(|(module, own)| (module.to_string(), size(*own, 1_000))).collect();
            super::hold(repo, &built, &[], &took, &nobody).unwrap().len()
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
        // The same for one that is small and takes long.
        build("A.C", 4);
        let long = [("A.C".to_string(), size(90, 200_000))].into();
        let as_slow = |_: &str| Ok(size(90, 200_000));
        assert_eq!(super::hold(repo, &built, &[], &long, &as_slow).unwrap().len(), 1);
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
        let took: BTreeMap<String, Size> = [("A.B", 5_000), ("A.Gone", 9_000)]
            .map(|(module, own)| (module.to_string(), size(own, 1)))
            .into();
        let of = |libraries: &[&str]| -> Vec<String> {
            super::hold(repo, &built, libraries, &took, &nobody)
                .unwrap()
                .iter()
                .map(|found| found.path.clone())
                .collect()
        };
        let own = vec!["A.B".to_string()];
        assert_eq!((of(&[]), of(&["A"]), of(&["A.B"])), (own.clone(), own.clone(), own));
        assert_eq!(of(&["B", "Ab"]), Vec::<String>::new());
        // Nor is one measured by itself that nobody asked for: it can be one that does not build here.
        let slow = [("A.B".to_string(), size(5, 900_000)), ("A.Gone".to_string(), size(5, 900_000))].into();
        assert!(super::hold(repo, &built, &["B"], &slow, &nobody).unwrap().is_empty());
        assert!(super::hold(repo, &built, &["A"], &slow, &nobody).is_err());
    }
}
