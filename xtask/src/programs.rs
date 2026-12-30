//! The programs that commands run again and again, built for speed: the generators, the readers of texts, and what finds words. Cargo builds a crate
//! with the features that the packages of one call ask for, so that a call for one package puts another program in the same place than a call for all
//! of them. So every command that needs one of these has all of them built by the same call, and `test-knowledge`, which knows a generator by its
//! program, finds it as it was (spec 003 FR8).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Condvar, Mutex};

use anyhow::{Context as _, Result, ensure};

use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{generate, layout, reach, second_tree, words};

/// Where they are in a checkout.
pub const PLACE: &str = "target/release";

/// Where those of other commits are kept, each in a directory with the number of its sources, and how many of each stay.
const KEPT: &str = "target/programs";
const MOST: usize = 24;
const USED: &str = "used";

/// The programs of a checkout, built now. There is no other way to start one: what lies in `target/release` can be of an earlier commit, and in a
/// tree where nobody has built anything there is none.
#[derive(Clone)]
pub struct Programs {
    root: PathBuf,
    /// Where each is, for a tree that has not built all of its own.
    kept: BTreeMap<String, PathBuf>,
}

/// The programs that somebody is building for `Programs::kept`, by their directories: each is built once, and the others who need it wait.
static BUILDING: (Mutex<BTreeSet<PathBuf>>, Condvar) = (Mutex::new(BTreeSet::new()), Condvar::new());

impl Programs {
    /// All of them; an error when they do not build.
    pub fn build(repo: &Repo) -> Result<Programs> {
        Programs::build_these(repo, &all(&Tree::load(repo)?)?)
    }

    /// These alone, for whoever needs no others: one that wants a library and nothing else.
    pub fn build_these(repo: &Repo, packages: &BTreeSet<String>) -> Result<Programs> {
        let mut build = repo::cargo(repo);
        build.args(["build", "--quiet", "--release", "--bins"]);
        build.args(packages.iter().flat_map(|package| ["--package", package.as_str()]));
        ensure!(repo::run(&mut build)?, "the generators and the readers of the texts do not build");
        Ok(Programs { root: repo.root.clone(), kept: BTreeMap::new() })
    }

    /// Those of another tree of this repository. Sixteen branches have the same programs, but for the few that each of them changes, so `repo` keeps every program by a
    /// number of its sources, wherever it was built. What nobody has built yet is built in that tree.
    pub fn kept(repo: &Repo, other: &Repo) -> Result<Programs> {
        Programs::kept_of(repo, other, &self::all(&Tree::load(other)?)?)
    }

    /// Keep these for other trees: the commit whose programs they are is the base of what comes next.
    pub fn keep(&self, repo: &Repo) -> Result<()> {
        let tree = Tree::load(repo)?;
        for package in self::all(&tree)? {
            let place = repo.path(KEPT).join(&package).join(reach::number_of(&tree, &package)?);
            if !place.join(&package).is_file() {
                put(&self.path(&package), &place.join(&package))?;
            }
            std::fs::write(place.join(USED), "")?;
            forget_old(&repo.path(KEPT).join(&package))?;
        }
        Ok(())
    }

    /// The same for these packages alone.
    pub fn kept_of(repo: &Repo, other: &Repo, packages: &BTreeSet<String>) -> Result<Programs> {
        let tree = Tree::load(other)?;
        let mut all: BTreeMap<String, PathBuf> = BTreeMap::new();
        for package in packages {
            let place = repo.path(KEPT).join(package).join(reach::number_of(&tree, package)?);
            all.insert(package.clone(), place);
        }
        let build = |packages: &[&String]| -> Result<()> {
            let mut build = second_tree::cargo(&other.root);
            build.args(["build", "--quiet", "--release", "--bins"]);
            build.args(packages.iter().flat_map(|package| ["--package", package.as_str()]));
            repo::output(&mut build).context("the generators and the readers of the texts do not build")?;
            for package in packages {
                put(&other.path(PLACE).join(package), &all[*package].join(package))?;
            }
            Ok(())
        };
        bring(&all, &build)?;
        for (package, directory) in &all {
            // A program that runs cannot be opened for writing: what stands beside it says when it was used last.
            std::fs::write(directory.join(USED), "")?;
            forget_old(&repo.path(KEPT).join(package))?;
        }
        let kept = all.into_iter().map(|(package, directory)| (package.clone(), directory.join(package)));
        Ok(Programs { root: other.root.clone(), kept: kept.collect() })
    }

    /// Nothing is built: for a test that starts none, or that puts its own there.
    #[cfg(test)]
    pub fn as_they_are(repo: &Repo) -> Programs {
        Programs { root: repo.root.clone(), kept: BTreeMap::new() }
    }

    /// The program of a crate.
    pub fn path(&self, package: &str) -> PathBuf {
        let own = || self.root.join(PLACE).join(package);
        self.kept.get(package).cloned().unwrap_or_else(own)
    }

    /// The program of a crate, started at the root of its checkout.
    pub fn command(&self, package: &str) -> Command {
        let mut command = Command::new(self.path(package));
        command.current_dir(&self.root);
        command
    }
}

/// Have every program be in its directory. What nobody else is building, `build` builds, all of it in one call.
fn bring(all: &BTreeMap<String, PathBuf>, build: &dyn Fn(&[&String]) -> Result<()>) -> Result<()> {
    let (building, has_ended) = &BUILDING;
    let is_missing = |(package, directory): &(&String, &PathBuf)| !directory.join(package).is_file();
    loop {
        let mut now = building.lock().expect("no thread panicked");
        let missing: Vec<(&String, &PathBuf)> = all.iter().filter(is_missing).collect();
        if missing.is_empty() {
            return Ok(());
        }
        let own: Vec<(&String, &PathBuf)> =
            missing.into_iter().filter(|(_, directory)| now.insert((*directory).clone())).collect();
        if own.is_empty() {
            // Whoever builds them says when that has ended. When it has failed, it is tried here, too.
            drop(has_ended.wait(now).expect("no thread panicked"));
            continue;
        }
        drop(now);
        let built = build(&own.iter().map(|(package, _)| *package).collect::<Vec<_>>());
        let mut now = building.lock().expect("no thread panicked");
        for (_, directory) in own {
            now.remove(directory);
        }
        has_ended.notify_all();
        drop(now);
        built?;
    }
}

/// A program at another place too, which is there whole or not at all. It is a link: cargo puts another file in the place of one that it builds again, and one that is
/// written here could not be started while another thread starts something, which has it open for a moment.
fn put(from: &Path, to: &Path) -> Result<()> {
    let directory = to.parent().context("a program is in a directory")?;
    std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
    let part = to.with_extension("part");
    let _ = std::fs::remove_file(&part);
    std::fs::hard_link(from, &part).with_context(|| format!("linking {}", from.display()))?;
    std::fs::rename(&part, to).with_context(|| format!("writing {}", to.display()))
}

/// Of the programs of a crate, those that were used last stay.
fn forget_old(directory: &Path) -> Result<()> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(directory)? {
        let place = entry?.path();
        // One that is being built has none yet.
        if let Ok(used) = std::fs::metadata(place.join(USED)).and_then(|about| about.modified()) {
            all.push((used, place));
        }
    }
    all.sort();
    for (_, old) in all.iter().rev().skip(MOST) {
        // Another thread may have removed it.
        let _ = std::fs::remove_dir_all(old);
    }
    Ok(())
}

/// The crates whose programs these are.
fn all(tree: &Tree) -> Result<BTreeSet<String>> {
    let readers = layout::all_crates(tree)?.into_iter().filter(|own| own.metadata.coverage.is_some());
    let generators = generate::packages(tree)?.into_keys();
    Ok(readers.map(|own| own.name).chain(generators).chain([words::PACKAGE.to_string()]).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8: the generators, the readers of texts and what finds words are built by one call.
    #[test]
    fn programs_are_built_by_one_call() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let all = all(&tree).unwrap();
        for package in ["notation", "unicode", "wasm-gen", "rfc-text", "pdf-text", "words"] {
            assert!(all.contains(package), "{package}");
        }
        assert!(!all.contains("xtask") && !all.contains("conformance"));
    }

    /// spec 006 FR15: what several need is built once, also when they ask at the same time, and by another one when the first cannot.
    #[test]
    fn a_program_is_built_once() {
        let place = std::env::temp_dir().join(format!("lean-web-programs-{}", std::process::id()));
        let all = |names: &[&str]| -> BTreeMap<String, PathBuf> {
            names.iter().map(|name| (name.to_string(), place.join(name).join("number"))).collect()
        };
        let built = Mutex::new(Vec::new());
        let build = |packages: &[&String]| -> Result<()> {
            for package in packages {
                std::thread::sleep(std::time::Duration::from_millis(20));
                let directory = place.join(package).join("number");
                std::fs::create_dir_all(&directory)?;
                std::fs::write(directory.join(package), "program")?;
                built.lock().unwrap().push(package.to_string());
            }
            Ok(())
        };
        std::thread::scope(|scope| {
            for names in [&["a", "b"][..], &["b", "c"], &["a", "c"]] {
                let (all, build) = (&all, &build);
                scope.spawn(move || bring(&all(names), build).unwrap());
            }
        });
        built.lock().unwrap().sort();
        assert_eq!(*built.lock().unwrap(), ["a", "b", "c"]);
        // One that fails leaves it to the next.
        assert!(bring(&all(&["d"]), &|_| anyhow::bail!("no")).is_err());
        bring(&all(&["d"]), &build).unwrap();
        assert_eq!(built.lock().unwrap().len(), 4);
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 003 FR8: whoever starts one of these programs has had it built: nobody else says where they are.
    #[test]
    fn nobody_starts_a_program_that_is_not_built() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let place = ["target", "release"].join("/");
        for (path, text) in tree.under("xtask/src/", ".rs") {
            let without_tests = text.split("#[cfg(test)]\nmod tests").next().unwrap_or_default();
            assert!(path == "xtask/src/programs.rs" || !without_tests.contains(&place), "{path}");
        }
    }

    /// spec 003 FR8, spec 006 FR15: a program is known by what it is built from: another file of a crate that it needs, or another package from outside, makes another
    /// one of it, and nothing else does. So none of these crates may take in a file from outside of its directory, or say where it was built, but in its tests.
    #[test]
    fn a_program_is_what_its_crates_have() {
        let lock = "[[package]]\nname = \"a\"\ndependencies = [\"b\", \"x\"]\n[[package]]\nname = \"b\"\n\
            [[package]]\nname = \"c\"\n[[package]]\nname = \"x\"\nversion = \"1\"\n";
        let files = [
            ("Cargo.toml", "[workspace]"),
            ("Cargo.lock", lock),
            ("crates/a/Cargo.toml", "[package]\nname = \"a\""),
            ("crates/a/src/main.rs", "fn main() {}"),
            ("crates/b/Cargo.toml", "[package]\nname = \"b\""),
            ("crates/b/src/lib.rs", "// b"),
            ("crates/c/Cargo.toml", "[package]\nname = \"c\""),
            ("docs/a.md", "a"),
        ];
        let number = |path: &str, from: &str, to: &str| {
            let mut tree = Tree::of(&files);
            let text = tree.files.get_mut(path).unwrap();
            assert!(text.contains(from), "{path}");
            *text = text.replace(from, to);
            reach::number_of(&tree, "a").unwrap()
        };
        let own = number("docs/a.md", "a", "a");
        for (path, from, to, is_another) in [
            ("crates/a/src/main.rs", "{}", "{ }", true),
            ("crates/b/src/lib.rs", "b", "c", true),
            ("Cargo.lock", "\"1\"", "\"2\"", true),
            ("Cargo.toml", "workspace", "workspace ", true),
            ("crates/c/Cargo.toml", "\"c\"", "\"c\" ", false),
            ("docs/a.md", "a", "b", false),
        ] {
            assert_eq!(number(path, from, to) != own, is_another, "{path}: {to}");
        }
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        for directory in generate::directories(&tree).unwrap() {
            for (path, text) in tree.under(&directory, ".rs") {
                let (inside, name) = path.trim_end_matches(".rs").rsplit_once('/').unwrap();
                let is_a_test = format!("#[cfg(test)]\nmod {name};");
                if tree.under(&format!("{inside}/"), ".rs").any(|(_, text)| text.contains(&is_a_test)) {
                    continue;
                }
                let own = text.split("#[cfg(test)]\n").next().unwrap_or_default();
                for outside in ["CARGO_MANIFEST_DIR", "include_str!(\"../../", "include_bytes!(\"../../"] {
                    assert!(!own.contains(outside), "{path} has {outside}");
                }
            }
        }
    }
}
