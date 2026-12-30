//! The programs that commands run again and again, built for speed: the generators, the readers of texts, and what finds words. Cargo builds a crate
//! with the features that the packages of one call ask for, so that a call for one package puts another program in the same place than a call for all
//! of them. So every command that needs one of these has all of them built by the same call, and `test-knowledge`, which knows a generator by its
//! program, finds it as it was (spec 003 FR8).

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Result, ensure};

use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{generate, layout, words};

/// Where they are in a checkout.
pub const PLACE: &str = "target/release";

/// The programs of a checkout, built now. There is no other way to start one: what lies in `target/release` can be of an earlier commit, and in a
/// tree where nobody has built anything there is none.
#[derive(Clone)]
pub struct Programs {
    root: PathBuf,
}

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
        Ok(Programs { root: repo.root.clone() })
    }

    /// Nothing is built: for a test that starts none, or that puts its own there.
    #[cfg(test)]
    pub fn as_they_are(repo: &Repo) -> Programs {
        Programs { root: repo.root.clone() }
    }

    /// The program of a crate.
    pub fn path(&self, package: &str) -> PathBuf {
        self.root.join(PLACE).join(package)
    }

    /// The program of a crate, started at the root of its checkout.
    pub fn command(&self, package: &str) -> Command {
        let mut command = Command::new(self.path(package));
        command.current_dir(&self.root);
        command
    }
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
}
