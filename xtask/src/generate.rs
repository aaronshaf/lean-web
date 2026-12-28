//! `cargo xtask gen`: the generated Lean, written again from `spec-data/` and `external/` (spec 003
//! FR8). Each generator is a crate of its own with one program; this runs them all, and keeps the
//! `Gen/` directories to what they write.

use anyhow::{Context as _, Result, bail};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::{layout, modules};

/// A crate whose program writes generated Lean. `<package> gen` writes it, and `<package> gen --check`
/// checks it; both exit with 0 when all is well, 1 when something is wrong, and 2 when they could not
/// run.
struct Generator {
    package: &'static str,
    /// The directory it writes, which nothing else writes.
    writes: &'static str,
    /// Whether it transcribes a standard: `<package> gen --coverage` lists the standard's clauses, and
    /// which are transcribed.
    transcribes: bool,
}

const GENERATORS: &[Generator] = &[
    Generator { package: "unicode", writes: "lean/EcmaEngine/Gen/Unicode/", transcribes: false },
    Generator { package: "notation", writes: "lean/Ecma/Gen/", transcribes: true },
];

/// The programs that generate Lean: each package, and where its `main.rs` is, in `crates/` or in that of a
/// sub-project.
#[cfg(test)]
pub fn sources(tree: &crate::tree::Tree) -> Vec<(&'static str, String)> {
    let find = |package: &'static str| {
        let main = format!("{package}/src/main.rs");
        let path = layout::under(tree, "crates/").find(|(_, inside)| *inside == main);
        (package, path.unwrap_or_else(|| panic!("no program {package}")).0.to_string())
    };
    GENERATORS.iter().map(|generator| find(generator.package)).collect()
}

pub fn generate(repo: &Repo, args: &Args) -> Result<Verdict> {
    let mut good = if args.flag("check") { check(repo)? } else { write(repo)? } == Verdict::Pass;
    if args.flag("coverage") {
        for generator in GENERATORS.iter().filter(|g| g.transcribes) {
            good &= run(repo, generator, &["gen", "--coverage"])? == Verdict::Pass;
        }
    }
    Ok(Verdict::pass_if(good))
}

/// Write everything, and remove what no generator writes: git ignores generated files, so those of
/// another branch stay behind when the branch changes, and Lake would build them.
pub fn write(repo: &Repo) -> Result<Verdict> {
    for generator in GENERATORS {
        if run(repo, generator, &["gen"])? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
    }
    let modules = modules::load(repo)?;
    for path in modules.iter().map(|m| m.path.as_str()).filter(|path| is_left_over(path)) {
        std::fs::remove_file(repo.path(path)).with_context(|| format!("removing {path}"))?;
        println!("{path}: removed, since no generator writes it");
    }
    Ok(Verdict::Pass)
}

/// Write everything, then have each generator check what is there: that writing it again gives the same
/// bytes, and what else it promises.
pub fn check(repo: &Repo) -> Result<Verdict> {
    if write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let mut wrong = Vec::new();
    for generator in GENERATORS {
        if run(repo, generator, &["gen", "--check"])? == Verdict::Fail {
            wrong.push(generator.package);
        }
    }
    let all: Vec<&str> = GENERATORS.iter().map(|g| g.package).collect();
    println!("gen: {} checked", all.join(", "));
    if !wrong.is_empty() {
        println!("gen: WRONG: {}", wrong.join(", "));
    }
    Ok(Verdict::pass_if(wrong.is_empty()))
}

/// Whether a file is generated, by where it is: git ignores those.
pub fn is_generated(path: &str) -> bool {
    layout::inside(path, "lean/").is_some_and(|inside| inside.contains("/Gen/"))
}

fn is_left_over(path: &str) -> bool {
    is_generated(path) && !GENERATORS.iter().any(|generator| path.starts_with(generator.writes))
}

fn run(repo: &Repo, generator: &Generator, args: &[&str]) -> Result<Verdict> {
    let package = generator.package;
    let mut command = repo::cargo(repo);
    command.args(["run", "--quiet", "--release", "--package", package, "--"]).args(args);
    let status = command.status().context("running cargo")?;
    match status.code() {
        Some(0) => Ok(Verdict::Pass),
        Some(1) => Ok(Verdict::Fail),
        _ => bail!(
            "`{package} {}` could not run ({status}); `cargo xtask fetch` brings its inputs",
            args.join(" ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8, spec 060 FR4: a generator is a program of this repository, and the directory it writes is one
    /// that git ignores. One of a sub-project writes in its own folder.
    #[test]
    fn generators_exist_and_write_ignored_files() {
        let repo = Repo::find().unwrap();
        let sources = sources(&crate::tree::Tree::load(&repo).unwrap());
        for (Generator { package, writes, .. }, (_, source)) in GENERATORS.iter().zip(sources) {
            assert!(is_generated(writes) && writes.ends_with('/'), "{package} writes {writes}");
            assert!(writes.starts_with(layout::part(&source).0), "{source} writes {writes}");
            let ignored = repo::run(repo.command("git").args(["check-ignore", "--quiet", writes])).unwrap();
            assert!(ignored, "git does not ignore {writes}");
        }
    }

    /// spec 003 FR8: what is in a `Gen/` directory and no generator writes is left over from another
    /// branch; nothing else is.
    #[test]
    fn only_unowned_generated_files_are_left_over() {
        for (path, expected) in [
            ("lean/EcmaEngine/Gen/Unicode/Identifiers.lean", false),
            ("lean/EcmaEngine/Gen/Unicodes/Identifiers.lean", true),
            ("lean/EcmaEngine/Gen/Old.lean", true),
            ("lean/Nowhere/Gen/A/B.lean", true),
            ("lean/EcmaEngine/Unicode/Identifiers.lean", false),
            ("lean/EcmaEngine/Generic/A.lean", false),
            ("subprojects/net/lean/Net/Gen/A.lean", true),
        ] {
            assert_eq!(is_left_over(path), expected, "{path}");
        }
    }
}
