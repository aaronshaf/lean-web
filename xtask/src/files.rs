//! The rules on the files of the repository (spec 002 FR2, spec 003 FR5, FR14).

use std::collections::BTreeSet;

use anyhow::Result;

use crate::cli::{Args, Verdict};
use crate::repo::Repo;
use crate::tree::{self, Finding, Tree};

/// Scripts by their extension; tools are Rust (spec 002 FR2).
const SCRIPTS: [&str; 9] = ["sh", "bash", "zsh", "fish", "ps1", "bat", "py", "pl", "rb"];
/// Programs whose name on a file's first line makes it a script.
const INTERPRETERS: [&str; 9] = ["sh", "bash", "dash", "zsh", "ksh", "fish", "python", "perl", "ruby"];

const FORBID: &str = "#![forbid(unsafe_code)]";

/// Tools are Rust, and no crate has `unsafe` code.
pub fn check(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    for (path, text) in &tree.files {
        let extension = path.rsplit_once('.').map_or("", |(_, e)| e);
        if SCRIPTS.contains(&extension) || is_script(text) {
            findings.push(Finding::new(
                path,
                0,
                "is a script: tools are Rust, run by `cargo xtask` (spec 002 FR2)",
            ));
        }
    }
    for (manifest, _) in tree.under("", "Cargo.toml") {
        let directory = manifest.strip_suffix("Cargo.toml").unwrap_or_default();
        for (path, text) in
            tree.under(directory, ".rs").filter(|(path, _)| is_crate_root(&path[directory.len()..]))
        {
            if !text.lines().any(|line| line.trim() == FORBID) {
                findings.push(Finding::new(
                    path,
                    0,
                    format!("is the root of a crate without `{FORBID}` (spec 003 FR5)"),
                ));
            }
        }
    }
    findings
}

/// `#!/bin/sh` or `#!/usr/bin/env python3` on the first line. Rust's `#![…]` is none, and neither is
/// the `#!` line of a JavaScript test.
fn is_script(text: &str) -> bool {
    let Some(line) = text.lines().next().and_then(|l| l.strip_prefix("#!")) else { return false };
    line.split(|c: char| !c.is_ascii_alphabetic()).any(|word| INTERPRETERS.contains(&word))
}

/// Whether a source file, by its path in its package, is where a crate starts.
fn is_crate_root(path: &str) -> bool {
    matches!(
        path.split('/').collect::<Vec<_>>()[..],
        ["build.rs"]
            | ["src", "main.rs" | "lib.rs"]
            | ["src", "bin", _]
            | ["src", "bin", _, "main.rs"]
            | ["tests" | "benches" | "examples", _]
    )
}

/// `cargo xtask spec-data --check`: every version of a standard has its license beside it, because
/// the text there is the standard's (spec 003 FR14).
pub fn spec_data(repo: &Repo, args: &Args) -> Result<Verdict> {
    anyhow::ensure!(args.flag("check"), "what to do: `spec-data --check`");
    let (mut findings, versions) = check_spec_data(&Tree::load(repo)?);
    let verdict = tree::report("spec-data", &mut findings);
    println!("spec-data: {versions} versions of standards checked");
    Ok(verdict)
}

pub fn check_spec_data(tree: &Tree) -> (Vec<Finding>, usize) {
    let mut findings = Vec::new();
    let mut versions = BTreeSet::new();
    for (path, _) in tree.under("spec-data/", "") {
        match path.split('/').collect::<Vec<_>>()[..] {
            [_, standard, version, _, ..] => drop(versions.insert(format!("spec-data/{standard}/{version}"))),
            _ => {
                findings.push(Finding::new(path, 0, "belongs to no version: spec-data/<standard>/<version>/"))
            }
        }
    }
    for version in &versions {
        let license = tree.files.get(&format!("{version}/LICENSE.md"));
        if license.is_none_or(|text| text.trim().is_empty()) {
            let message =
                "has no LICENSE.md with its standard's copyright notice and license (spec 003 FR14)";
            findings.push(Finding::new(version, 0, message));
        }
    }
    (findings, versions.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(findings: Vec<Finding>) -> Vec<String> {
        findings.into_iter().map(|f| f.path).collect()
    }

    /// spec 002 FR2: shell and Python scripts are refused, by name and by their first line.
    #[test]
    fn scripts_are_refused() {
        let tree = Tree::of(&[
            ("tools/a.sh", "ls"),
            ("tools/b.py", "print()"),
            ("tools/c", "#!/bin/sh\nls"),
            ("tools/d", "#!/usr/bin/env python3\n"),
            ("tests/hashbang.js", "#!/usr/bin/env node\n"),
            ("xtask/src/other.rs", "#![allow(unused)]\n"),
            ("docs/a.md", "run `sh x`"),
        ]);
        assert_eq!(found(check(&tree)), ["tools/a.sh", "tools/b.py", "tools/c", "tools/d"]);
    }

    /// spec 003 FR5: every crate forbids `unsafe`, in each file that starts one.
    #[test]
    fn crates_forbid_unsafe_code() {
        let forbid = "#![forbid(unsafe_code)]\n";
        let tree = Tree::of(&[
            ("Cargo.toml", ""),
            ("crates/a/Cargo.toml", ""),
            ("crates/a/src/lib.rs", forbid),
            ("crates/a/src/main.rs", "fn main() {}"),
            ("crates/a/src/other.rs", ""),
            ("crates/a/src/bin/x.rs", ""),
            ("crates/a/tests/y.rs", "// #![forbid(unsafe_code)]"),
            ("crates/a/tests/data/z.rs", ""),
            ("crates/b/Cargo.toml", ""),
            ("crates/b/build.rs", ""),
        ]);
        let roots =
            ["crates/a/src/bin/x.rs", "crates/a/src/main.rs", "crates/a/tests/y.rs", "crates/b/build.rs"];
        assert_eq!(found(check(&tree)), roots);
    }

    /// spec 003 FR14: a version of a standard without its license is refused.
    #[test]
    fn spec_data_has_licenses() {
        let tree = Tree::of(&[
            ("spec-data/a/1/LICENSE.md", "Copyright"),
            ("spec-data/a/1/x.txt", ""),
            ("spec-data/a/2/x.txt", ""),
            ("spec-data/b/1/LICENSE.md", " "),
            ("spec-data/README.md", ""),
        ]);
        let (findings, versions) = check_spec_data(&tree);
        assert_eq!(found(findings), ["spec-data/README.md", "spec-data/a/2", "spec-data/b/1"]);
        assert_eq!(versions, 3);
    }
}
