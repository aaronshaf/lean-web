//! Building the Lean side with Lake. The generated Lean is not committed, so every build starts by
//! writing it (spec 003 FR8).

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::stock::{self, Toolchain};
use crate::{generate, processes};

/// Every Lean library, warnings refused.
pub fn build_all(repo: &Repo) -> Result<Verdict> {
    build_libraries(repo, &[])
}

/// These Lean libraries, or all of them without one, warnings refused.
pub fn build_libraries(repo: &Repo, libraries: &[&str]) -> Result<Verdict> {
    lake(repo, &["--quiet", "--wfail"], libraries)
}

/// `cargo xtask build [<target>...]`: warnings are refused unless they are asked for.
pub fn build(repo: &Repo, args: &Args) -> Result<Verdict> {
    let targets: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    if args.flag("stock") {
        ensure!(!args.flag("allow-warnings"), "what judges the theorems takes no warnings");
        return stock::build(repo, &targets, args.flag("from-nothing"));
    }
    ensure!(!args.flag("from-nothing"), "`--from-nothing` is for `--stock`");
    let options: &[&str] = if args.flag("allow-warnings") { &[] } else { &["--wfail"] };
    lake(repo, options, &targets)
}

/// `lake build`, on Lean generated just now.
pub fn lake(repo: &Repo, options: &[&str], targets: &[&str]) -> Result<Verdict> {
    if generate::write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let pinned = Toolchain::pinned(repo)?;
    leave_no_others(&repo.path(BUILD), &pinned.program("lean"))?;
    let mut command = pinned.lake(repo);
    // slean keeps a module in a file of its own form. With this it also writes the files that stock Lean writes, which
    // `compare-builds` reads (spec 005 FR11).
    command.env("SLEAN_PACK", "0").arg("build").args(options).args(targets);
    if !repo::run(&mut command)? {
        return Ok(Verdict::Fail);
    }
    ensure_its_own(&repo.path(BUILD), &pinned.program("lean"))?;
    Ok(Verdict::Pass)
}

/// Remove what is built when another Lean has built some of it. Lake takes slean and stock Lean of one version for the same, for
/// both say the same commit of Lean, and builds nothing again when it is the other one's turn.
pub fn leave_no_others(build: &Path, lean: &Path) -> Result<()> {
    let others = built_by_others(build, lean)?;
    if !others.is_empty() {
        println!(
            "everything is built again: another Lean than {} has built {} modules",
            lean.display(),
            others.len()
        );
        std::fs::remove_dir_all(build).with_context(|| format!("removing {}", build.display()))?;
    }
    Ok(())
}

/// Every module there is was built by this Lean.
pub fn ensure_its_own(build: &Path, lean: &Path) -> Result<()> {
    let others = built_by_others(build, lean)?;
    let Some(first) = others.first() else { return Ok(()) };
    bail!(
        "{} does not say that {} has built the module, and {} others neither",
        first.display(),
        lean.display(),
        others.len() - 1
    )
}

/// The modules that this Lean has not built, by the traces that Lake keeps beside them, which have the command.
fn built_by_others(build: &Path, lean: &Path) -> Result<Vec<PathBuf>> {
    let mut others = Vec::new();
    let mut open = vec![build.join(MODULES)];
    open.retain(|directory| directory.is_dir());
    while let Some(directory) = open.pop() {
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let path = entry?.path();
            if path.is_dir() {
                open.push(path);
            } else if path.extension().is_some_and(|extension| extension == "trace") {
                let text =
                    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                if !is_built_by(&text, lean) {
                    others.push(path);
                }
            }
        }
    }
    others.sort();
    Ok(others)
}

/// Whether one of the command lines that a trace of Lake's has starts this program.
fn is_built_by(trace: &str, lean: &Path) -> bool {
    let trace: serde_json::Value = serde_json::from_str(trace).unwrap_or_default();
    let messages = trace.get("log").and_then(serde_json::Value::as_array).into_iter().flatten();
    let program = format!(" {} ", lean.display());
    let is_its_own = |message: &serde_json::Value| {
        message.get("message").and_then(serde_json::Value::as_str).is_some_and(|text| text.contains(&program))
    };
    messages.into_iter().any(is_its_own)
}

/// Let a program of Lean's take no more threads than the memory that there is lets it, unless the environment says how many.
pub fn limit(command: &mut Command) {
    if std::env::var_os(THREADS).is_none() {
        command.env(THREADS, processes::jobs(MODULE).to_string());
    }
}

/// Where Lake puts what it builds, and where the modules are in it.
pub const BUILD: &str = ".lake/build";
pub const MODULES: &str = "lib/lean";

/// The most threads of Lean's: slean builds in one process, as many modules at once as it has threads and memory for.
pub const THREADS: &str = "LEAN_NUM_THREADS";

/// The memory that one more thread may take, in MiB. All of the workspace takes 2.2 GB with one, 3.9 GB with four and 5.9 GB
/// with as many as there are (Dec 28 2026).
const MODULE: u64 = 1_536;

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR3, spec 005 FR11: what another Lean has built is found by its trace, and so is what nobody says the Lean of;
    /// then nothing of that build stays.
    #[test]
    fn modules_that_another_lean_has_built_are_found() {
        let build = std::env::temp_dir().join(format!("lean-web-traces-{}", std::process::id()));
        let modules = build.join(MODULES);
        std::fs::create_dir_all(modules.join("A")).unwrap();
        let trace = |lean: &str| {
            let command =
                format!(".> LEAN_PATH=/w/.lake/build/lib/lean {lean} /w/lean/A/B.lean -o /w/B.olean --json");
            serde_json::json!({"log": [{"message": command, "level": "trace"}], "depHash": "0"}).to_string()
        };
        let (slean, stock) = ("/t/slean/bin/lean", "/t/lean4/bin/lean");
        for (name, text) in [
            ("A.trace", trace(slean)),
            ("A/B.trace", trace(stock)),
            ("A/C.trace", "{\"log\": []}".to_string()),
            ("A/D.trace", "cut off".to_string()),
            ("A/D.olean", trace(stock)),
        ] {
            std::fs::write(modules.join(name), text).unwrap();
        }
        let found = |lean: &str| -> Vec<String> {
            let others = built_by_others(&build, Path::new(lean)).unwrap();
            others.iter().map(|path| path.strip_prefix(&modules).unwrap().display().to_string()).collect()
        };
        assert_eq!(found(slean), ["A/B.trace", "A/C.trace", "A/D.trace"]);
        assert_eq!(found(stock), ["A/C.trace", "A/D.trace", "A.trace"]);
        assert_eq!(found("/t/slean/bin").len(), 4);
        for name in ["A/B.trace", "A/C.trace", "A/D.trace"] {
            std::fs::remove_file(modules.join(name)).unwrap();
        }
        leave_no_others(&build, Path::new(slean)).unwrap();
        assert!(modules.join("A/D.olean").is_file() && ensure_its_own(&build, Path::new(slean)).is_ok());
        assert!(ensure_its_own(&build, Path::new(stock)).is_err());
        leave_no_others(&build, Path::new(stock)).unwrap();
        assert!(!build.exists() && ensure_its_own(&build, Path::new(stock)).is_ok());
    }
}
