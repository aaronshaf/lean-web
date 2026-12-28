//! `cargo xtask replay`: every module's declarations checked again by the kernel, from the built
//! files, with `leanchecker` of the pinned toolchain (spec 005 FR3).
//!
//! Each module gets a process of its own. `leanchecker` can take them all, and then checks as many at once
//! as there are processors, each with its own copy of the libraries it imports: gigabytes that separate
//! processes share. A process also says which module needs how much, and which one was killed.

use std::collections::BTreeSet;

use anyhow::{Result, ensure};

use crate::cli::{Args, Verdict};
use crate::deps;
use crate::lake;
use crate::modules;
use crate::processes::{self, Ended};
use crate::repo::Repo;

/// How many of the largest processes are named.
const NAMED: usize = 5;

/// What the kernel takes for the largest module, in MiB.
const LARGEST: u64 = 2_048;

pub fn replay(repo: &Repo, args: &Args) -> Result<Verdict> {
    let refused = check(repo, &args.positional, args.flag("if-present"))?;
    Ok(Verdict::pass_if(refused.is_empty()))
}

/// Replay what is named, modules or whole libraries, or everything without a name; the modules that were refused.
/// A name that is none is an error, unless `if_present` says to leave it out: another commit may not have it yet.
pub fn check(repo: &Repo, named: &[String], if_present: bool) -> Result<Vec<String>> {
    let library = |name: &str| name.split('.').next().unwrap_or_default().to_string();
    let modules = modules::after(repo, |repo| {
        // Only what is asked for is built, so that a sub-project is checked without the others.
        let libraries: BTreeSet<String> = named.iter().map(|name| library(name)).collect();
        let libraries: Vec<&str> =
            libraries.iter().map(String::as_str).filter(|l| deps::is_library(l)).collect();
        match !named.is_empty() && libraries.is_empty() {
            true => Ok(Verdict::Pass),
            false => lake::build_libraries(repo, &libraries),
        }
    })?;
    let mut names: Vec<String> = modules.into_iter().map(|module| module.name).collect();
    if !named.is_empty() {
        let is_known = |name: &String| names.contains(name) || deps::is_library(name);
        let unknown: Vec<&str> = named.iter().filter(|name| !is_known(name)).map(String::as_str).collect();
        ensure!(if_present || unknown.is_empty(), "no module or library {}", unknown.join(", "));
        names.retain(|name| named.contains(name) || named.contains(&library(name)));
    }
    let lean = lake::Lean::find(repo)?;
    let command = |module: &str| {
        let mut command = lean.command(repo, &lean.program("leanchecker"));
        command.args(["--verbose", module]);
        command
    };
    let count = names.len();
    let most = usize::try_from(processes::jobs(LARGEST))?;
    let done = processes::each(names, most, &repo.path(LOGS), command)?;
    let refused = refused(&done);
    for (module, why) in &refused {
        println!("replay: {module}: {why}");
    }
    println!("replay: {} of {count} modules replayed", count - refused.len());
    if let Some(largest) = largest(&done) {
        println!("  memory: {largest}");
    }
    Ok(refused.into_iter().map(|(module, _)| module.to_string()).collect())
}

/// What each process wrote.
const LOGS: &str = "target/replay";

/// The modules that were not replayed, and why. A process that ends well and does not name its module has
/// not looked at it, and one that names others too took the module's name for the beginning of theirs.
fn refused(done: &[Ended]) -> Vec<(&str, String)> {
    let mut refused = Vec::new();
    for end in done {
        match &end.result {
            Ok(text) => {
                let named: Vec<&str> =
                    text.lines().filter_map(|line| line.strip_prefix("replaying ")).collect();
                if !named.contains(&end.job.as_str()) {
                    refused.push((end.job.as_str(), "leanchecker did not look at it".to_string()));
                } else if named.len() > 1 {
                    let others = format!("leanchecker looked at {} modules with it", named.len() - 1);
                    refused.push((end.job.as_str(), others));
                }
            }
            Err(why) => refused.push((end.job.as_str(), why.clone())),
        }
    }
    refused.sort();
    refused
}

/// The largest processes.
fn largest(done: &[Ended]) -> Option<String> {
    let mut sizes: Vec<(u64, &str)> =
        done.iter().filter_map(|end| Some((end.megabytes?, end.job.as_str()))).collect();
    sizes.sort_by(|a, b| b.cmp(a));
    let named: Vec<String> =
        sizes.iter().take(NAMED).map(|(mb, module)| format!("{mb} MB in {module}")).collect();
    let others = sizes.get(NAMED).map_or(String::new(), |(mb, _)| format!("; the others {mb} MB or less"));
    (!sizes.is_empty()).then(|| format!("{}{others}", named.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 005 FR3: only a module whose process ended well and names it was replayed.
    #[test]
    fn a_module_is_replayed_when_leanchecker_says_so() {
        let end = |job: &str, result: Result<&str, &str>, megabytes| Ended {
            job: job.into(),
            result: result.map(str::to_string).map_err(str::to_string),
            megabytes,
        };
        let done = [
            end("A.B", Ok("replaying A.B\n"), Some(10)),
            end("A.C", Ok("replaying A.C.D\n"), Some(4000)),
            end("A.D", Ok(""), None),
            end("A.E", Err("killed by signal 9 (out of memory?)"), Some(20)),
            end("A.F", Ok("replaying A.F\nreplaying A.F.G\nreplaying A.F.H\n"), Some(5)),
        ];
        let not_looked = "leanchecker did not look at it";
        let killed = "killed by signal 9 (out of memory?)";
        let others = "leanchecker looked at 2 modules with it";
        let expected = [("A.C", not_looked), ("A.D", not_looked), ("A.E", killed), ("A.F", others)];
        assert_eq!(refused(&done), expected.map(|(module, why)| (module, why.to_string())));
        assert_eq!(largest(&done).unwrap(), "4000 MB in A.C, 20 MB in A.E, 10 MB in A.B, 5 MB in A.F");
        assert_eq!(largest(&done[2..3]), None);
    }
}
