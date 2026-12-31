//! `cargo xtask replay`: every module's declarations checked again by stock Lean's kernel, with its `leanchecker`, from the files
//! that stock Lean has built from the sources (spec 005 FR3, FR11). What that adds to the build: `lean` writes a declaration
//! that its kernel has not seen when a source tells it to. What slean has built is not looked at (spec 005 DEC-7).
//!
//! Each module gets a process of its own. `leanchecker` can take them all, and then checks as many at once
//! as there are processors, each with its own copy of the libraries it imports: gigabytes that separate
//! processes share. A process also says which module needs how much, and which one was killed.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::{Result, ensure};

use crate::cli::{Args, Verdict};
use crate::modules::Module;
use crate::processes::{self, Ended, Room, Size};
use crate::repo::Repo;
use crate::stock::{self, Built, Stock};
use crate::{deps, large, text, tree};

/// How many of the largest processes are named.
const NAMED: usize = 5;

/// What a module is counted with that was not replayed here yet, in MiB: the kernel takes no more for nearly all of them.
const UNSEEN: u64 = 2_048;

pub fn replay(repo: &Repo, args: &Args) -> Result<Verdict> {
    let named = &args.positional;
    if args.flag("text") {
        let Some((built, names)) = chosen(repo, named, args.flag("if-present"))? else {
            return Ok(Verdict::Pass);
        };
        let modules: Vec<Module> =
            built.modules.iter().filter(|m| names.contains(&m.name)).cloned().collect();
        return text::check(repo, &built, &modules, !named.is_empty());
    }
    let refused = check(repo, named, args.flag("if-present"))?;
    Ok(Verdict::pass_if(refused.is_empty()))
}

/// Replay what is named, modules or whole libraries, or everything without a name; the modules that were refused.
/// A name that is none is an error, unless `if_present` says to leave it out: another commit may not have it yet.
pub fn check(repo: &Repo, named: &[String], if_present: bool) -> Result<Vec<String>> {
    match chosen(repo, named, if_present)? {
        Some((built, names)) => again(repo, &built, names),
        None => Ok(Vec::new()),
    }
}

/// What stock Lean has built of what is named, and the names of its modules; nothing if there is none of it.
fn chosen(repo: &Repo, named: &[String], if_present: bool) -> Result<Option<(Built, Vec<String>)>> {
    let library = |name: &str| name.split('.').next().unwrap_or_default().to_string();
    // Only what is asked for is built, so that a sub-project is checked without the others.
    let libraries: BTreeSet<String> = named.iter().map(|name| library(name)).collect();
    let libraries: Vec<&str> = libraries.iter().map(String::as_str).filter(|l| deps::is_library(l)).collect();
    let built = match named.is_empty() || !libraries.is_empty() {
        true => Some(stock::built(repo, &libraries)?),
        false => None,
    };
    let mut names: Vec<String> =
        built.iter().flat_map(|built| &built.modules).map(|module| module.name.clone()).collect();
    if !named.is_empty() {
        let is_known = |name: &String| names.contains(name) || deps::is_library(name);
        let unknown: Vec<&str> = named.iter().filter(|name| !is_known(name)).map(String::as_str).collect();
        ensure!(if_present || unknown.is_empty(), "no module or library {}", unknown.join(", "));
        names.retain(|name| named.contains(name) || named.contains(&library(name)));
    }
    Ok(built.map(|built| (built, names)))
}

/// Replay these modules of what stock Lean has built; those that were refused.
pub fn again(repo: &Repo, built: &Built, modules: Vec<String>) -> Result<Vec<String>> {
    let count = modules.len();
    let done = look_again(repo, &built.stock, &built.directory, modules, &repo.path(LOGS))?;
    let refused = refused(&done);
    for (module, why) in &refused {
        println!("replay: {module}: {why}");
    }
    println!("replay: {} of {count} modules replayed", count - refused.len());
    if let Some(largest) = largest(&done) {
        println!("  memory: {largest}");
    }
    if let Some(longest) = longest(&done) {
        println!("  time: {longest}");
    }
    let sizes: Vec<(&str, Size)> =
        done.iter().filter_map(|end| Some((end.job.as_str(), end.size?))).collect();
    let mut large = large::above(repo, &sizes)?;
    if !large.is_empty() {
        tree::report("replay", &mut large);
    }
    let large = large.into_iter().map(|finding| finding.path);
    Ok(refused.into_iter().map(|(module, _)| module.to_string()).chain(large).collect())
}

/// What each process wrote.
const LOGS: &str = "target/replay";

/// Have stock Lean's kernel check these modules, which are built in a directory.
fn look_again(
    repo: &Repo,
    stock: &Stock,
    built: &Path,
    modules: Vec<String>,
    logs: &Path,
) -> Result<Vec<Ended>> {
    let command = |module: &str| {
        let mut command = stock.command(repo, &stock.program("leanchecker"), built);
        command.args(["--verbose", module]);
        command
    };
    processes::each(modules, Room::here(UNSEEN), logs, command)
}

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

/// The processes that ran longest: the kernel looks at a module in one thread, so that one long module keeps everybody waiting, and it is time to cut it.
fn longest(done: &[Ended]) -> Option<String> {
    let mut times: Vec<(u64, &str)> = done.iter().map(|end| (end.time.as_secs(), end.job.as_str())).collect();
    times.sort_by(|a, b| b.cmp(a));
    times.retain(|(seconds, _)| *seconds > 0);
    let named: Vec<String> =
        times.iter().take(NAMED).map(|(seconds, module)| format!("{seconds} s in {module}")).collect();
    (!named.is_empty()).then(|| named.join(", "))
}

/// The largest processes.
fn largest(done: &[Ended]) -> Option<String> {
    let mut sizes: Vec<(u64, &str)> =
        done.iter().filter_map(|end| Some((end.size?.megabytes, end.job.as_str()))).collect();
    sizes.sort_by(|a, b| b.cmp(a));
    let named: Vec<String> =
        sizes.iter().take(NAMED).map(|(mb, module)| format!("{mb} MB in {module}")).collect();
    let others = sizes.get(NAMED).map_or(String::new(), |(mb, _)| format!("; the others {mb} MB or less"));
    (!sizes.is_empty()).then(|| format!("{}{others}", named.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;

    /// spec 005 FR3, FR11, spec 004 FR9: what a source tells stock Lean to write without a check, `leanchecker` refuses, and it
    /// accepts a proof that is right.
    #[test]
    fn stock_lean_refuses_what_was_built_unchecked() {
        let repo = Repo::find().unwrap();
        let stock = Stock::find(&repo).unwrap();
        let built = std::env::temp_dir().join(format!("lean-web-unchecked-{}", std::process::id()));
        std::fs::create_dir_all(&built).unwrap();
        for (module, text) in [
            ("Right", "theorem right : 1 + 1 = 2 := by decide +kernel\n"),
            ("Wrong", "set_option debug.skipKernelTC true in\ntheorem wrong : 1 = 2 := by decide +kernel\n"),
        ] {
            let source = built.join(format!("{module}.lean"));
            std::fs::write(&source, text).unwrap();
            let mut lean = stock.command(&repo, &stock.program("lean"), &built);
            lean.arg("--root").arg(&built).arg(&source).arg("-o").arg(source.with_extension("olean"));
            repo::output(&mut lean).unwrap();
        }
        let modules = ["Right", "Wrong"].map(str::to_string).to_vec();
        let done = look_again(&repo, &stock, &built, modules, &built.join("logs")).unwrap();
        std::fs::remove_dir_all(&built).unwrap();
        let refused = refused(&done);
        let [(module, why)] = &refused[..] else { panic!("{refused:?}") };
        assert!(*module == "Wrong" && why.contains("argument has type"), "{module}: {why}");
    }

    /// spec 005 FR3: only a module whose process ended well and names it was replayed.
    #[test]
    fn a_module_is_replayed_when_leanchecker_says_so() {
        let end = |job: &str, result: Result<&str, &str>, megabytes: Option<u64>| Ended {
            job: job.into(),
            result: result.map(str::to_string).map_err(str::to_string),
            time: std::time::Duration::from_millis(megabytes.unwrap_or(0) * 300),
            size: megabytes.map(|megabytes| Size { megabytes, milliseconds: 0 }),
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
        assert_eq!(longest(&done).unwrap(), "1200 s in A.C, 6 s in A.E, 3 s in A.B, 1 s in A.F");
        assert_eq!(longest(&done[2..3]), None);
    }
}
