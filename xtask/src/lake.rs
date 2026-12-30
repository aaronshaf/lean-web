//! Building the Lean side with Lake. The generated Lean is not committed, so every build starts by
//! writing it (spec 003 FR8).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::stock::{self, Stock, Toolchain};
use crate::{deps, generate, processes};

/// Every Lean library, warnings refused.
pub fn build_all(repo: &Repo) -> Result<Verdict> {
    build_libraries(repo, &[])
}

/// These Lean libraries, or all of them without one, warnings refused.
pub fn build_libraries(repo: &Repo, libraries: &[&str]) -> Result<Verdict> {
    lake(repo, STRICT, libraries)
}

/// How the checks build: warnings are refused.
const STRICT: &[&str] = &["--quiet", "--wfail"];

/// `cargo xtask build [<target>...]`: warnings are refused unless they are asked for.
pub fn build(repo: &Repo, args: &Args) -> Result<Verdict> {
    let targets: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    if args.flag("stock") {
        ensure!(!args.flag("allow-warnings"), "what judges the theorems takes no warnings");
        return stock::build(repo, &targets, args.flag("from-nothing"));
    }
    ensure!(!args.flag("from-nothing"), "`--from-nothing` is for `--stock`");
    let also: BTreeSet<&str> = args.values("also").iter().map(String::as_str).collect();
    if args.flag("both") {
        ensure!(!args.flag("allow-warnings"), "what judges the theorems takes no warnings");
        // Without a library, nothing is judged, and only what is asked for by name is built.
        return match args.flag("no-library") {
            true => lake(repo, STRICT, &also.into_iter().collect::<Vec<_>>()),
            false => build_both(repo, &targets, &also),
        };
    }
    ensure!(also.is_empty() && !args.flag("no-library"), "`--also` and `--no-library` are for `--both`");
    let options: &[&str] = if args.flag("allow-warnings") { &[] } else { &["--wfail"] };
    lake(repo, options, &targets)
}

/// `lake build`, on Lean generated just now: as much of it as these targets need.
pub fn lake(repo: &Repo, options: &[&str], targets: &[&str]) -> Result<Verdict> {
    if generate::write_for(repo, targets)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    build_generated(repo, options, targets, threads())
}

/// slean builds these modules and what they import, on the generated Lean that there is.
pub fn build_modules(repo: &Repo, modules: &BTreeSet<String>) -> Result<Verdict> {
    if modules.is_empty() {
        return Ok(Verdict::Pass);
    }
    let targets: Vec<String> = modules.iter().map(|module| format!("+{module}")).collect();
    let targets: Vec<&str> = targets.iter().map(String::as_str).collect();
    build_generated(repo, STRICT, &targets, threads())
}

/// Both Leans build these libraries, or all of them without one, on Lean generated just now. They do it at the same time, with half
/// of the threads each, where there are enough: a landing waits for both. slean needs less time, and builds the programs too that
/// the landing runs after that.
pub fn build_both(repo: &Repo, libraries: &[&str], programs: &BTreeSet<&str>) -> Result<Verdict> {
    if generate::write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let stock = Stock::find(repo)?;
    let targets = with_programs(repo, libraries, programs)?;
    let targets: Vec<&str> = targets.iter().map(String::as_str).collect();
    let slean = |threads| build_generated(repo, STRICT, &targets, threads);
    let stock = |threads| Ok(Verdict::pass_if(stock.build(repo, libraries, threads)?));
    let (slean, stock) = both(threads(), slean, stock);
    let mut good = true;
    for (whose, (verdict, time)) in [("slean", slean), ("stock Lean", stock)] {
        let is_built = verdict.with_context(|| format!("the build of {whose}"))? == Verdict::Pass;
        println!("{whose}: {} in {:.1} s", if is_built { "built" } else { "NOT built" }, time.as_secs_f64());
        good &= is_built;
    }
    Ok(Verdict::pass_if(good))
}

/// The names for one call of Lake that builds these libraries, or all of them without one, and these programs: a program's modules
/// are compiled then while other modules are still built.
fn with_programs(repo: &Repo, libraries: &[&str], programs: &BTreeSet<&str>) -> Result<Vec<String>> {
    let mut targets = or_all(repo, libraries)?;
    if targets.is_empty() && !programs.is_empty() {
        // Lake builds everything for no name, and has no name for everything.
        targets = everything(repo)?;
    }
    targets.extend(programs.iter().map(|program| program.to_string()));
    Ok(targets)
}

/// With fewer threads than this, one build comes after the other: two at once need more memory than there is then.
const ENOUGH_FOR_BOTH: u64 = 16;

/// Run two builds with this many threads together, and say how each ended and how long it took.
fn both<A: Send, B: Send>(
    threads: u64,
    one: impl FnOnce(u64) -> A + Send,
    other: impl FnOnce(u64) -> B + Send,
) -> ((A, Duration), (B, Duration)) {
    fn timed<T>(threads: u64, build: impl FnOnce(u64) -> T) -> (T, Duration) {
        let started = Instant::now();
        (build(threads), started.elapsed())
    }
    if threads < ENOUGH_FOR_BOTH {
        return (timed(threads, one), timed(threads, other));
    }
    let half = threads / 2;
    std::thread::scope(|scope| {
        let other = scope.spawn(move || timed(half, other));
        (timed(half, one), other.join().expect("no thread panicked"))
    })
}

/// These libraries, or for none of them what Lake is asked for to build all that can be made here: nothing, for which it builds everything,
/// unless some are made from a text that nobody can fetch. Those are here with their text, and in no build that has no names.
pub fn or_all(repo: &Repo, libraries: &[&str]) -> Result<Vec<String>> {
    let by_hand = if libraries.is_empty() { generate::made_by_hand_here(repo)? } else { BTreeSet::new() };
    let mut names: Vec<String> = libraries.iter().map(|library| library.to_string()).collect();
    if !by_hand.is_empty() {
        names.extend(everything(repo)?.into_iter().chain(by_hand));
    }
    Ok(names)
}

/// What Lake builds when it is given no name, by name.
fn everything(repo: &Repo) -> Result<Vec<String>> {
    let lakefile = std::fs::read_to_string(repo.path("lakefile.toml")).context("reading lakefile.toml")?;
    let targets = deps::default_targets(&lakefile.parse().context("reading lakefile.toml")?);
    ensure!(!targets.is_empty(), "lakefile.toml has no `defaultTargets`");
    Ok(targets)
}

/// slean's build of what is there, with this many threads.
fn build_generated(repo: &Repo, options: &[&str], targets: &[&str], threads: u64) -> Result<Verdict> {
    let targets = or_all(repo, targets)?;
    let pinned = Toolchain::pinned(repo)?;
    leave_no_others(&repo.path(BUILD), &pinned.program("lean"))?;
    let mut command = pinned.lake(repo, threads);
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

/// How many threads a build may have: as many as the memory that there is lets it, unless the environment says how many.
pub fn threads() -> u64 {
    let said = std::env::var(THREADS).ok().and_then(|number| number.trim().parse().ok());
    said.unwrap_or_else(|| processes::jobs(MODULE))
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
    use std::sync::{Condvar, Mutex};

    use super::*;

    /// spec 002 FR10, spec 004 FR10: the two builds of a landing go at the same time where there are threads for both, which they
    /// share, and one after the other where there are not.
    #[test]
    fn both_leans_build_at_once_where_there_is_room() {
        for (threads, each, is_at_once) in [(160, 80, true), (16, 8, true), (15, 15, false), (1, 1, false)] {
            // How many have started, how many are going, and whether two were at the same time.
            let builds = Mutex::new((0, 0, false));
            let other_is_there = Condvar::new();
            let build = |threads: u64| {
                let mut state = builds.lock().unwrap();
                state.0 += 1;
                state.1 += 1;
                state.2 |= state.1 == 2;
                other_is_there.notify_all();
                if is_at_once {
                    // It is not over before the other one has started.
                    let long = Duration::from_secs(60);
                    state = other_is_there.wait_timeout_while(state, long, |state| state.0 < 2).unwrap().0;
                } else {
                    drop(state);
                    std::thread::sleep(Duration::from_millis(50));
                    state = builds.lock().unwrap();
                }
                state.1 -= 1;
                threads
            };
            let ((one, first), (other, second)) = both(threads, build, build);
            assert_eq!((one, other), (each, each), "{threads}");
            assert_eq!(builds.into_inner().unwrap(), (2, 0, is_at_once), "{threads}");
            // Each says how long it took itself.
            assert!(is_at_once || first.min(second) >= Duration::from_millis(50), "{first:?}, {second:?}");
        }
    }

    /// spec 004 FR10: with programs, a build of everything names each library of the lakefile, and one of some names only those.
    #[test]
    fn everything_is_named_beside_programs() {
        let repo = Repo::find().unwrap();
        let named = |libraries: &[&str], programs: &[&str]| {
            with_programs(&repo, libraries, &programs.iter().copied().collect()).unwrap()
        };
        assert_eq!(named(&["Net"], &["b", "a"]), ["Net", "a", "b"]);
        assert_eq!(named(&["Net"], &[]), ["Net"]);
        // Whether a text that nobody can fetch is here decides about the libraries made from it.
        let by_hand = |only: bool| {
            let modules = crate::modules::load(&repo).unwrap();
            let all =
                generate::made_by_hand(&repo, &crate::tree::Tree::load(&repo).unwrap(), &modules).unwrap();
            if only { generate::made_by_hand_here(&repo).unwrap() } else { all }
        };
        assert_eq!(named(&[], &[]).is_empty(), by_hand(true).is_empty());
        let lakefile: toml::Table =
            std::fs::read_to_string(repo.path("lakefile.toml")).unwrap().parse().unwrap();
        let libraries = lakefile["lean_lib"].as_array().unwrap();
        let every = named(&[], &["a"]);
        let not_here = by_hand(false).difference(&by_hand(true)).count();
        assert_eq!(every.len(), libraries.len() - not_here + 1);
        for library in libraries {
            let name = library["name"].as_str().unwrap();
            assert!(every.iter().any(|own| own == name) || by_hand(false).contains(name), "{library}");
        }
    }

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
