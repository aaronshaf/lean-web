//! What each lane has written and read since some time (spec 006 FR14, FR15): `cargo xtask next --since <when>`. A lane's work is on its branch long before
//! it lands, so each branch is counted, by its own readers, as it was then and as it is now. A tree for each lane stays in `target/`, with what was built
//! there, and what a commit has is counted once.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context as _, Result, ensure};

use crate::coverage::{self, Listed, Listing, State, Texts, grouped};
use crate::lanes::{Lane, Lanes, Step};
use crate::repo::{self, Repo};
use crate::second_tree;
use crate::written::{Moved, by_name};

/// Where the branches of all lanes are, unless somebody says another place.
pub const REFS: &str = "refs/remotes/hub/";

/// What has landed.
const MAIN: &str = "origin/main";

/// Where the trees of the lanes are.
const TREES: &str = "target/lanes";

/// How many lanes are counted at once: each builds what its branch changes.
const AT_ONCE: usize = 8;

/// The time since which it is asked, or a commit that all are held to.
#[derive(Clone, Debug, PartialEq, Eq)]
enum When {
    Time(u64),
    Commit(String),
}

/// A lane's work: the branch that has it, the commit that this had then, and the one of now.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Work {
    branch: String,
    then: String,
    now: String,
}

/// `cargo xtask next --since <when>`: a table of all lanes that write texts.
pub fn since(repo: &Repo, lanes: &Lanes, texts: &Texts, when: &str, refs: &str) -> Result<String> {
    let clock = now()?;
    let when = When::of(repo, when, clock)?;
    let mut all = Vec::new();
    for (name, lane) in lanes.writing() {
        // One after the other, since git makes its working trees one at a time.
        second_tree::open(repo, &format!("{TREES}/{name}"))?;
        all.push((name, lane, Work::of(repo, refs, name, &when)?));
    }
    let minutes = match &when {
        When::Time(time) => clock.saturating_sub(*time) / 60,
        When::Commit(commit) => clock.saturating_sub(time_of(repo, commit)?) / 60,
    };
    let waiting = Mutex::new((0..all.len()).collect::<VecDeque<_>>());
    let rows = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for _ in 0..AT_ONCE.min(all.len()) {
            scope.spawn(|| {
                loop {
                    let next = waiting.lock().expect("no thread panicked").pop_front();
                    let Some(i) = next else { break };
                    let (name, lane, work) = &all[i];
                    let row = row(repo, name, lane, work, texts);
                    rows.lock().expect("no thread panicked").insert(i, row);
                }
            });
        }
    });
    let mut out = format!("In {minutes} minutes, by what is on each lane's branch:\n\n");
    out.push_str("| Lane | Writes | Written | Left out | Looked at | Found by a reader | Open again | Signed for others | To be written | Branch |\n|---|---|---|---|---|---|---|---|---|---|\n");
    let rows = rows.into_inner().expect("no thread panicked");
    for ((name, _, work), row) in all.iter().zip(rows.into_values()) {
        // One that cannot be counted says why, and the others are counted all the same.
        let row = row.unwrap_or_else(|why| {
            format!("not known: {} | | | | | | | ", format!("{why:#}").replace(['\n', '|'], " "))
        });
        let _ = writeln!(out, "| {name} | {row} | {} {} |", work.branch, &work.now[..10.min(work.now.len())]);
    }
    Ok(out)
}

/// The seconds since 1970.
fn now() -> Result<u64> {
    Ok(SystemTime::now().duration_since(UNIX_EPOCH).context("the clock is wrong")?.as_secs())
}

impl When {
    fn of(repo: &Repo, when: &str, clock: u64) -> Result<When> {
        let git = |args: &[&str]| repo::output(repo.command("git").args(args));
        if let Ok(commit) =
            git(&["rev-parse", "--verify", "--quiet", "--end-of-options", &format!("{when}^{{commit}}")])
        {
            return Ok(When::Commit(commit.trim().to_string()));
        }
        // Git reads `30 minutes ago` and `09:00`, and takes what is no time for now.
        let time = git(&["rev-parse", &format!("--since={when}")])?;
        let time: u64 = time
            .trim()
            .strip_prefix("--max-age=")
            .and_then(|time| time.parse().ok())
            .with_context(|| format!("`{when}` is no time"))?;
        ensure!(time + 60 <= clock, "`{when}` is no commit, and no time before now: `30 minutes ago`");
        Ok(When::Time(time))
    }
}

impl Work {
    /// The work of a lane is on `state/<lane>`, or else on the branch with the newest commit that says that it is the lane's. When all of that has landed, or there
    /// is none, it is what is on main.
    fn of(repo: &Repo, refs: &str, lane: &str, when: &When) -> Result<Work> {
        let git = |args: &[&str]| repo::output(repo.command("git").args(args));
        let format =
            "--format=%(objectname) %(refname) %(contents:trailers:key=Lane,valueonly,separator=%x2C)";
        let all = git(&["for-each-ref", "--sort=-committerdate", format, refs])?;
        let mut own = all.lines().filter_map(|line| {
            let mut words = line.splitn(3, ' ');
            Some((words.next()?, words.next()?, words.next().unwrap_or_default().trim()))
        });
        let state = format!("{refs}state/{lane}");
        let named = own.clone().find(|(_, name, _)| *name == state);
        let named = named.or_else(|| own.find(|(.., said)| *said == lane));
        let main = git(&["rev-parse", MAIN])?.trim().to_string();
        let is_new = |commit: &str| {
            repo::run(repo.command("git").args(["merge-base", "--is-ancestor", commit, MAIN])).map(|has| !has)
        };
        let (name, now) = match named {
            Some((commit, name, _)) if is_new(commit)? => (name.to_string(), commit.to_string()),
            _ => (format!("refs/remotes/{MAIN}"), main),
        };
        let then = match when {
            When::Commit(commit) => commit.clone(),
            When::Time(time) => match at(repo, &name, *time)? {
                Some(commit) => commit,
                // It was not there yet: all that it has beside main is new.
                None => git(&["merge-base", MAIN, &now])?.trim().to_string(),
            },
        };
        let branch = name.strip_prefix(refs).unwrap_or(&name).trim_start_matches("refs/remotes/").to_string();
        Ok(Work { branch, then, now })
    }
}

/// What a branch had at some time, as this checkout has seen it (git's log of a reference). None when it was not there.
fn at(repo: &Repo, name: &str, time: u64) -> Result<Option<String>> {
    let log = repo::output(repo.command("git").args([
        "log",
        "--walk-reflogs",
        "--date=unix",
        "--format=%H %gd",
        name,
        "--",
    ]))?;
    Ok(seen_at(&log, time))
}

/// The newest commit of such a log, `<hash> <name>@{<time>}` with the newest first, that was there at a time.
fn seen_at(log: &str, time: u64) -> Option<String> {
    let entries = log.lines().filter_map(|line| {
        let (commit, seen) = line.split_once(' ')?;
        Some((commit, seen.rsplit_once("@{")?.1.trim_end_matches('}').parse::<u64>().ok()?))
    });
    entries.into_iter().find(|(_, seen)| *seen <= time).map(|(commit, _)| commit.to_string())
}

fn time_of(repo: &Repo, commit: &str) -> Result<u64> {
    let time = repo::output(repo.command("git").args(["show", "--no-patch", "--format=%ct", commit]))?;
    time.trim().parse().context("a commit has a time")
}

/// The cells of a lane, from `Writes` to `To be written`.
fn row(repo: &Repo, name: &str, lane: &Lane, work: &Work, texts: &Texts) -> Result<String> {
    // The texts of its steps, by what this checkout knows of whose units these have, and by what the branch says of new ones.
    let is_own = |text: &str, subsystem: &str| lane.steps.iter().any(|step| step.is_for(text, subsystem));
    let known: BTreeSet<&str> =
        texts.names().filter(|(text, subsystem)| is_own(text, subsystem)).map(|(text, _)| text).collect();
    let is_asked = |text: &str, subsystem: &str| known.contains(text) || is_own(text, subsystem);
    let count = |commit: &str| coverage::listed_of(repo, &format!("{TREES}/{name}"), commit, &is_asked);
    let (then, now) = (count(&work.then)?, count(&work.now)?);
    let signed = signed(&readings(repo, &work.then)?, &readings(repo, &work.now)?, name);
    Ok(cells(&lane.steps, &then, &now, signed))
}

/// Its step now, and what has become of the units of all of its steps.
fn cells(steps: &[Step], then: &Listing, now: &Listing, signed: usize) -> String {
    let units =
        |all: &'_ Listing| steps.iter().flat_map(|step| step.units(&all.units)).cloned().collect::<Vec<_>>();
    let (old, new) = (units(then), units(now));
    let moved = Moved::of(&by_name(&old), &by_name(&new));
    let is_open = |unit: &&Listed| matches!(unit.state, State::ToWrite(_));
    let mut left =
        steps.iter().map(|step| (step, step.units(&now.units).into_iter().filter(is_open).count()));
    let at = left.find(|(_, left)| *left > 0);
    let (step, left) =
        at.map_or(("every unit is written".to_string(), 0), |(step, left)| (step.to_string(), left));
    let Moved { written, left_out, seen, taken, new, back, .. } = moved;
    let numbers = [written, left_out, seen, taken + new, back, signed, left].map(grouped);
    format!("{step} | {}", numbers.join(" | "))
}

/// The readings that a commit has, by their files: `<unit> <number> <lane>` in each line.
fn readings(repo: &Repo, commit: &str) -> Result<BTreeMap<String, String>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let files = git(&["ls-tree", "-r", "--name-only", commit])?;
    let is_one = |path: &&str| path.contains("spec-data/") && path.ends_with("/readings.txt");
    files
        .lines()
        .filter(is_one)
        .map(|path| Ok((path.to_string(), git(&["show", &format!("{commit}:{path}")])?)))
        .collect()
}

/// How many units a lane has signed that it had not: a line with its name that was not there, for the same unit as it was or for another one.
fn signed(then: &BTreeMap<String, String>, now: &BTreeMap<String, String>, lane: &str) -> usize {
    let own = |text: &str| -> BTreeSet<String> {
        let lines = text.lines().filter(|line| !line.starts_with('#'));
        lines.filter(|line| line.rsplit(' ').next() == Some(lane)).map(str::to_string).collect()
    };
    let count = |(path, text): (&String, &String)| {
        let old = then.get(path).map(|text| own(text)).unwrap_or_default();
        own(text).difference(&old).count()
    };
    now.iter().map(count).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 006 FR15, FR14: a lane's work is what `state/<lane>` has, or else the branch with the newest commit that names the lane, as long as that has not landed;
    /// and what it had at some time is what this checkout had seen of it then.
    #[test]
    fn a_lanes_work_is_on_its_branch() {
        let scratch = Scratch::new("rate");
        let repo = &scratch.0;
        let commit = |line: &str, message: &str| {
            scratch.commit(&[("a", Some(line))], message);
            scratch.git(&["rev-parse", "HEAD"]).trim().to_string()
        };
        let set = |name: &str, commit: &str| {
            scratch.git(&["update-ref", "--create-reflog", &format!("refs/remotes/{name}"), commit]);
        };
        let main = commit("1", "One");
        set("origin/main", &main);
        let wip = commit("2", "Two\n\nLane: gpu");
        set("hub/wip/gpu-types", &wip);
        let state = commit("3", "Three");
        set("hub/state/media", &state);
        let of = |lane: &str| Work::of(repo, REFS, lane, &When::Commit(main.clone())).unwrap();
        let work =
            |branch: &str, now: &str| Work { branch: branch.into(), then: main.clone(), now: now.into() };
        assert_eq!(of("gpu"), work("wip/gpu-types", &wip));
        assert_eq!(of("media"), work("state/media", &state));
        assert_eq!(of("net"), work("origin/main", &main));
        // What has landed is on main.
        set("origin/main", &wip);
        assert_eq!(of("gpu").branch, "origin/main");
        // The log of a branch, the newest first.
        let log =
            "ccc refs/remotes/hub/a@{300}\nbbb refs/remotes/hub/a@{200}\naaa refs/remotes/hub/a@{100}\n";
        let at = |time: u64| seen_at(log, time);
        assert_eq!(
            [at(99), at(100), at(250), at(300)],
            [None, Some("aaa".into()), Some("bbb".into()), Some("ccc".into())]
        );
        // A time is one of before now, and what is no time is refused, since git takes it for now.
        let clock = now().unwrap();
        assert_eq!(When::of(repo, "HEAD", clock).unwrap(), When::Commit(state));
        assert_eq!(When::of(repo, "@1700000000", clock).unwrap(), When::Time(1_700_000_000));
        assert!(When::of(repo, "nothing", clock).is_err());
    }

    /// spec 006 FR15: what a lane has signed since are the lines with its name that were not there, for whichever text.
    #[test]
    fn signatures_are_counted_by_lane() {
        let of = |files: &[(&str, &str)]| -> BTreeMap<String, String> {
            files.iter().map(|(path, text)| (path.to_string(), text.to_string())).collect()
        };
        let then = of(&[("a/readings.txt", "# unit number lane\n1 00ff wasm\n2 00aa check\n")]);
        let now = of(&[
            ("a/readings.txt", "# unit number lane\n1 00fe wasm\n2 00aa check\n3 00bb check\n"),
            ("b/readings.txt", "1 00cc wasm\n"),
        ]);
        assert_eq!(["wasm", "check", "gpu"].map(|lane| signed(&then, &now, lane)), [2, 1, 0]);
    }
}
