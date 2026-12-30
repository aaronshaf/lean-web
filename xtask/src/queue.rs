//! `cargo xtask queue`: the hand-offs that somebody has read and that `main` does not have, and how long each has waited (spec 007 FR1). With
//! `--take` all of them come onto the newest `main` in this checkout, to be checked and pushed as one batch.

use std::collections::{BTreeMap, BTreeSet};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::commits;
use crate::repo::{self, Repo};

/// Where the branches of all lanes are.
pub const REFS: &str = "refs/remotes/hub/";

/// What lands goes onto this.
const MAIN: &str = "origin/main";

/// The longest that a hand-off waits after it was read (spec 007 DEC-7).
const LONGEST: u64 = 30;

/// A commit. A rebase gives it another hash; it is the same one by when it was written.
#[derive(Clone, Debug)]
struct Commit {
    hash: String,
    subject: String,
    written: u64,
}

impl Commit {
    /// Those in this range, the oldest first.
    fn all(repo: &Repo, range: &str) -> Result<Vec<Commit>> {
        let log = ["log", "--reverse", "--no-merges", "--format=%h%x00%at%x00%s", range];
        let log = repo::output(repo.command("git").args(log))?;
        let read = |line: &str| {
            let [hash, written, subject] = line.splitn(3, '\0').collect::<Vec<_>>()[..] else { return None };
            Some(Commit { hash: hash.into(), subject: subject.into(), written: written.parse().ok()? })
        };
        log.lines().map(|line| read(line).with_context(|| format!("`{line}` is no commit"))).collect()
    }
}

/// Commits to look others up in.
struct All {
    /// The hashes of those with a name.
    names: BTreeMap<String, Vec<String>>,
    times: BTreeSet<u64>,
}

impl All {
    fn of(commits: &[Commit]) -> All {
        let mut names: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for Commit { subject, hash, .. } in commits {
            names.entry(subject.clone()).or_default().push(hash.clone());
        }
        All { names, times: commits.iter().map(|own| own.written).collect() }
    }

    /// Whether they have this commit, or another version of it: one that was written at the same time, whatever it is called now, or one with its
    /// name that changes the same.
    fn have(&self, repo: &Repo, commit: &Commit) -> Result<bool> {
        if self.times.contains(&commit.written) {
            return Ok(true);
        }
        let own = changes(repo, &commit.hash)?;
        for other in self.names.get(&commit.subject).into_iter().flatten() {
            if changes(repo, other)? == own {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// One with its name that changes something else: a person has to say whether it is that one.
    fn named(&self, commit: &Commit) -> Option<&String> {
        self.names.get(&commit.subject)?.last()
    }
}

/// What a commit changes, whatever stands around it: the lines that it adds and removes in each file.
fn changes(repo: &Repo, hash: &str) -> Result<Vec<String>> {
    let show = ["show", "--format=", "--no-renames", "--unified=0", hash];
    let diff = repo::output(repo.command("git").args(show))?;
    let is_change = |line: &&str| line.starts_with(['+', '-']);
    Ok(diff.lines().filter(is_change).map(str::to_string).collect())
}

/// A branch that somebody has read, with what `main` does not have of it.
#[derive(Debug)]
struct HandOff {
    branch: String,
    commits: Vec<Commit>,
    /// When its last commit was made as it is now: whoever puts `Read-by` in makes it again.
    since: u64,
    /// What its messages say of who has read it.
    readers: BTreeSet<String>,
    /// The commits that nobody has read, by their messages.
    unread: Vec<String>,
    /// What the messages say of readers who have read only a part.
    parts: BTreeSet<String>,
    /// Its commits that have the name of another one on `main`, each with that one.
    named: Vec<(String, String)>,
}

/// Whether a line about a reader says that something was not read.
fn is_a_part(text: &str) -> bool {
    let text = text.to_lowercase();
    ["but for", "all but", "except", "a part of", "nobody", "not read"].iter().any(|what| text.contains(what))
}

/// What waits, the longest first. A branch whose commits another one has too is no hand-off of its own.
fn waiting(repo: &Repo, refs: &str) -> Result<Vec<HandOff>> {
    let there = All::of(&Commit::all(repo, MAIN)?);
    let format = "--format=%(refname)%00%(committerdate:unix)%00%(contents)%01";
    let list = repo::output(repo.command("git").args(["for-each-ref", format, refs]))?;
    let mut found: Vec<HandOff> = Vec::new();
    for entry in list.split('\u{1}').map(str::trim_start).filter(|entry| !entry.is_empty()) {
        let [name, since, message] = entry.splitn(3, '\0').collect::<Vec<_>>()[..] else { continue };
        if commits::read_by(message).is_empty() {
            continue;
        }
        let commits = Commit::all(repo, &format!("{MAIN}..{name}"))?;
        let mut left = Vec::new();
        for own in commits {
            if !there.have(repo, &own)? {
                left.push(own);
            }
        }
        let commits = left;
        if commits.is_empty() {
            continue;
        }
        let (mut readers, mut unread) = (BTreeSet::new(), Vec::new());
        for commit in &commits {
            let show = ["show", "--no-patch", "--format=%B", &commit.hash];
            let own = commits::read_by(&repo::output(repo.command("git").args(show))?);
            if own.is_empty() {
                unread.push(commit.hash.clone());
            }
            readers.extend(own);
        }
        let branch = name.strip_prefix(refs).unwrap_or(name).to_string();
        let since = since.parse().with_context(|| format!("when {name} was made"))?;
        let parts = readers.iter().filter(|text| is_a_part(text)).cloned().collect();
        let of_name = |own: &Commit| Some((own.hash.clone(), there.named(own)?.clone()));
        let named = commits.iter().filter_map(of_name).collect();
        found.push(HandOff { branch, commits, since, readers, unread, parts, named });
    }
    // The newest version of what several branches have.
    found.sort_by_key(|own| std::cmp::Reverse((own.commits.len(), own.since)));
    let mut whole: Vec<HandOff> = Vec::new();
    for own in found {
        let mut is_in = false;
        for other in &whole {
            let all = All::of(&other.commits);
            let has = own.commits.iter().map(|commit| all.have(repo, commit)).collect::<Result<Vec<_>>>()?;
            is_in |= has.into_iter().all(|has| has);
        }
        if !is_in {
            whole.push(own);
        }
    }
    whole.sort_by_key(|own| own.since);
    Ok(whole)
}

pub fn queue(repo: &Repo, args: &Args) -> Result<Verdict> {
    let waiting = waiting(repo, args.value("refs").unwrap_or(REFS))?;
    let now = SystemTime::now().duration_since(UNIX_EPOCH).context("the clock is wrong")?.as_secs();
    let main = repo::output(repo.command("git").args(["rev-parse", "--short", MAIN]))?;
    println!("queue: {} hand-offs are read and not on {MAIN} ({}):", waiting.len(), main.trim());
    let mut is_late = false;
    for HandOff { branch, commits, since, readers, unread, parts, named } in &waiting {
        let minutes = now.saturating_sub(*since) / 60;
        is_late |= minutes > LONGEST;
        let late = if minutes > LONGEST { format!(", OVER THE {LONGEST} MINUTES") } else { String::new() };
        let last = commits.last().context("a hand-off has a commit")?;
        println!(
            "- {branch} {}, {minutes} min{late}: {} commits, the last: {}",
            last.hash,
            commits.len(),
            last.subject
        );
        println!("  read by {}", readers.iter().map(|who| short(who)).collect::<Vec<_>>().join("; "));
        for part in parts {
            println!("  read ONLY IN PART, so `--take` leaves it out unless it is named: {part}");
        }
        for (own, other) in named {
            println!(
                "  {own} has the name of {other} on {MAIN}, and changes something else: is it that one?"
            );
        }
        if !unread.is_empty() {
            println!("  NOBODY has read {}, so it cannot land yet", unread.join(", "));
        }
    }
    if !args.flag("take") {
        ensure!(args.positional.is_empty(), "names are for `--take`");
        return Ok(Verdict::pass_if(!is_late));
    }
    let is_there = |name: &&String| waiting.iter().any(|own| own.branch == **name);
    if let Some(name) = args.positional.iter().find(|name| !is_there(name)) {
        bail!("`{name}` is none of these");
    }
    let is_named = |own: &HandOff| args.positional.contains(&own.branch);
    let (asked, open): (Vec<_>, Vec<_>) = waiting.into_iter().partition(|own| match args.positional[..] {
        [] => own.parts.is_empty() && own.named.is_empty(),
        _ => is_named(own),
    });
    for own in open.iter().filter(|_| args.positional.is_empty()) {
        println!("- LEFT OUT, until somebody names it: {}", own.branch);
    }
    let verdict = take(repo, asked)?;
    Ok(Verdict::pass_if(verdict == Verdict::Pass && (open.is_empty() || !args.positional.is_empty())))
}

/// The first words of what a message says of its reader.
fn short(text: &str) -> String {
    const MOST: usize = 60;
    match text.char_indices().nth(MOST) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_string(),
    }
}

/// Put them onto the newest `main` here, the one that has waited longest first. One that does not fit is left out, and its lane puts it onto `main`.
fn take(repo: &Repo, waiting: Vec<HandOff>) -> Result<Verdict> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    ensure!(git(&["status", "--porcelain"])?.is_empty(), "there are changes here that are in no commit");
    let before = git(&["rev-parse", "--abbrev-ref", "HEAD"])?;
    if before.trim() != "HEAD" {
        println!("queue: this checkout was on the branch `{}`, which stays as it is", before.trim());
    }
    git(&["checkout", "--quiet", "--detach", MAIN])?;
    let (mut taken, mut left) = (Vec::new(), Vec::new());
    for own in waiting {
        if !own.unread.is_empty() {
            left.push(format!("{}: nobody has read {}", own.branch, own.unread.join(", ")));
            continue;
        }
        let before = git(&["rev-parse", "HEAD"])?;
        let mut pick = repo.command("git");
        // One that changes nothing any more is on `main` under another name.
        pick.args(["cherry-pick", "--empty=drop"]).args(own.commits.iter().map(|commit| &commit.hash));
        match repo::output(&mut pick) {
            Ok(_) => taken.push(own.branch),
            Err(_) => {
                let files = git(&["diff", "--name-only", "--diff-filter=U"])?;
                git(&["cherry-pick", "--abort"])?;
                git(&["reset", "--quiet", "--hard", before.trim()])?;
                left.push(format!(
                    "{}: does not fit onto {MAIN} with what is taken before it: {}",
                    own.branch,
                    files.lines().collect::<Vec<_>>().join(", ")
                ));
            }
        }
    }
    let count = git(&["rev-list", "--count", &format!("{MAIN}..HEAD")])?;
    println!(
        "queue: {} commits of {} hand-offs are on {MAIN} here: {}",
        count.trim(),
        taken.len(),
        taken.join(", ")
    );
    left.iter().for_each(|why| println!("- LEFT OUT: {why}"));
    if !taken.is_empty() {
        println!(
            "next: `cargo xtask full-check --landing --base {MAIN}` and `cargo xtask public-check`, and then the push"
        );
    }
    Ok(Verdict::pass_if(left.is_empty()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli;
    use crate::repo::Scratch;

    /// spec 007 FR1: everything that somebody has read, and that is not on `main`, is in the queue, the oldest first, and one batch takes all of it that
    /// fits. What `main` has under another hash is not, nor what nobody has read, nor a branch that another one has whole.
    #[test]
    fn land_queue_batches_what_is_ready() {
        let scratch = Scratch::new("queue");
        let repo = &scratch.0;
        let git = |args: &[&str]| scratch.git(args);
        // Commits that are made one after the other are written a minute apart, as those of people are.
        let clock = std::cell::Cell::new(1_798_600_000_u64);
        let commit = |file: &str, line: &str, message: &str| {
            std::fs::write(repo.path(file), format!("{line}\n")).unwrap();
            git(&["add", "--all"]);
            clock.set(clock.get() + 60);
            let at = format!("@{} +0000", clock.get());
            let set = [format!("GIT_AUTHOR_DATE={at}"), format!("GIT_COMMITTER_DATE={at}")];
            let mut command = std::process::Command::new("env");
            command.args(set).args(["git", "-c", "user.name=T", "-c", "user.email=t@example.org"]);
            command.args(["commit", "--quiet", "--message", message]).current_dir(&repo.root);
            repo::output(&mut command).unwrap();
        };
        let has = |branch: &str| {
            git(&["update-ref", &format!("{REFS}{branch}"), "HEAD"]);
        };
        let lands = || {
            git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        };
        let on_main = || {
            git(&["checkout", "--quiet", "--detach", MAIN]);
        };
        commit("a", "main", "One\n\nRead-by: a");
        lands();
        // Two commits, of which another branch has the first.
        commit("b", "b", "Two\n\nRead-by: fonts, all of it");
        has("dev/part");
        commit("c", "c", "Three\n\nRead-by: crypto");
        has("dev/whole");
        for (branch, message, file) in [
            ("dev/other", "Four\n\nRead-by: net", "d"),
            ("wip/open", "Five\n\nRead-by: nobody yet (written by net)", "e"),
            ("wip/silent", "Six", "f"),
            // It has a line that `dev/whole` has otherwise.
            ("dev/against", "Seven\n\nRead-by: gpu", "c"),
            ("dev/landed", "Eight\n\nRead-by: gpu", "g"),
            ("dev/renamed", "Nine\n\nRead-by: gpu", "h"),
            ("dev/written-again", "Ten\n\nRead-by: gpu", "i"),
            // The next piece of something, under the name that the first one had.
            ("dev/same-name", "One\n\nRead-by: gpu", "l"),
            ("dev/in-part", "Fourteen\n\nRead-by: check, but for the lines of a PDF", "m"),
        ] {
            on_main();
            commit(file, branch, message);
            has(branch);
        }
        // Three of them landed: one as it was, one with another name, and one that was written anew.
        on_main();
        commit("k", "main", "Eleven\n\nRead-by: a");
        git(&["cherry-pick", &format!("{REFS}dev/landed")]);
        git(&["cherry-pick", &format!("{REFS}dev/renamed")]);
        git(&["commit", "--quiet", "--amend", "--message", "Nine, as it is called now\n\nRead-by: gpu"]);
        commit("i", "dev/written-again", "Ten\n\nRead-by: gpu");
        lands();
        // Two commits, and nobody has read the first.
        commit("j", "i", "Twelve");
        commit("j", "j", "Thirteen\n\nRead-by: net");
        has("dev/half");
        let names = || -> Vec<(String, usize, usize)> {
            let of = |own: HandOff| (own.branch, own.commits.len(), own.unread.len());
            waiting(repo, REFS).unwrap().into_iter().map(of).collect()
        };
        let of = |name: &str, commits, unread| (name.to_string(), commits, unread);
        let all = [
            of("dev/whole", 2, 0),
            of("dev/other", 1, 0),
            of("dev/against", 1, 0),
            of("dev/same-name", 1, 0),
            of("dev/in-part", 1, 0),
            of("dev/half", 2, 1),
        ];
        assert_eq!(names(), all);
        let asked = |of: &dyn Fn(&HandOff) -> bool| -> Vec<String> {
            let own = waiting(repo, REFS).unwrap().into_iter().filter(|own| of(own));
            own.map(|own| own.branch).collect()
        };
        assert_eq!(asked(&|own| !own.named.is_empty()), ["dev/same-name"]);
        assert_eq!(asked(&|own| !own.parts.is_empty()), ["dev/in-part"]);
        // What has waited longest goes first, so the other one of the two that do not fit together is left for its lane.
        let run = |names: &[&str]| {
            let line: Vec<String> =
                ["queue", "--take"].iter().chain(names).map(ToString::to_string).collect();
            let Ok(cli::Request::Run(command, args)) = cli::parse(crate::COMMANDS, &line) else {
                panic!("{line:?}")
            };
            (command.run)(repo, &args).unwrap()
        };
        assert_eq!(run(&[]), Verdict::Fail);
        assert_eq!(git(&["log", "--format=%s", &format!("{MAIN}..HEAD")]), "Four\nThree\nTwo\n");
        assert!(git(&["status", "--porcelain"]).is_empty());
        lands();
        // Who names one has seen what is said of it.
        assert_eq!(run(&["dev/in-part", "dev/same-name"]), Verdict::Pass);
        assert_eq!(git(&["log", "--format=%s", &format!("{MAIN}..HEAD")]), "Fourteen\nOne\n");
        lands();
        assert_eq!(names(), [of("dev/against", 1, 0), of("dev/half", 2, 1)]);
    }
}
