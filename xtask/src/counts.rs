//! What a commit has of its texts, counted once for everybody (spec 004 FR25). `coverage --check` holds a change to what the commit that it starts from has, and
//! counting that takes minutes on every machine that does it. So whoever lands gives the counts away with the commit: on the branch `counts`, which has a file
//! `<tree>.json` for each of the newest commits of `main`, by the hash of their tree, and comes with the same fetch as `main`. It goes to no public repository. A landing check that has passed puts
//! them there by itself.
//!
//! Nothing that lands rests on what somebody else has counted: where `LEAN_WEB_COUNTS=own`, as on the machines that land, each commit is counted there.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

use crate::answers;
use crate::repo::{self, Repo};

/// Says whose counts are taken: `own` for none but those of this checkout.
pub const VARIABLE: &str = "LEAN_WEB_COUNTS";

/// The branch, here, and as a fetch from another repository names it.
const HERE: &str = "refs/heads/counts";
const THERE: &str = "refs/remotes/*/counts";

/// What lanes have counted on their own machines, `counts-<lane>`: one has a text that nobody else may have. Only `progress` asks for these.
const OF_LANES: [&str; 2] = ["refs/heads/counts-*", "refs/remotes/*/counts-*"];

/// Of how many of the newest commits the counts stay.
const KEPT: usize = 20;

/// The counts of a tree on one of these branches, with its name; none when nobody has them, or nobody else's are asked for.
pub fn shared(repo: &Repo, tree: &str) -> Result<Option<(String, String)>> {
    if is_own() { Ok(None) } else { given(repo, tree) }
}

/// The same for who only wants to know how far something is, on any machine.
pub fn given(repo: &Repo, tree: &str) -> Result<Option<(String, String)>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let hash = git(&["rev-parse", "--verify", tree])?.trim().to_string();
    for branch in git(&["for-each-ref", "--format=%(refname)", HERE, THERE])?.lines() {
        if let Some(file) = files(repo, branch)?.get(&hash) {
            return Ok(Some((branch.to_string(), git(&["cat-file", "blob", file])?)));
        }
    }
    Ok(None)
}

/// What stands behind the tree in the name of the file that says which Lean of a commit nothing asks for (`callers.rs`).
const CALLERS: &str = ".callers";

/// How the names of what readers have said begin (`answers.rs`): `answers-<package>-<the number of its sources>-<a number for the answer>.asked`, and `.said` beside it.
const ANSWERS: &str = "answers-";

/// The two files of an answer, by their hashes.
pub struct Files {
    pub asked: String,
    pub said: String,
}

/// What others have kept of what a reader that is built from these sources has said, by the names that the answers have there.
pub fn answers(repo: &Repo, package: &str, sources: &str) -> Result<BTreeMap<String, Files>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let start = format!("{ANSWERS}{package}-{sources}");
    let mut found = BTreeMap::new();
    for branch in git(&["for-each-ref", "--format=%(refname)", HERE, THERE])?.lines() {
        let all = files(repo, branch)?;
        for (name, asked) in &all {
            let own = name.strip_suffix(".asked").filter(|name| name.starts_with(&start));
            let said = own.and_then(|own| all.get(&format!("{own}.said")));
            if let (Some(own), Some(said)) = (own, said) {
                let own = own[ANSWERS.len() + package.len() + 1..].to_string();
                found.insert(own, Files { asked: asked.clone(), said: said.clone() });
            }
        }
    }
    Ok(found)
}

/// What is in a file of one of these branches, by its hash.
pub fn file(repo: &Repo, hash: &str) -> Result<String> {
    repo::output(repo.command("git").args(["cat-file", "blob", hash]))
}

/// The commits of which these branches have that, by their trees, each with the file.
pub fn with_callers(repo: &Repo) -> Result<BTreeMap<String, String>> {
    let branches =
        repo::output(repo.command("git").args(["for-each-ref", "--format=%(refname)", HERE, THERE]))?;
    let mut found = BTreeMap::new();
    for branch in branches.lines() {
        let all = files(repo, branch)?.into_iter();
        found.extend(all.filter_map(|(name, blob)| Some((name.strip_suffix(CALLERS)?.to_string(), blob))));
    }
    Ok(found)
}

/// What each lane has counted itself last, with when that was given.
pub fn of_lanes(repo: &Repo) -> Result<Vec<(String, u64, String)>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let mut found = Vec::new();
    let format = "--format=%(refname) %(committerdate:unix)";
    for line in git(&["for-each-ref", "--sort=-committerdate", format, OF_LANES[0], OF_LANES[1]])?.lines() {
        let (branch, time) = line.split_once(' ').context("git says a name and a time")?;
        let lane = branch.rsplit_once("/counts-").context("it is one of these")?.1.to_string();
        if let Some(file) = files(repo, branch)?.into_values().next() {
            found.push((lane, time.parse()?, git(&["cat-file", "blob", &file])?));
        }
    }
    Ok(found)
}

/// Whether this is a machine that lands, which counts everything itself.
pub fn is_own() -> bool {
    std::env::var_os(VARIABLE).is_some_and(|whose| whose == "own")
}

/// The files of a branch with counts, `<name>.json`, by these names, each with its hash.
pub fn files(repo: &Repo, branch: &str) -> Result<BTreeMap<String, String>> {
    let list = repo::output(repo.command("git").args(["ls-tree", branch]))?;
    let read = |line: &str| {
        let (about, name) = line.split_once('\t')?;
        Some((name.strip_suffix(".json")?.to_string(), about.rsplit(' ').next()?.to_string()))
    };
    Ok(list.lines().filter_map(read).collect())
}

/// Have a branch here consist of these files, by their names as in `files`. It has one commit, which takes the place of the one before: what is not needed any more is gone.
pub fn put(repo: &Repo, branch: &str, all: &BTreeMap<String, String>, message: &str) -> Result<()> {
    let git = |args: &[&str]| -> Result<String> {
        Ok(repo::output(repo.command("git").args(args))?.trim().to_string())
    };
    let list: String = all.iter().map(|(name, hash)| format!("100644 blob {hash}\t{name}.json\n")).collect();
    let commit = git(&["commit-tree", &written(repo, &list)?, "-m", message])?;
    git(&["update-ref", branch, &commit])?;
    Ok(())
}

/// Give what a lane has counted on its own machine to everybody, on a branch of its own that has nothing else: of a text that nobody else has.
pub fn share_of_lane(repo: &Repo, counts: &Path, lane: &str) -> Result<String> {
    let path = counts.to_str().context("a path in UTF-8")?;
    let hash = repo::output(repo.command("git").args(["hash-object", "-w", "--no-filters", path]))?;
    let branch = format!("{HERE}-{lane}");
    let all = [(lane.to_string(), hash.trim().to_string())].into();
    put(repo, &branch, &all, "What a lane has counted of the texts that nobody else has")?;
    Ok(format!(
        "{branch} has it: `git push <the hub> {}` gives it to everybody",
        branch.trim_start_matches("refs/heads/")
    ))
}

/// What a reader has said of its texts: the name that this has among all of them, `<package>/<name>`, and the paths of the file with what it had asked and of that with what it said.
pub struct Answer {
    pub name: String,
    pub asked: String,
    pub said: String,
}

/// What is given away of a commit.
#[derive(Default)]
pub struct Given<'a> {
    /// What it has of its texts.
    pub counts: &'a str,
    /// What nothing asks for, where that is known.
    pub callers: Option<String>,
    pub answers: Vec<Answer>,
}

/// Put the counts of `HEAD` on the branch here, beside those of the commits before it that anybody has given; and what goes with them. What other branches of this name have stays: two machines land, and one of them has
/// texts that the other lacks.
pub fn share(repo: &Repo, given: &Given) -> Result<String> {
    let git = |args: &[&str]| -> Result<String> {
        Ok(repo::output(repo.command("git").args(args))?.trim().to_string())
    };
    let own = git(&["rev-parse", "HEAD^{tree}"])?;
    let mut all = BTreeMap::new();
    for branch in git(&["for-each-ref", "--format=%(refname)", THERE, HERE])?.lines() {
        all.extend(files(repo, branch)?);
    }
    let put = |path: &str| git(&["hash-object", "-w", "--no-filters", path]);
    all.insert(own.clone(), put(given.counts)?);
    if let Some(callers) = &given.callers {
        all.insert(format!("{own}{CALLERS}"), put(callers)?);
    }
    let mut newest: BTreeMap<String, String> = BTreeMap::new();
    let mut commits: BTreeSet<String> = BTreeSet::new();
    for tree in git(&["log", "-1000", "--format=%T", "HEAD"])?.lines() {
        let Some(hash) = all.get(tree).filter(|_| commits.len() < KEPT) else { continue };
        commits.insert(tree.to_string());
        newest.insert(tree.to_string(), hash.clone());
        let with = format!("{tree}{CALLERS}");
        newest.extend(all.get(&with).map(|hash| (with, hash.clone())));
    }
    // The answers of this commit, and those of others that are about a text of which nobody has one here: whoever has it starts from these.
    let mut texts: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for Answer { name, asked, said } in &given.answers {
        let (package, _) = name.split_once('/').context("an answer is one of a package")?;
        texts.insert(package, answers::texts_of(&std::fs::read_to_string(asked)?)?);
        let name = format!("{ANSWERS}{}", name.replacen('/', "-", 1));
        newest.insert(format!("{name}.asked"), put(asked)?);
        newest.insert(format!("{name}.said"), put(said)?);
    }
    for (name, asked) in all.iter().filter(|(name, _)| name.starts_with(ANSWERS)) {
        let (Some(own), Some(said)) =
            (name.strip_suffix(".asked"), all.get(&format!("{}.said", name.trim_end_matches(".asked"))))
        else {
            continue;
        };
        let of_here = texts
            .iter()
            .find(|(package, _)| own.starts_with(&format!("{ANSWERS}{package}-")))
            .map(|(_, texts)| texts);
        if of_here.is_none_or(|here| {
            file(repo, asked)
                .and_then(|asked| answers::texts_of(&asked))
                .is_ok_and(|theirs| !theirs.is_subset(here))
        }) {
            newest.insert(name.clone(), asked.clone());
            newest.insert(format!("{own}.said"), said.clone());
        }
    }
    self::put(repo, HERE, &newest, "What each commit has of its texts")?;
    ensure!(newest.contains_key(&own), "the counts of {own} are not on {HERE}");
    Ok(format!("{HERE} has the counts of {own}, and of {} commits before it", commits.len() - 1))
}

/// A tree of git with these entries.
fn written(repo: &Repo, list: &str) -> Result<String> {
    use std::io::Write as _;
    use std::process::Stdio;
    let mut command = repo.command("git");
    command.arg("mktree").stdin(Stdio::piped()).stdout(Stdio::piped());
    let mut child = command.spawn().context("running `git mktree`")?;
    child.stdin.take().context("it reads its input")?.write_all(list.as_bytes())?;
    let out = child.wait_with_output()?;
    ensure!(out.status.success(), "`git mktree` failed: {}", out.status);
    Ok(String::from_utf8(out.stdout)?.trim().to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coverage;
    use crate::repo::Scratch;

    /// spec 004 FR25: the counts that a check has made of a commit are given away by themselves; where it made none, or something is in no commit, there is nothing to give.
    #[test]
    fn a_landing_gives_its_counts_away() {
        let scratch = Scratch::new("counts-kept");
        let repo = &scratch.0;
        let first = scratch.commit(&[(".gitignore", Some("target/")), ("a", Some("1"))], "One");
        assert_eq!(coverage::share_kept(repo, &|_| Ok(vec![])).unwrap(), None);
        let kept = coverage::kept(repo, "HEAD^{tree}").unwrap();
        std::fs::create_dir_all(kept.parent().unwrap()).unwrap();
        std::fs::write(&kept, "what it has").unwrap();
        std::fs::write(repo.path("b"), "").unwrap();
        assert_eq!(coverage::share_kept(repo, &|_| Ok(vec![])).unwrap(), None);
        assert_eq!(given(repo, &format!("{first}^{{tree}}")).unwrap(), None);
        std::fs::remove_file(repo.path("b")).unwrap();
        assert!(
            coverage::share_kept(repo, &|_| Ok(vec![]))
                .unwrap()
                .unwrap()
                .ends_with("and of 0 commits before it")
        );
        let is_there = given(repo, &format!("{first}^{{tree}}")).unwrap();
        assert_eq!(is_there, Some((HERE.to_string(), "what it has".to_string())));
        // The next one has other files, and nobody has counted these.
        scratch.commit(&[("a", Some("2"))], "Two");
        assert_eq!(coverage::share_kept(repo, &|_| Ok(vec![])).unwrap(), None);
    }

    /// spec 004 FR25: what a commit has is counted once and given to everybody by the hash of its tree, on a branch that comes with a fetch; the newest twenty stay.
    #[test]
    fn counts_are_shared_by_their_trees() {
        let scratch = Scratch::new("counts");
        let repo = &scratch.0;
        let of = |revision: &str| given(repo, &format!("{revision}^{{tree}}")).unwrap();
        let place = std::env::temp_dir().join(format!("lean-web-counts-{}.json", std::process::id()));
        // Which Lean nothing asks for is known of the first commit alone.
        let callers = place.with_extension("callers");
        let share = |counts: &str| {
            std::fs::write(&place, counts).unwrap();
            let path = |path: &Path| path.to_str().unwrap().to_string();
            let of_callers = callers.is_file().then(|| path(&callers));
            let given = Given { counts: &path(&place), callers: of_callers, answers: vec![] };
            let said = share(repo, &given).unwrap();
            let _ = std::fs::remove_file(&callers);
            said
        };
        std::fs::write(&callers, "nothing asks for one").unwrap();
        scratch.commit(&[("a", Some("1"))], "One");
        assert_eq!(of("HEAD"), None);
        assert!(share("one").ends_with("and of 0 commits before it"));
        assert_eq!(of("HEAD"), Some((HERE.to_string(), "one".to_string())));
        scratch.commit(&[("a", Some("2"))], "Two");
        // Nobody has counted this one, and whoever counts the first one again gives the same.
        assert_eq!((of("HEAD"), of("HEAD~1").map(|(_, text)| text)), (None, Some("one".to_string())));
        assert!(share("two").ends_with("and of 1 commits before it"));
        let first = scratch.git(&["rev-parse", "HEAD~1^{tree}"]);
        let known = with_callers(repo).unwrap();
        assert_eq!(known.keys().map(String::as_str).collect::<Vec<_>>(), [first.trim()]);
        assert_eq!(scratch.git(&["cat-file", "blob", &known[first.trim()]]).trim(), "nothing asks for one");
        // Another repository has it after a fetch.
        scratch.git(&["update-ref", "refs/remotes/hub/counts", HERE]);
        scratch.git(&["update-ref", "-d", HERE]);
        assert_eq!(of("HEAD"), Some(("refs/remotes/hub/counts".to_string(), "two".to_string())));
        // What a lane has counted by itself is for `progress` alone, whatever commit it is about.
        std::fs::write(&place, "pdf's").unwrap();
        share_of_lane(repo, &place, "pdf").unwrap();
        scratch.git(&["update-ref", "refs/remotes/hub/counts-pdf", "refs/heads/counts-pdf"]);
        scratch.git(&["update-ref", "-d", "refs/heads/counts-pdf"]);
        let own = of_lanes(repo).unwrap();
        assert_eq!((own.len(), own[0].0.as_str(), own[0].2.as_str()), (1, "pdf", "pdf's"));
        assert_eq!(of("HEAD").unwrap().1, "two");
        scratch.git(&["update-ref", HERE, "refs/remotes/hub/counts"]);
        scratch.git(&["update-ref", "-d", "refs/remotes/hub/counts"]);
        for i in 3..=KEPT + 2 {
            scratch.commit(&[("a", Some(&i.to_string()))], "More");
            share(&i.to_string());
        }
        assert_eq!(files(repo, HERE).unwrap().len(), KEPT);
        assert!(of("HEAD").is_some() && of("HEAD~1").is_some());
        assert_eq!(of(&format!("HEAD~{}", KEPT)), None);
        std::fs::remove_file(&place).unwrap();
    }
}
