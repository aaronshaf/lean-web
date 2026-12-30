//! What a commit has of its texts, counted once for everybody (spec 004 FR25). `coverage --check` holds a change to what the commit that it starts from has, and
//! counting that takes minutes on every machine that does it. So whoever lands gives the counts away with the commit: on the branch `counts`, which has a file
//! `<tree>.json` for each of the newest commits of `main`, by the hash of their tree, and comes with the same fetch as `main`. It goes to no public repository.
//!
//! Nothing that lands rests on what somebody else has counted: where `LEAN_WEB_COUNTS=own`, as on the machines that land, each commit is counted there.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

use crate::repo::{self, Repo};

/// Says whose counts are taken: `own` for none but those of this checkout.
pub const VARIABLE: &str = "LEAN_WEB_COUNTS";

/// The branch, here, and as a fetch from another repository names it.
const HERE: &str = "refs/heads/counts";
const THERE: &str = "refs/remotes/*/counts";

/// Of how many of the newest commits the counts stay.
const KEPT: usize = 20;

/// The counts of a tree on one of these branches, with its name; none when nobody has them, or nobody else's are asked for.
pub fn shared(repo: &Repo, tree: &str) -> Result<Option<(String, String)>> {
    if is_own() { Ok(None) } else { look_up(repo, tree) }
}

/// Whether this is a machine that lands, which counts everything itself.
pub fn is_own() -> bool {
    std::env::var_os(VARIABLE).is_some_and(|whose| whose == "own")
}

fn look_up(repo: &Repo, tree: &str) -> Result<Option<(String, String)>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let hash = git(&["rev-parse", "--verify", tree])?.trim().to_string();
    for branch in git(&["for-each-ref", "--format=%(refname)", HERE, THERE])?.lines() {
        if files(repo, branch)?.contains_key(&hash) {
            return Ok(Some((branch.to_string(), git(&["show", &format!("{branch}:{hash}.json")])?)));
        }
    }
    Ok(None)
}

/// The files of the branch, by the trees that they are about.
fn files(repo: &Repo, branch: &str) -> Result<BTreeMap<String, String>> {
    let list = repo::output(repo.command("git").args(["ls-tree", branch]))?;
    let read = |line: &str| {
        let (about, name) = line.split_once('\t')?;
        Some((name.strip_suffix(".json")?.to_string(), about.rsplit(' ').next()?.to_string()))
    };
    Ok(list.lines().filter_map(read).collect())
}

/// Put the counts of `HEAD` on the branch here, beside those of the commits before it that it has. The branch has one commit, which takes the place of the one
/// before: what is not needed any more is gone.
pub fn share(repo: &Repo, counts: &Path) -> Result<String> {
    let git = |args: &[&str]| -> Result<String> {
        Ok(repo::output(repo.command("git").args(args))?.trim().to_string())
    };
    let own = git(&["rev-parse", "HEAD^{tree}"])?;
    let there = !git(&["for-each-ref", HERE])?.is_empty();
    let mut all = if there { files(repo, HERE)? } else { BTreeMap::new() };
    let path = counts.to_str().context("a path in UTF-8")?;
    all.insert(own.clone(), git(&["hash-object", "-w", "--no-filters", path])?);
    let mut newest: Vec<String> = Vec::new();
    for tree in git(&["log", "-1000", "--format=%T", "HEAD"])?.lines() {
        if all.contains_key(tree) && !newest.iter().any(|own| own == tree) && newest.len() < KEPT {
            newest.push(tree.to_string());
        }
    }
    newest.sort();
    let list: String =
        newest.iter().map(|tree| format!("100644 blob {}\t{tree}.json\n", all[tree])).collect();
    let tree = written(repo, &list)?;
    let commit = git(&["commit-tree", &tree, "-m", "What each commit has of its texts"])?;
    git(&["update-ref", HERE, &commit])?;
    ensure!(look_up(repo, "HEAD^{tree}")?.is_some(), "the counts of {own} are not on {HERE}");
    Ok(format!("{HERE} has the counts of {own}, and of {} commits before it", newest.len() - 1))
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
    use crate::repo::Scratch;

    /// spec 004 FR25: what a commit has is counted once and given to everybody by the hash of its tree, on a branch that comes with a fetch; the newest twenty stay.
    #[test]
    fn counts_are_shared_by_their_trees() {
        let scratch = Scratch::new("counts");
        let repo = &scratch.0;
        let of = |revision: &str| look_up(repo, &format!("{revision}^{{tree}}")).unwrap();
        let place = std::env::temp_dir().join(format!("lean-web-counts-{}.json", std::process::id()));
        let share = |counts: &str| {
            std::fs::write(&place, counts).unwrap();
            share(repo, &place).unwrap()
        };
        scratch.commit(&[("a", Some("1"))], "One");
        assert_eq!(of("HEAD"), None);
        assert!(share("one").ends_with("and of 0 commits before it"));
        assert_eq!(of("HEAD"), Some((HERE.to_string(), "one".to_string())));
        scratch.commit(&[("a", Some("2"))], "Two");
        // Nobody has counted this one, and whoever counts the first one again gives the same.
        assert_eq!((of("HEAD"), of("HEAD~1").map(|(_, text)| text)), (None, Some("one".to_string())));
        assert!(share("two").ends_with("and of 1 commits before it"));
        // Another repository has it after a fetch.
        scratch.git(&["update-ref", "refs/remotes/hub/counts", HERE]);
        scratch.git(&["update-ref", "-d", HERE]);
        assert_eq!(of("HEAD"), Some(("refs/remotes/hub/counts".to_string(), "two".to_string())));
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
