//! `cargo xtask public-check`: nothing private goes into the public repository (spec 002 FR9,
//! spec 003 FR9). What is private is a list kept outside the repository; without it the check
//! refuses to run rather than pass.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail};

use crate::cli::{Args, Verdict};
use crate::diff;
use crate::repo::{self, Repo};
use crate::tree::{self, Finding};

/// The environment variable that names the list.
pub const LIST_VARIABLE: &str = "SLEAN_TS_PRIVATE_WORDS";

/// One entry of the list.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    /// Lowercase.
    text: String,
    /// Written `<text>`: it matches only between characters that are not letters or digits.
    whole_word: bool,
    /// Its line in the list, which findings name instead of the entry itself.
    line: usize,
}

impl Entry {
    fn is_in(&self, lowercase: &str) -> bool {
        lowercase.match_indices(&self.text).any(|(at, found)| {
            let before = lowercase[..at].chars().next_back();
            let after = lowercase[at + found.len()..].chars().next();
            !self.whole_word || ![before, after].into_iter().flatten().any(char::is_alphanumeric)
        })
    }
}

pub fn public_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    match args.value("base") {
        _ if args.flag("history") => check_commits(repo, "HEAD"),
        Some(rev) => check_since(repo, rev),
        None => check_since(repo, &repo.merge_base()?),
    }
}

/// Check everything added since `base`.
pub fn check_since(repo: &Repo, base: &str) -> Result<Verdict> {
    check_commits(repo, &format!("{base}..HEAD"))
}

/// Check the commits of a range as git writes one, and what is not committed yet.
fn check_commits(repo: &Repo, range: &str) -> Result<Verdict> {
    let list = std::env::var_os(LIST_VARIABLE).map(PathBuf::from);
    let entries = read_list(repo, list.as_deref())?;
    let texts = published(repo, range)?;
    let mut findings = check(&entries, &texts);
    let verdict = tree::report("public-check", &mut findings);
    println!(
        "public-check: {} added lines, names and messages of {range} against {} entries",
        texts.len(),
        entries.len()
    );
    Ok(verdict)
}

/// The list: one entry per line, matched without regard to case; `<word>` matches only as a whole
/// word; blank lines and lines that start with `#` are skipped.
fn read_list(repo: &Repo, path: Option<&Path>) -> Result<Vec<Entry>> {
    let Some(path) = path else {
        bail!("no list of private words: {LIST_VARIABLE} names it (spec 003 FR9)");
    };
    let path = path.canonicalize().with_context(|| format!("{LIST_VARIABLE} names {}", path.display()))?;
    if path.starts_with(repo.root.canonicalize()?) {
        bail!("the list of private words is inside the repository; it stays outside (spec 003 FR9)");
    }
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let entries = parse_list(&text);
    if entries.is_empty() {
        bail!("the list of private words is empty");
    }
    Ok(entries)
}

fn parse_list(text: &str) -> Vec<Entry> {
    let lines = text.lines().enumerate().map(|(i, line)| (i + 1, line.trim()));
    let entries = lines.filter(|(_, line)| !line.is_empty() && !line.starts_with('#'));
    entries
        .filter_map(|(line, text)| {
            let word = text.strip_prefix('<').and_then(|t| t.strip_suffix('>'));
            let entry = Entry { text: word.unwrap_or(text).to_lowercase(), whole_word: word.is_some(), line };
            (!entry.text.is_empty()).then_some(entry)
        })
        .collect()
}

/// Everything that pushing the commits of `range` publishes, with where each piece is: messages with
/// their authors, the names of added and changed files, and added lines; and the same of what is about
/// to be committed. Each commit counts by itself, because the whole history is public: what one adds
/// and a later one removes is there to read.
fn published(repo: &Repo, range: &str) -> Result<Vec<(String, usize, String)>> {
    let mut texts = Vec::new();
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let names = |args: &[&str]| -> Result<Vec<String>> {
        let list = git(&[args, &["--name-only", "--no-renames", "-z", "--diff-filter=d"]].concat())?;
        Ok(list
            .split('\0')
            .map(|n| n.trim_start_matches('\n').to_string())
            .filter(|n| !n.is_empty())
            .collect())
    };
    let log = git(&["log", "--format=%h%x00%an <%ae>%n%cn <%ce>%n%B%x01", range])?;
    for commit in log.split('\u{1}').map(str::trim).filter(|c| !c.is_empty()) {
        let (hash, message) = commit.split_once('\0').context("reading the commit log")?;
        texts.extend(message.lines().map(|line| (format!("commit {hash}"), 0, line.to_string())));
        // `-m`: of a merge, what differs from each parent.
        let show = ["show", "--format=", "-m", hash];
        let place = |path: &str| format!("commit {hash}: {path}");
        texts.extend(names(&show)?.into_iter().map(|name| (place(&name), 0, name)));
        texts.extend(diff::added(repo, &show)?.into_iter().map(|a| (place(&a.path), a.line, a.text)));
    }
    texts.extend(names(&["diff", "HEAD"])?.into_iter().map(|name| (name.clone(), 0, name)));
    texts.extend(diff::added(repo, &["diff", "HEAD"])?.into_iter().map(|a| (a.path, a.line, a.text)));
    let new = git(&["ls-files", "-z", "--others", "--exclude-standard"])?;
    for name in new.split('\0').filter(|n| !n.is_empty()) {
        texts.push((name.to_string(), 0, name.to_string()));
        let bytes = std::fs::read(repo.path(name)).with_context(|| format!("reading {name}"))?;
        for (i, line) in String::from_utf8_lossy(&bytes).lines().enumerate() {
            texts.push((name.to_string(), i + 1, line.to_string()));
        }
    }
    Ok(texts)
}

fn check(entries: &[Entry], texts: &[(String, usize, String)]) -> Vec<Finding> {
    let mut findings = Vec::new();
    for (path, line, text) in texts {
        let text = text.to_lowercase();
        for entry in entries.iter().filter(|e| e.is_in(&text)) {
            let message = format!("contains the entry on line {} of the private list", entry.line);
            findings.push(Finding::new(path, *line, message));
        }
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "# what must stay out\n\nSecret-Host\n<abc>\n";

    fn lines(text: &str) -> Vec<(String, usize, String)> {
        text.lines().enumerate().map(|(i, l)| ("file".to_string(), i + 1, l.to_string())).collect()
    }

    /// spec 003 FR9: an entry of the list is refused wherever it is added, whatever its case, and
    /// the finding does not repeat it.
    #[test]
    fn public_check_refuses_listed_words() {
        let entries = parse_list(LIST);
        let found = check(&entries, &lines("fine\nat secret-HOST-12.example\nabcd, xabc\nuse ABC.\n"));
        let found: Vec<String> = found.iter().map(Finding::to_string).collect();
        assert_eq!(
            found,
            [
                "file:2: contains the entry on line 3 of the private list",
                "file:4: contains the entry on line 4 of the private list",
            ]
        );
    }

    /// A git repository of its own, removed at the end.
    struct Scratch(Repo);

    impl Scratch {
        fn new(name: &str) -> Scratch {
            let root = std::env::temp_dir().join(format!("slean-ts-public-{name}-{}", std::process::id()));
            std::fs::create_dir_all(&root).unwrap();
            let scratch = Scratch(Repo { root });
            scratch.git(&["init", "--quiet"]);
            scratch
        }

        fn git(&self, args: &[&str]) -> String {
            let config =
                ["user.name=T", "user.email=t@example.org", "commit.gpgsign=false", "core.hooksPath="];
            let mut command = self.0.command("git");
            for setting in config {
                command.args(["-c", setting]);
            }
            repo::output(command.args(args)).unwrap()
        }

        /// Commit files with one line each, and remove the ones without; the commit's short name.
        fn commit(&self, files: &[(&str, Option<&str>)], message: &str) -> String {
            for (name, line) in files {
                match line {
                    Some(line) => std::fs::write(self.0.path(name), format!("{line}\n")).unwrap(),
                    None => std::fs::remove_file(self.0.path(name)).unwrap(),
                }
            }
            self.git(&["add", "--all"]);
            self.git(&["commit", "--quiet", "--allow-empty", "--message", message]);
            self.git(&["log", "-1", "--format=%h"]).trim().to_string()
        }

        fn found(&self, range: &str) -> Vec<String> {
            let texts = published(&self.0, range).unwrap();
            check(&parse_list("secret-host"), &texts)
                .iter()
                .map(|f| format!("{}:{}", f.path, f.line))
                .collect()
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0.root);
        }
    }

    /// spec 003 FR9: every commit counts by itself. What one adds is found in its lines, file names
    /// and message even when a later one takes it out, because both are published.
    #[test]
    fn public_check_reads_every_commit() {
        let scratch = Scratch::new("commits");
        let first = scratch.commit(&[("old", Some("at secret-host"))], "start");
        let line = scratch.commit(&[("a", Some("at secret-host"))], "add a");
        scratch.commit(&[("a", Some("at the server"))], "change a");
        let name = scratch.commit(&[("secret-host", Some("x"))], "add a file");
        scratch.commit(&[("secret-host", None), ("b", Some("x"))], "rename it");
        let message = scratch.commit(&[], "Ask secret-host");
        let expected = [
            format!("commit {message}:0"),
            format!("commit {name}: secret-host:0"),
            format!("commit {line}: a:1"),
        ];
        assert_eq!(scratch.found(&format!("{first}..HEAD")), expected);
        // What the list did not know when it was published is found by reading the whole history.
        assert_eq!(scratch.found("HEAD")[3..], [format!("commit {first}: old:1")]);
    }

    /// spec 003 FR9: what is about to be committed is read too: changed files, and new ones.
    #[test]
    fn public_check_reads_the_working_tree() {
        let scratch = Scratch::new("tree");
        let base = scratch.commit(&[("a", Some("x"))], "start");
        let range = format!("{base}..HEAD");
        assert_eq!(scratch.found(&range), Vec::<String>::new());
        std::fs::write(scratch.0.path("a"), "x\nat secret-host\n").unwrap();
        std::fs::write(scratch.0.path("new"), "at secret-host\n").unwrap();
        assert_eq!(scratch.found(&range), ["a:2", "new:1"]);
        scratch.git(&["add", "a"]);
        assert_eq!(scratch.found(&range), ["a:2", "new:1"]);
    }

    /// spec 003 FR9: without a list, with an empty one, or with one inside the repository, the
    /// check does not run.
    #[test]
    fn public_check_refuses_without_list() {
        let repo = Repo::find().unwrap();
        assert!(read_list(&repo, None).is_err());
        assert!(read_list(&repo, Some(&repo.path("no/such/list"))).is_err());
        assert!(read_list(&repo, Some(&repo.path("LICENSE"))).is_err());
        let empty = std::env::temp_dir().join(format!("slean-ts-empty-list-{}", std::process::id()));
        std::fs::write(&empty, "# nothing\n").unwrap();
        let read = read_list(&repo, Some(&empty));
        std::fs::remove_file(&empty).unwrap();
        assert!(read.is_err());
    }
}
