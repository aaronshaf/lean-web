//! `cargo xtask public-check`: nothing private goes into the public repository (spec 002 FR9,
//! spec 003 FR9). What is private is a list kept outside the repository; without it the check
//! refuses to run rather than pass.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail};

use crate::cli::{Args, Verdict};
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
    let list = std::env::var_os(LIST_VARIABLE).map(PathBuf::from);
    let entries = read_list(repo, list.as_deref())?;
    let base = match args.value("base") {
        Some(rev) => rev.to_string(),
        None => repo.merge_base()?,
    };
    let texts = added(repo, &base)?;
    let mut findings = check(&entries, &texts);
    let verdict = tree::report("public-check", &mut findings);
    println!(
        "public-check: {} added lines, names and messages since {base} against {} entries",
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

/// Everything the branch adds to the repository since `base`, with where each piece is: added
/// lines, the names of added and renamed files, and commit messages with their authors.
fn added(repo: &Repo, base: &str) -> Result<Vec<(String, usize, String)>> {
    let mut texts = Vec::new();
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let log = git(&["log", "--format=%h%x00%an <%ae>%n%cn <%ce>%n%B%x01", &format!("{base}..HEAD")])?;
    for commit in log.split('\u{1}').map(str::trim).filter(|c| !c.is_empty()) {
        let (hash, message) = commit.split_once('\0').context("reading the commit log")?;
        texts.extend(message.lines().map(|line| (format!("commit {hash}"), 0, line.to_string())));
    }
    // Against the working tree, so that what is about to be committed is checked too.
    let names = git(&["diff", "--name-only", "--no-renames", "-z", "--diff-filter=d", base])?;
    let new = git(&["ls-files", "-z", "--others", "--exclude-standard"])?;
    for name in names.split('\0').chain(new.split('\0')).filter(|n| !n.is_empty()) {
        texts.push((name.to_string(), 0, name.to_string()));
    }
    for name in new.split('\0').filter(|n| !n.is_empty()) {
        let bytes = std::fs::read(repo.path(name)).with_context(|| format!("reading {name}"))?;
        for (i, line) in String::from_utf8_lossy(&bytes).lines().enumerate() {
            texts.push((name.to_string(), i + 1, line.to_string()));
        }
    }
    let mut command = repo.command("git");
    command.args(["diff", "--no-color", "--no-ext-diff", "--no-renames", "--text", "--unified=0", base]);
    let diff = command.output().context("running git diff")?;
    if !diff.status.success() {
        bail!("git diff {base} failed: {}", String::from_utf8_lossy(&diff.stderr).trim());
    }
    texts.extend(added_lines(&String::from_utf8_lossy(&diff.stdout)));
    Ok(texts)
}

/// The added lines of a unified diff, with their file and line.
fn added_lines(diff: &str) -> Vec<(String, usize, String)> {
    let mut found = Vec::new();
    let mut path = String::new();
    let mut line = 0;
    // Lines of the current hunk still to come: a line that starts with `+++` inside one is text.
    let (mut old, mut new) = (0, 0);
    for text in diff.lines() {
        if old + new > 0 {
            match text.as_bytes().first() {
                Some(b'+') => {
                    found.push((path.clone(), line, text[1..].to_string()));
                    line += 1;
                    new -= 1;
                }
                Some(b'-') => old -= 1,
                _ => {}
            }
        } else if let Some(name) = text.strip_prefix("+++ ") {
            path = name.strip_prefix("b/").unwrap_or(name).to_string();
        } else if let Some(hunk) = text.strip_prefix("@@ -") {
            // `@@ -3,2 +5 @@`: a count that is not written is 1.
            let mut sides = hunk.split(' ').map(|side| {
                let (start, count) = side.trim_start_matches('+').split_once(',').unwrap_or((side, "1"));
                (start.trim_start_matches('+').parse().unwrap_or(0), count.parse().unwrap_or(0))
            });
            (_, old) = sides.next().unwrap_or((0, 0));
            (line, new) = sides.next().unwrap_or((0, 0));
        }
    }
    found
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

    /// spec 003 FR9: added lines are found at their lines, removed ones are not looked at.
    #[test]
    fn added_lines_are_read_from_a_diff() {
        let diff = "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -3,2 +4,3 @@ context\n-old\n--- gone\n+one\n+++ two\n\
            +three\n@@ -9 +11 @@\n-a\n+b\n\\ No newline at end of file\ndiff --git a/y b/y\nnew file\n--- /dev/null\n\
            +++ b/y\n@@ -0,0 +1 @@\n+c\n";
        let found: Vec<String> =
            added_lines(diff).iter().map(|(path, line, text)| format!("{path}:{line}:{text}")).collect();
        assert_eq!(found, ["x:4:one", "x:5:++ two", "x:6:three", "x:11:b", "y:1:c"]);
    }
}
