//! What a change adds, read from git's unified diffs.

use anyhow::{Context as _, Result, bail};

use crate::repo::Repo;

/// One added line and where it is now.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Added {
    pub path: String,
    /// 1-based.
    pub line: usize,
    pub text: String,
}

/// The lines a git command that prints a diff shows as added: `["diff", "HEAD"]`, `["show", commit]`.
/// Bytes that are not UTF-8 are replaced.
pub fn added(repo: &Repo, git: &[&str]) -> Result<Vec<Added>> {
    let mut command = repo.command("git");
    command.args(["-c", "core.quotePath=false"]).args(git);
    command.args(["--no-color", "--no-ext-diff", "--no-textconv", "--no-renames", "--text", "--unified=0"]);
    let out = command.output().context("running git")?;
    if !out.status.success() {
        bail!("`git {}` failed: {}", git.join(" "), String::from_utf8_lossy(&out.stderr).trim());
    }
    Ok(added_lines(&String::from_utf8_lossy(&out.stdout)))
}

fn added_lines(diff: &str) -> Vec<Added> {
    let mut found = Vec::new();
    let mut path = String::new();
    let mut line = 0;
    // Lines of the current hunk still to come: a line that starts with `+++` inside one is text.
    let (mut old, mut new) = (0, 0);
    for text in diff.lines() {
        if old + new > 0 {
            match text.as_bytes().first() {
                Some(b'+') => {
                    found.push(Added { path: path.clone(), line, text: text[1..].to_string() });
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
                let side = side.trim_start_matches('+');
                let (start, count) = side.split_once(',').unwrap_or((side, "1"));
                (start.parse().unwrap_or(0), count.parse().unwrap_or(0))
            });
            (_, old) = sides.next().unwrap_or((0, 0));
            (line, new) = sides.next().unwrap_or((0, 0));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR9: added lines are found at their lines, removed ones are not looked at.
    #[test]
    fn added_lines_are_read_from_a_diff() {
        let diff = "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -3,2 +4,3 @@ context\n-old\n--- gone\n+one\n+++ two\n\
            +three\n@@ -9 +11 @@\n-a\n+b\n\\ No newline at end of file\ndiff --git a/y b/y\nnew file\n--- /dev/null\n\
            +++ b/y\n@@ -0,0 +1 @@\n+c\n";
        let found: Vec<String> =
            added_lines(diff).iter().map(|a| format!("{}:{}:{}", a.path, a.line, a.text)).collect();
        assert_eq!(found, ["x:4:one", "x:5:++ two", "x:6:three", "x:11:b", "y:1:c"]);
    }
}
