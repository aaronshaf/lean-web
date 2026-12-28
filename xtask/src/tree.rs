//! The files of the checkout as text: what the checks read. Tests build one from strings.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result};

use crate::repo::{self, Repo};

/// Every file git tracks or would track, by path from the root.
#[derive(Clone, Debug, Default)]
pub struct Tree {
    /// Files that are UTF-8 text.
    pub files: BTreeMap<String, String>,
    /// The others.
    pub binary: Vec<String>,
}

impl Tree {
    /// The working tree: tracked files, and new files that git does not ignore.
    pub fn load(repo: &Repo) -> Result<Tree> {
        let list = repo::output(repo.command("git").args([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
        ]))?;
        let mut tree = Tree::default();
        for path in list.split('\0').filter(|p| !p.is_empty()) {
            let full = repo.path(path);
            // A deleted file is still in the index; a submodule or a link to a directory is no text.
            if !full.is_file() {
                continue;
            }
            let bytes = std::fs::read(&full).with_context(|| format!("reading {path}"))?;
            match String::from_utf8(bytes) {
                Ok(text) => drop(tree.files.insert(path.to_string(), text)),
                Err(_) => tree.binary.push(path.to_string()),
            }
        }
        Ok(tree)
    }

    /// The files whose path starts with `prefix` and ends with `suffix`.
    pub fn under<'a>(&'a self, prefix: &'a str, suffix: &'a str) -> impl Iterator<Item = (&'a str, &'a str)> {
        self.files
            .range(prefix.to_string()..)
            .take_while(move |(path, _)| path.starts_with(prefix))
            .filter(move |(path, _)| path.ends_with(suffix))
            .map(|(path, text)| (path.as_str(), text.as_str()))
    }

    #[cfg(test)]
    pub fn of(files: &[(&str, &str)]) -> Tree {
        let files = files.iter().map(|(path, text)| (path.to_string(), text.to_string())).collect();
        Tree { files, binary: Vec::new() }
    }
}

/// Something a check found wrong, and where.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub path: String,
    /// 1-based; 0 when it is about the whole file.
    pub line: usize,
    pub message: String,
}

impl Finding {
    pub fn new(path: &str, line: usize, message: impl Into<String>) -> Finding {
        Finding { path: path.to_string(), line, message: message.into() }
    }
}

impl std::fmt::Display for Finding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.line {
            0 => write!(f, "{}: {}", self.path, self.message),
            line => write!(f, "{}:{line}: {}", self.path, self.message),
        }
    }
}

/// Print findings, sorted, and how many.
pub fn report(check: &str, findings: &mut Vec<Finding>) -> crate::cli::Verdict {
    findings.sort();
    findings.dedup();
    for finding in findings.iter() {
        println!("{finding}");
    }
    if !findings.is_empty() {
        println!("{check}: {} found", findings.len());
    }
    crate::cli::Verdict::pass_if(findings.is_empty())
}
