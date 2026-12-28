//! The Lean modules of the workspace: every `.lean` file under `lean/`, generated ones included
//! (git ignores those, spec 003 FR8, and every check still applies to them).

use anyhow::{Context as _, Result, ensure};

use crate::cli::Verdict;
use crate::repo::Repo;

/// One Lean file of the workspace.
#[derive(Clone, Debug)]
pub struct Module {
    /// From the root: `lean/Ecma/Machine/Step.lean`.
    pub path: String,
    /// `Ecma.Machine.Step`.
    pub name: String,
    pub text: String,
}

impl Module {
    pub fn new(path: &str, text: &str) -> Module {
        let inside = path.strip_prefix("lean/").unwrap_or(path);
        let name = inside.strip_suffix(".lean").unwrap_or(inside).replace('/', ".");
        Module { path: path.to_string(), name, text: text.to_string() }
    }

    /// The library it belongs to: the first part of its name.
    pub fn library(&self) -> &str {
        self.name.split('.').next().unwrap_or(&self.name)
    }
}

/// Every module there is once `write` has run, which writes the generated ones (`generate::write`, or a
/// build). A list made before it leaves them out on a fresh checkout, and a check would pass without
/// having looked at them.
pub fn after(repo: &Repo, write: impl FnOnce(&Repo) -> Result<Verdict>) -> Result<Vec<Module>> {
    ensure!(write(repo)? == Verdict::Pass, "the Lean modules could not be generated and built");
    load(repo)
}

/// Every module there is now, sorted by path.
pub fn load(repo: &Repo) -> Result<Vec<Module>> {
    let mut paths = Vec::new();
    let mut open = vec![repo.path("lean")];
    while let Some(directory) = open.pop() {
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let path = entry?.path();
            if path.is_dir() {
                open.push(path);
            } else if path.extension().is_some_and(|e| e == "lean") {
                paths.push(path);
            }
        }
    }
    paths.sort();
    let mut modules = Vec::new();
    for path in paths {
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let path = path.strip_prefix(&repo.root)?.to_str().context("a path is not UTF-8")?;
        modules.push(Module::new(path, &text));
    }
    Ok(modules)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8, spec 005 FR2, FR3: a check on every module sees the ones that the build writes, on a
    /// checkout that did not have them; and there is nothing to check when the build fails.
    #[test]
    fn modules_are_listed_after_they_are_written() {
        let root = std::env::temp_dir().join(format!("slean-ts-modules-{}", std::process::id()));
        let repo = Repo { root };
        std::fs::create_dir_all(repo.path("lean/A/Gen")).unwrap();
        std::fs::write(repo.path("lean/A/B.lean"), "").unwrap();
        let write = |repo: &Repo| {
            std::fs::write(repo.path("lean/A/Gen/C.lean"), "")?;
            Ok(Verdict::Pass)
        };
        let names: Result<Vec<String>> =
            after(&repo, write).map(|modules| modules.into_iter().map(|m| m.name).collect());
        let failed = after(&repo, |_| Ok(Verdict::Fail));
        std::fs::remove_dir_all(&repo.root).unwrap();
        assert_eq!(names.unwrap(), ["A.B", "A.Gen.C"]);
        assert!(failed.is_err());
    }
}
