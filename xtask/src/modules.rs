//! The Lean modules of the workspace: every `.lean` file under `lean/`, generated ones included
//! (git ignores those, spec 003 FR8, and every check still applies to them).

use anyhow::{Context as _, Result};

use crate::repo::{self, Repo};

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

/// Every module, sorted by path.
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

/// Build every module, so that what is checked next is the source as it is now.
pub fn build(repo: &Repo) -> Result<bool> {
    repo::run(repo.command("lake").args(["build", "--quiet", "--wfail"]))
}
