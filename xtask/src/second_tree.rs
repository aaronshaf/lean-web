//! A second working tree of this repository, for what another commit builds or writes. It is in `target/` and stays from one run to the
//! next, with what was built there.

use std::path::Path;
use std::process::Command;

use anyhow::Result;

use crate::fetch;
use crate::repo::{self, Repo};

/// The tree for the commit that a branch starts from: its generators write there, and its readers count.
pub const BASE: &str = "target/landing/base";

/// The tree in this directory of the checkout.
pub fn open(repo: &Repo, directory: &str) -> Result<Repo> {
    let tree = Repo { root: repo.path(directory) };
    let is_whole = || repo::output(tree.command("git").args(["rev-parse", "HEAD"])).is_ok();
    if !tree.path(".git").exists() || !is_whole() {
        // What is left of one that was not finished, or that git has forgotten.
        let _ = std::fs::remove_dir_all(&tree.root);
        repo::output(repo.command("git").args(["worktree", "prune"]))?;
        let add = ["worktree", "add", "--quiet", "--force", "--detach"];
        repo::output(repo.command("git").args(add).arg(&tree.root).arg("HEAD"))?;
    }
    Ok(tree)
}

/// Have the tree be at a commit, with the inputs that this one pins as the checkout has them. Where they cannot be found, what reads
/// them says so.
pub fn go_to(repo: &Repo, tree: &Repo, commit: &str) -> Result<()> {
    repo::output(tree.command("git").args(["checkout", "--quiet", "--force", "--detach", commit]))?;
    // `coverage` counts a base by sentences, with files of marks that it does not have.
    repo::output(tree.command("git").args(["clean", "--quiet", "--force", "--", "*/marks.txt"]))?;
    let _ = fetch::lend(repo, tree);
    Ok(())
}

/// Cargo as a shell would start it in that tree. This program was itself started by cargo, which tells it so
/// in the environment: the toolchain and the package are the commit's to say, and it builds in its own place.
pub fn cargo(directory: &Path) -> Command {
    let mut command = Command::new("cargo");
    command.current_dir(directory);
    std::env::vars_os().map(|(name, _)| name).filter(|name| is_ours(&name.to_string_lossy())).for_each(
        |name| {
            command.env_remove(name);
        },
    );
    command
}

/// Whether a variable is about this build, and not about the machine, as the proxy or cargo's home are.
fn is_ours(name: &str) -> bool {
    let exact =
        ["CARGO", "CARGO_TARGET_DIR", "CARGO_PRIMARY_PACKAGE", "RUSTUP_TOOLCHAIN", "RUST_RECURSION_COUNT"];
    let starts = ["CARGO_MANIFEST_", "CARGO_PKG_", "CARGO_BIN_", "CARGO_CRATE_"];
    exact.contains(&name) || starts.iter().any(|start| name.starts_with(start))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10: what a commit is tried with is its own: this build's toolchain, package and place to
    /// build do not reach it, and what the machine needs does.
    #[test]
    fn a_commit_is_tried_with_its_own_cargo() {
        let gone = ["CARGO", "CARGO_TARGET_DIR", "CARGO_MANIFEST_DIR", "CARGO_PKG_NAME", "RUSTUP_TOOLCHAIN"];
        assert!(gone.into_iter().all(is_ours));
        let kept = ["CARGO_HOME", "CARGO_HTTP_PROXY", "CARGO_NET_GIT_FETCH_WITH_CLI", "RUSTUP_HOME", "PATH"];
        assert!(!kept.into_iter().any(is_ours));
        // Cargo says these to every test.
        let command = cargo(Path::new("/"));
        let removed: Vec<_> =
            command.get_envs().filter(|(_, value)| value.is_none()).map(|(name, _)| name).collect();
        assert!(removed.contains(&std::ffi::OsStr::new("CARGO_MANIFEST_DIR")), "{removed:?}");
    }
}
