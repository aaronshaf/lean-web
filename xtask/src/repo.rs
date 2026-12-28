//! The repository the command runs in: where it is, and running programs in it.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, bail};

/// The checkout `cargo xtask` runs in.
#[derive(Clone, Debug)]
pub struct Repo {
    pub root: PathBuf,
}

impl Repo {
    /// The checkout this `xtask` belongs to: cargo names its package directory when it runs it;
    /// run by hand, the working directory or one of its parents.
    pub fn find() -> Result<Repo> {
        let start = match std::env::var_os("CARGO_MANIFEST_DIR") {
            Some(dir) => PathBuf::from(dir),
            None => std::env::current_dir().context("reading the working directory")?,
        };
        let root = start
            .ancestors()
            .find(|dir| dir.join("specs/README.md").is_file() && dir.join("lakefile.toml").is_file())
            .with_context(|| format!("no slean-typescript checkout at or above {}", start.display()))?;
        Ok(Repo { root: root.to_path_buf() })
    }

    pub fn path(&self, relative: impl AsRef<Path>) -> PathBuf {
        self.root.join(relative)
    }

    /// Where the branch left the main branch: what a change is compared with.
    pub fn merge_base(&self) -> Result<String> {
        let base = output(self.command("git").args(["merge-base", "origin/main", "HEAD"]))
            .context("finding where the branch left origin/main (name the commit with --base)")?;
        Ok(base.trim().to_string())
    }

    /// A program to run at the root of the checkout.
    pub fn command(&self, program: &str) -> Command {
        let mut command = Command::new(program);
        command.current_dir(&self.root);
        command
    }
}

/// The cargo that runs this command, which has the pinned toolchain.
pub fn cargo(repo: &Repo) -> Command {
    repo.command(&std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string()))
}

/// Run a command with its output going to ours; whether it succeeded. An error if it cannot start.
pub fn run(command: &mut Command) -> Result<bool> {
    let shown = show(command);
    let status = command.status().with_context(|| format!("running `{shown}`"))?;
    Ok(status.success())
}

/// Run a command and return its standard output; an error, with its standard error, if it fails.
pub fn output(command: &mut Command) -> Result<String> {
    let shown = show(command);
    let out = command.output().with_context(|| format!("running `{shown}`"))?;
    if !out.status.success() {
        bail!("`{shown}` failed ({}): {}", out.status, String::from_utf8_lossy(&out.stderr).trim());
    }
    String::from_utf8(out.stdout).with_context(|| format!("`{shown}` printed text that is not UTF-8"))
}

fn show(command: &Command) -> String {
    let mut words = vec![command.get_program().to_string_lossy().into_owned()];
    words.extend(command.get_args().map(|a| a.to_string_lossy().into_owned()));
    words.join(" ")
}
