//! Building the Lean side with Lake.

use anyhow::Result;

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};

/// `cargo xtask build`: every Lean library, warnings refused.
pub fn build_all(repo: &Repo) -> Result<Verdict> {
    Ok(Verdict::pass_if(repo::run(repo.command("lake").args(["build", "--quiet", "--wfail"]))?))
}

/// `cargo xtask build [<target>...]`.
pub fn build(repo: &Repo, args: &Args) -> Result<Verdict> {
    let mut command = repo.command("lake");
    command.arg("build").args(&args.positional);
    if !args.flag("allow-warnings") {
        command.arg("--wfail");
    }
    Ok(Verdict::pass_if(repo::run(&mut command)?))
}
