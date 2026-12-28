//! Building the Lean side with Lake. The generated Lean is not committed, so every build starts by
//! writing it (spec 003 FR8).

use anyhow::Result;

use crate::cli::{Args, Verdict};
use crate::generate;
use crate::repo::{self, Repo};

/// Every Lean library, warnings refused.
pub fn build_all(repo: &Repo) -> Result<Verdict> {
    lake(repo, &["--quiet", "--wfail"], &[])
}

/// `cargo xtask build [<target>...]`: warnings are refused unless they are asked for.
pub fn build(repo: &Repo, args: &Args) -> Result<Verdict> {
    let options: &[&str] = if args.flag("allow-warnings") { &[] } else { &["--wfail"] };
    let targets: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    lake(repo, options, &targets)
}

/// `lake build`, on Lean generated just now.
pub fn lake(repo: &Repo, options: &[&str], targets: &[&str]) -> Result<Verdict> {
    if generate::write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    Ok(Verdict::pass_if(repo::run(repo.command("lake").arg("build").args(options).args(targets))?))
}
