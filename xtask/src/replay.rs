//! `cargo xtask replay`: every module's declarations checked again by the kernel, from the built
//! files, with `leanchecker` of the pinned toolchain (spec 005 FR3).

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, ensure};

use crate::cli::{Args, Verdict};
use crate::lake;
use crate::modules;
use crate::repo::Repo;

pub fn replay(repo: &Repo, _: &Args) -> Result<Verdict> {
    let modules = modules::load(repo)?;
    ensure!(lake::build_all(repo)? == Verdict::Pass, "the Lean libraries do not build");
    let names: BTreeSet<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    if names.is_empty() {
        println!("replay: there are no modules");
        return Ok(Verdict::Pass);
    }
    let mut command = repo.command("lake");
    let out = command.args(["env", "leanchecker", "--verbose"]).args(&names).output();
    let out = out.context("running leanchecker")?;
    // It names each module as it replays it: one it does not name was not replayed.
    let text = String::from_utf8_lossy(&out.stdout);
    let replayed: BTreeSet<&str> = text.lines().filter_map(|l| l.strip_prefix("replaying ")).collect();
    let missing: Vec<&str> = names.difference(&replayed).copied().collect();
    let good = out.status.success() && missing.is_empty();
    if !good {
        print!("{}", String::from_utf8_lossy(&out.stderr));
        if !missing.is_empty() {
            println!("replay: not replayed: {}", missing.join(", "));
        }
    }
    println!("replay: {} of {} modules replayed", names.len() - missing.len(), names.len());
    Ok(Verdict::pass_if(good))
}
