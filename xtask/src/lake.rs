//! Building the Lean side with Lake. The generated Lean is not committed, so every build starts by
//! writing it (spec 003 FR8).

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Result, ensure};

use crate::cli::{Args, Verdict};
use crate::generate;
use crate::repo::{self, Repo};

/// Every Lean library, warnings refused.
pub fn build_all(repo: &Repo) -> Result<Verdict> {
    build_libraries(repo, &[])
}

/// These Lean libraries, or all of them without one, warnings refused.
pub fn build_libraries(repo: &Repo, libraries: &[&str]) -> Result<Verdict> {
    lake(repo, &["--quiet", "--wfail"], libraries)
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

/// The pinned Lean's own programs, and what Lake would set for one: run through `lake env` or elan, a
/// program that is killed looks like one that failed.
pub struct Lean {
    prefix: PathBuf,
    environment: Vec<(String, String)>,
}

impl Lean {
    pub fn find(repo: &Repo) -> Result<Lean> {
        let prefix = repo::output(repo.command("lean").arg("--print-prefix"))?;
        let lines = repo::output(repo.command("lake").arg("env"))?;
        let set = lines.lines().filter_map(|line| line.split_once('='));
        let environment = set.filter(|(name, _)| name.starts_with("LEAN") || name.starts_with("LAKE"));
        let environment: Vec<_> = environment.map(|(n, v)| (n.to_string(), v.to_string())).collect();
        ensure!(environment.iter().any(|(name, _)| name == "LEAN_PATH"), "`lake env` sets no LEAN_PATH");
        Ok(Lean { prefix: PathBuf::from(prefix.trim()), environment })
    }

    /// A program of the toolchain.
    pub fn program(&self, name: &str) -> PathBuf {
        self.prefix.join("bin").join(name)
    }

    /// Run a program that reads built modules.
    pub fn command(&self, repo: &Repo, program: &Path) -> Command {
        let mut command = Command::new(program);
        command.current_dir(&repo.root).envs(self.environment.iter().map(|(name, value)| (name, value)));
        command
    }
}

/// Build an executable that uses none of the generated Lean, and say where it is.
pub fn executable(repo: &Repo, name: &str) -> Result<PathBuf> {
    ensure!(
        repo::run(repo.command("lake").args(["build", "--quiet", "--wfail", name]))?,
        "{name} does not build"
    );
    let path = repo.path(".lake/build/bin").join(name);
    ensure!(path.is_file(), "Lake built no {}", path.display());
    Ok(path)
}
