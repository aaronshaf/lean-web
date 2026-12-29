//! Whether `gen` has to write anything: it has not when the source, this program and the modules that are there are the ones of the
//! last time. The search for examples takes several seconds, and nearly every command of `cargo xtask` runs `gen` first.

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use sha2::{Digest, Sha256};

pub struct Written {
    /// The hash of the program that writes and of what it reads, from before it reads them: what changes while it runs is not what
    /// the modules are from.
    from: String,
    /// The directory of the modules.
    to: PathBuf,
    /// Where the hashes are kept.
    record: PathBuf,
}

impl Written {
    /// `from` are the files of the program and of what it is about to read.
    pub fn new(from: Vec<PathBuf>, to: &Path, record: &Path) -> Result<Written> {
        Ok(Written { from: hash(from)?, to: to.to_path_buf(), record: record.to_path_buf() })
    }

    /// Whether everything is as it was at the last `record`.
    pub fn is_current(&self) -> Result<bool> {
        let there = fs::read_to_string(&self.record).ok();
        Ok(there.is_some() && there == self.now()?)
    }

    /// Remember that these modules are from what was there at the start.
    pub fn record(&self) -> Result<()> {
        let hash = self.now()?.context("nothing was written")?;
        let directory = self.record.parent().context("a record without a directory")?;
        fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
        fs::write(&self.record, hash).with_context(|| format!("writing {}", self.record.display()))
    }

    /// What the record says if the modules that are there now are from the start's files; none without their directory.
    fn now(&self) -> Result<Option<String>> {
        if !self.to.is_dir() {
            return Ok(None);
        }
        Ok(Some(format!("from {}\nto {}\n", self.from, hash(files(&self.to)?)?)))
    }
}

/// The hash of the files, each with its name and its length.
fn hash(mut files: Vec<PathBuf>) -> Result<String> {
    files.sort_unstable();
    let mut hash = Sha256::new();
    for path in &files {
        let bytes = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        hash.update(format!("{}\n{}\n", path.display(), bytes.len()));
        hash.update(&bytes);
    }
    Ok(hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect())
}

/// The files of a directory.
pub fn files(directory: &Path) -> Result<Vec<PathBuf>> {
    let entries = fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    entries.map(|entry| Ok(entry?.path())).collect()
}

/// The files of a directory that are none of these modules.
pub fn others(directory: &Path, modules: &[(String, String)]) -> Result<Vec<PathBuf>> {
    let is_module = |path: &PathBuf| modules.iter().any(|(name, _)| directory.join(name) == *path);
    Ok(files(directory)?.into_iter().filter(|path| !is_module(path)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR1, spec 003 FR8: the modules are written again when the source, the program or a module is another one, when
    /// there is one more or one less, and when nothing says what was written.
    #[test]
    fn modules_are_written_again_when_something_changed() {
        let base = std::env::temp_dir().join(format!("wasm-gen-written-{}", std::process::id()));
        let path = |name: &str| base.join(name);
        fs::create_dir_all(path("source")).unwrap();
        // What the next run finds.
        let run = || {
            let from = vec![path("program"), path("source/1"), path("source/2")];
            Written::new(from, &path("Gen"), &path("target/written.txt")).unwrap()
        };
        let start = || {
            for name in ["program", "source/1", "source/2"] {
                fs::write(path(name), name).unwrap();
            }
            let _ = fs::remove_dir_all(path("Gen"));
            fs::create_dir_all(path("Gen")).unwrap();
            fs::write(path("Gen/A.lean"), "a").unwrap();
            fs::write(path("Gen/B.lean"), "b").unwrap();
            run().record().unwrap();
            assert!(run().is_current().unwrap());
        };
        for name in ["program", "source/1", "source/2", "Gen/A.lean", "Gen/C.lean", "target/written.txt"] {
            start();
            fs::write(path(name), "another").unwrap();
            assert!(!run().is_current().unwrap(), "{name}");
        }
        for name in ["Gen/B.lean", "target/written.txt"] {
            start();
            fs::remove_file(path(name)).unwrap();
            assert!(!run().is_current().unwrap(), "{name}");
        }
        // What changes while a run writes is not what its modules are from.
        for name in ["program", "source/1"] {
            start();
            let running = run();
            fs::write(path(name), "another").unwrap();
            running.record().unwrap();
            assert!(!run().is_current().unwrap(), "{name}");
        }
        // The same letters in other files are something else.
        start();
        fs::write(path("Gen/A.lean"), "b").unwrap();
        fs::write(path("Gen/B.lean"), "a").unwrap();
        assert!(!run().is_current().unwrap());
        start();
        fs::remove_dir_all(path("Gen")).unwrap();
        assert!(!run().is_current().unwrap());
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR8: a module that is not written any more is one that `gen` removes and `gen --check` refuses.
    #[test]
    fn old_modules_are_found() {
        let base = std::env::temp_dir().join(format!("wasm-gen-others-{}", std::process::id()));
        fs::create_dir_all(&base).unwrap();
        for name in ["A.lean", "B.lean"] {
            fs::write(base.join(name), name).unwrap();
        }
        let module = |name: &str| (name.to_string(), String::new());
        assert_eq!(others(&base, &[module("B.lean"), module("C.lean")]).unwrap(), [base.join("A.lean")]);
        assert_eq!(others(&base, &[module("A.lean"), module("B.lean")]).unwrap(), Vec::<PathBuf>::new());
        fs::remove_dir_all(&base).unwrap();
    }
}
