//! How a comparison went, for `cargo xtask measure` (spec 006 FR16): each program that compares says at its end how many cases it had.

use std::path::Path;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

/// Where it says so, from the root of the checkout, where these programs run.
const FILE: &str = "target/compared.json";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Compared {
    /// How many cases both sides have answered. One that a side cannot answer yet is none.
    pub cases: usize,
    /// How many of them have another answer, and no page says why.
    pub differ: usize,
}

impl Compared {
    /// Write it down.
    pub fn say(self) -> Result<()> {
        self.write(Path::new(FILE))
    }

    fn write(self, file: &Path) -> Result<()> {
        std::fs::create_dir_all(file.parent().context("a file is in a directory")?)?;
        std::fs::write(file, serde_json::to_string(&self)?)
            .with_context(|| format!("writing {}", file.display()))
    }

    /// What the comparison says that was started in the checkout at `root` since `forget`.
    pub fn read(root: &Path) -> Result<Compared> {
        let file = root.join(FILE);
        let text = std::fs::read_to_string(&file).with_context(|| {
            format!("reading {}, where a comparison says how many cases it had", file.display())
        })?;
        serde_json::from_str(&text).with_context(|| format!("reading {}", file.display()))
    }

    /// Take away what an earlier one has said.
    pub fn forget(root: &Path) -> Result<()> {
        let file = root.join(FILE);
        if file.exists() {
            std::fs::remove_file(&file).with_context(|| format!("removing {}", file.display()))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR16: what a comparison says is what is read of it, and nothing of an earlier one is.
    #[test]
    fn a_comparison_says_how_it_went() {
        let root = std::env::temp_dir().join(format!("lean-web-compared-{}", std::process::id()));
        let compared = Compared { cases: 12, differ: 1 };
        compared.write(&root.join(FILE)).unwrap();
        assert_eq!(Compared::read(&root).unwrap(), compared);
        Compared::forget(&root).unwrap();
        assert!(Compared::read(&root).is_err());
        std::fs::remove_dir_all(&root).unwrap();
    }
}
