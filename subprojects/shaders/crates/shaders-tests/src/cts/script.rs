//! The program that Node runs for the suite, in five modules. They import each other, so Node gets them in a directory of their own, which is gone when nobody needs it any more.

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result};

const MODULES: [(&str, &str); 5] = [
    ("run.mjs", include_str!("run.mjs")),
    ("gpu.mjs", include_str!("gpu.mjs")),
    ("loader.mjs", include_str!("loader.mjs")),
    ("ask.mjs", include_str!("ask.mjs")),
    ("formats.mjs", include_str!("formats.mjs")),
];

/// How many directories this process has made.
static COUNT: AtomicUsize = AtomicUsize::new(0);

pub struct Script(PathBuf);

impl Script {
    pub fn write() -> Result<Script> {
        let name = format!("shaders-cts-{}-{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed));
        let script = Script(std::env::temp_dir().join(name));
        std::fs::create_dir(&script.0).with_context(|| format!("making {}", script.0.display()))?;
        for (name, text) in MODULES {
            std::fs::write(script.0.join(name), text)
                .with_context(|| format!("writing {}", script.0.display()))?;
        }
        Ok(script)
    }

    /// The module that begins.
    pub fn path(&self) -> PathBuf {
        self.0.join(MODULES[0].0)
    }
}

impl Drop for Script {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR15: what a module imports from beside it is one of the modules that Node gets, and nothing of it stays.
    #[test]
    fn node_gets_every_module() {
        let script = Script::write().unwrap();
        let directory = script.0.clone();
        assert!(script.path().is_file());
        for (name, text) in MODULES {
            let imports = text.split(['"', '\'']).filter_map(|text| text.strip_prefix("./"));
            for import in imports.filter(|import| import.ends_with(".mjs")) {
                assert!(directory.join(import).is_file(), "{name} imports {import}");
            }
        }
        drop(script);
        assert!(!directory.exists());
    }
}
