//! The input format (spec 040 FR9): one directory that holds everything the semantics needs to know
//! about a program, with the SHA-256 of every file in its manifest.
//!
//! ```text
//! manifest.json   format, version set, and the hash of every other file
//! graph.json      the modules: file, specifier, kind, dependencies
//! types.json      the type table (spec 040 FR5)
//! harness.json    the scenario (spec 041 FR6)
//! modules/        the JavaScript of each module
//! ```
//!
//! An input is named by the hash of its manifest, which is what a `*.choices` file refers to
//! (spec 014 FR7).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Component, Path};

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

/// What `manifest.json` says it is.
pub const FORMAT: &str = "slean-typescript input";
/// The version of the format this crate writes and reads.
pub const VERSION: u32 = 1;

const MANIFEST: &str = "manifest.json";
const GRAPH: &str = "graph.json";
const TYPES: &str = "types.json";
const HARNESS: &str = "harness.json";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    format: String,
    version: u32,
    /// The version set (spec 003 FR12).
    versions: String,
    /// Every other file of the directory, with its hash.
    files: BTreeMap<String, String>,
}

/// How a module is evaluated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Kind {
    /// A classic script of a page.
    Script,
}

/// One entry of the module graph.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Module {
    /// Its JavaScript, as a path in the input directory.
    pub file: String,
    /// How the project names it.
    pub specifier: String,
    pub kind: Kind,
    /// The specifiers it imports, resolved: positions in the graph.
    pub dependencies: Vec<usize>,
}

/// `graph.json`: the modules, in the order the page runs them.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Graph {
    pub modules: Vec<Module>,
}

/// Everything the semantics needs to know about a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    /// The version set (spec 003 FR12).
    pub versions: String,
    pub graph: Graph,
    /// The type table; empty until spec 040 FR5 is built.
    pub types: serde_json::Value,
    /// The scenario (spec 041 FR6).
    pub harness: serde_json::Value,
    /// The JavaScript of each module, by the path `graph` gives it.
    pub sources: BTreeMap<String, String>,
}

/// `sha256:` and 64 hexadecimal digits.
pub fn hash(bytes: &[u8]) -> String {
    let mut text = String::from("sha256:");
    for byte in Sha256::digest(bytes) {
        let _ = write!(text, "{byte:02x}");
    }
    text
}

fn json<T: Serialize>(value: &T) -> Result<Vec<u8>> {
    let mut text = serde_json::to_vec_pretty(value)?;
    text.push(b'\n');
    Ok(text)
}

/// Whether a path of the manifest stays inside the input directory.
fn is_inside(path: &str) -> bool {
    !path.is_empty() && Path::new(path).components().all(|c| matches!(c, Component::Normal(_)))
}

impl Input {
    /// Write the directory and return the input's name: the hash of its manifest. The directory must
    /// be new, empty, or an input directory, which is replaced.
    pub fn write(&self, dir: &Path) -> Result<String> {
        self.check()?;
        if dir.exists() {
            let mut entries =
                fs::read_dir(dir).with_context(|| format!("{} is not a directory", dir.display()))?;
            if entries.next().is_some() {
                ensure!(
                    dir.join(MANIFEST).is_file(),
                    "{} is not empty and is not an input directory; nothing was written",
                    dir.display()
                );
                fs::remove_dir_all(dir)?;
            }
        }
        let mut files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        files.insert(GRAPH.into(), json(&self.graph)?);
        files.insert(TYPES.into(), json(&self.types)?);
        files.insert(HARNESS.into(), json(&self.harness)?);
        for (path, source) in &self.sources {
            files.insert(path.clone(), source.clone().into_bytes());
        }
        let manifest = json(&Manifest {
            format: FORMAT.into(),
            version: VERSION,
            versions: self.versions.clone(),
            files: files.iter().map(|(path, bytes)| (path.clone(), hash(bytes))).collect(),
        })?;
        files.insert(MANIFEST.into(), manifest.clone());
        for (path, bytes) in &files {
            let path = dir.join(path);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(&path, bytes).with_context(|| format!("cannot write {}", path.display()))?;
        }
        Ok(hash(&manifest))
    }

    /// Read a directory back, checking every hash, and return the input with its name.
    pub fn read(dir: &Path) -> Result<(Input, String)> {
        let read = |path: &str| {
            fs::read(dir.join(path)).with_context(|| format!("cannot read {path} in {}", dir.display()))
        };
        let bytes = read(MANIFEST)?;
        let name = hash(&bytes);
        let manifest: Manifest = serde_json::from_slice(&bytes).context("manifest.json")?;
        ensure!(manifest.format == FORMAT, "{} is not an input directory", dir.display());
        ensure!(manifest.version == VERSION, "input format {} is not {VERSION}", manifest.version);
        let mut files = BTreeMap::new();
        for (path, expected) in &manifest.files {
            ensure!(is_inside(path), "`{path}` in the manifest leaves the input directory");
            let bytes = read(path)?;
            let found = hash(&bytes);
            ensure!(found == *expected, "{path} has changed: it is {found}, the manifest says {expected}");
            files.insert(path.clone(), bytes);
        }
        let mut take =
            |path: &str| files.remove(path).with_context(|| format!("the manifest does not list {path}"));
        let graph = serde_json::from_slice(&take(GRAPH)?).context(GRAPH)?;
        let types = serde_json::from_slice(&take(TYPES)?).context(TYPES)?;
        let harness = serde_json::from_slice(&take(HARNESS)?).context(HARNESS)?;
        let mut sources = BTreeMap::new();
        for (path, bytes) in files {
            let source = String::from_utf8(bytes).with_context(|| format!("{path} is not UTF-8"))?;
            sources.insert(path, source);
        }
        let input = Input { versions: manifest.versions, graph, types, harness, sources };
        input.check()?;
        Ok((input, name))
    }

    /// The graph and the sources name the same files, and dependencies are positions in the graph.
    fn check(&self) -> Result<()> {
        let mut listed = BTreeMap::new();
        for module in &self.graph.modules {
            ensure!(is_inside(&module.file), "`{}` leaves the input directory", module.file);
            ensure!(self.sources.contains_key(&module.file), "{} has no source", module.file);
            if listed.insert(&module.file, ()).is_some() {
                bail!("{} is in the module graph twice", module.file);
            }
            for &i in &module.dependencies {
                ensure!(
                    i < self.graph.modules.len(),
                    "{} depends on a module that is not there",
                    module.file
                );
            }
        }
        for path in self.sources.keys() {
            ensure!(listed.contains_key(path), "{path} is not in the module graph");
        }
        Ok(())
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU32, Ordering};

    /// A new directory for one test.
    pub(crate) fn scratch() -> PathBuf {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("slean-ts-front-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn sample() -> Input {
        let module = |n: usize, specifier: &str| Module {
            file: format!("modules/{n}.js"),
            specifier: specifier.into(),
            kind: Kind::Script,
            dependencies: vec![],
        };
        Input {
            versions: "latest".into(),
            graph: Graph { modules: vec![module(0, "lib.js"), module(1, "main.js")] },
            types: serde_json::json!({}),
            harness: serde_json::json!({ "events": [{ "event": ["click", "#go"], "times": 2 }] }),
            sources: BTreeMap::from([
                ("modules/0.js".into(), "const é = \"😀\";\r\n".into()),
                ("modules/1.js".into(), String::new()),
            ]),
        }
    }

    /// spec 040 FR9: an input reads back as what was written, under the same name, and the name
    /// changes with any part of the input.
    #[test]
    fn front_end_input_roundtrip() {
        let dir = scratch();
        let input = sample();
        let name = input.write(&dir).unwrap();
        assert_eq!(Input::read(&dir).unwrap(), (input.clone(), name.clone()));
        assert_eq!(input.write(&dir).unwrap(), name, "writing over an input directory replaces it");

        let mut other = sample();
        other.sources.insert("modules/1.js".into(), "1;".into());
        assert_ne!(other.write(&scratch()).unwrap(), name);
        let mut other = sample();
        other.versions = "older".into();
        assert_ne!(other.write(&scratch()).unwrap(), name);
    }

    /// spec 040 FR9: a file that is not what the manifest says is refused.
    #[test]
    fn changed_files_are_refused() {
        for file in ["modules/0.js", "graph.json", "types.json", "harness.json"] {
            let dir = scratch();
            sample().write(&dir).unwrap();
            let mut bytes = fs::read(dir.join(file)).unwrap();
            bytes.push(b' ');
            fs::write(dir.join(file), bytes).unwrap();
            let error = Input::read(&dir).unwrap_err().to_string();
            assert!(error.contains(file) && error.contains("has changed"), "{error}");
        }
        let dir = scratch();
        sample().write(&dir).unwrap();
        fs::remove_file(dir.join("modules/0.js")).unwrap();
        assert!(Input::read(&dir).is_err());
    }

    /// spec 002 FR13: a graph and sources that do not match are refused, not written.
    #[test]
    fn inconsistent_inputs_are_refused() {
        let mut missing = sample();
        missing.sources.remove("modules/1.js");
        let mut extra = sample();
        extra.sources.insert("modules/2.js".into(), String::new());
        let mut outside = sample();
        outside.graph.modules[0].file = "../0.js".into();
        let mut dangling = sample();
        dangling.graph.modules[0].dependencies = vec![2];
        for input in [missing, extra, outside, dangling] {
            let dir = scratch();
            assert!(input.write(&dir).is_err());
            assert!(fs::read_dir(&dir).unwrap().next().is_none(), "something was written");
        }
    }

    /// spec 040 FR9: only an input directory is ever replaced.
    #[test]
    fn other_directories_are_not_overwritten() {
        let dir = scratch();
        fs::write(dir.join("notes.txt"), "keep").unwrap();
        assert!(sample().write(&dir).is_err());
        assert_eq!(fs::read_to_string(dir.join("notes.txt")).unwrap(), "keep");
    }
}
