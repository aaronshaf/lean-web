//! M1's front end: JavaScript files go through as they are.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};

use crate::input::{Graph, Input, Kind, Module};

/// What the stub makes an input from.
pub struct Project {
    /// The page's classic scripts, in the order the page runs them.
    pub scripts: Vec<PathBuf>,
    /// The scenario, as JSON (spec 041 FR6).
    pub scenario: PathBuf,
    /// The version set (spec 003 FR12).
    pub versions: String,
}

/// Why the stub does not take a file, by its extension.
fn refusal(path: &Path) -> Option<&'static str> {
    match path.extension().and_then(|e| e.to_str()) {
        Some("js") => None,
        Some("ts" | "tsx" | "mts" | "cts") => Some("TypeScript is not stripped yet (spec 040 FR3)"),
        Some("jsx") => Some("JSX is not transformed yet (spec 040 FR3)"),
        Some("mjs") => Some("ES modules are not resolved yet (spec 040 FR4)"),
        Some("cjs") => Some("CommonJS modules are not resolved yet (spec 040 FR4)"),
        Some("json" | "css") => Some("non-code imports are not modules yet (spec 040 FR4)"),
        _ => Some("only .js files are taken in M1 (spec 040)"),
    }
}

impl Project {
    /// The input of the project. A script's text is what the page decodes from its bytes: UTF-8,
    /// without a byte order mark.
    pub fn input(&self) -> Result<Input> {
        ensure!(!self.scripts.is_empty(), "a page needs at least one script");
        let mut graph = Graph::default();
        let mut sources = BTreeMap::new();
        for path in &self.scripts {
            if let Some(why) = refusal(path) {
                bail!("{}: {why}", path.display());
            }
            let bytes = fs::read(path).with_context(|| format!("cannot read {}", path.display()))?;
            let bytes = bytes.strip_prefix(b"\xEF\xBB\xBF").unwrap_or(&bytes);
            let source = std::str::from_utf8(bytes).with_context(|| {
                format!("{} is not UTF-8; other encodings are not decoded", path.display())
            })?;
            let file = format!("modules/{}.js", graph.modules.len());
            let specifier = path.to_str().with_context(|| format!("{} is not UTF-8", path.display()))?;
            sources.insert(file.clone(), source.to_owned());
            graph.modules.push(Module {
                file,
                specifier: specifier.to_owned(),
                kind: Kind::Script,
                dependencies: vec![],
            });
        }
        let scenario = fs::read(&self.scenario)
            .with_context(|| format!("cannot read the scenario {}", self.scenario.display()))?;
        let harness = serde_json::from_slice(&scenario)
            .with_context(|| format!("{} is not JSON", self.scenario.display()))?;
        Ok(Input { versions: self.versions.clone(), graph, types: serde_json::json!({}), harness, sources })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::input::tests::scratch;

    fn project(files: &[(&str, &[u8])]) -> Project {
        let dir = scratch();
        for (name, bytes) in files {
            fs::write(dir.join(name), bytes).unwrap();
        }
        let scenario = dir.join("scenario.json");
        if !scenario.exists() {
            fs::write(&scenario, b"{\"events\":[]}").unwrap();
        }
        Project {
            scripts: files.iter().filter(|(n, _)| *n != "scenario.json").map(|(n, _)| dir.join(n)).collect(),
            scenario,
            versions: "latest".into(),
        }
    }

    /// spec 040 FR9: scripts go through unchanged and in order, with the scenario beside them.
    #[test]
    fn scripts_go_through_unchanged() {
        let input =
            project(&[("b.js", b"\xEF\xBB\xBFlet b = 1\r\n"), ("a.js", "\"é\"".as_bytes())]).input().unwrap();
        assert_eq!(input.graph.modules.len(), 2);
        assert!(input.graph.modules[0].specifier.ends_with("b.js"));
        assert_eq!(input.sources[&input.graph.modules[0].file], "let b = 1\r\n");
        assert_eq!(input.sources[&input.graph.modules[1].file], "\"é\"");
        assert_eq!(input.harness, serde_json::json!({ "events": [] }));
    }

    /// spec 002 FR13: what the stub does not do is refused, and the message names the requirement that
    /// will cover it.
    #[test]
    fn stub_refuses_what_it_does_not_do() {
        for (name, requirement) in [
            ("app.ts", "spec 040 FR3"),
            ("App.tsx", "spec 040 FR3"),
            ("App.jsx", "spec 040 FR3"),
            ("lib.mjs", "spec 040 FR4"),
            ("lib.cjs", "spec 040 FR4"),
            ("style.css", "spec 040 FR4"),
            ("README", "spec 040"),
        ] {
            let error = project(&[(name, b"")]).input().unwrap_err().to_string();
            assert!(error.contains(name) && error.contains(requirement), "{error}");
        }
        assert!(project(&[]).input().is_err(), "a page without scripts was accepted");
        assert!(project(&[("latin1.js", b"\"\xE9\"")]).input().is_err(), "a wrong encoding was accepted");
        assert!(project(&[("a.js", b""), ("scenario.json", b"{")]).input().is_err());
    }
}
