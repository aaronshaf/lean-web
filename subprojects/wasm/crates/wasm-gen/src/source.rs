//! The source of the core specification: every `.spectec` file of its latest release, in the order of
//! their names.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, anyhow, ensure};
use spectec::source::Files;
use spectec::{elab, il, parse};

/// Where the files are in the specification's repository.
const FILES: &str = "specification/wasm-latest";

pub struct Source {
    /// The names of the files, from the root of the repository.
    pub files: Files,
    /// Every definition in the internal language.
    pub defs: Vec<il::Def>,
}

impl Source {
    pub fn read(directory: &Path) -> Result<Source> {
        let folder = directory.join(FILES);
        let mut names = Vec::new();
        for entry in fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let name = entry?.file_name().into_string().map_err(|name| anyhow!("the name {name:?}"))?;
            if name.ends_with(".spectec") {
                names.push(name);
            }
        }
        ensure!(!names.is_empty(), "no source in {}", folder.display());
        names.sort_unstable();

        let mut files = Files::new();
        let mut vars = parse::Vars::default();
        let mut defs = Vec::new();
        for name in names {
            let text = fs::read_to_string(folder.join(&name)).with_context(|| format!("reading {name}"))?;
            files.0.push(format!("{FILES}/{name}"));
            let number = u16::try_from(files.0.len() - 1).context("too many files")?;
            let more = parse::script(number, &text, &mut vars);
            defs.extend(more.map_err(|e| anyhow!(files.describe(&e)))?);
        }
        let (defs, _) = elab::script(&defs).map_err(|e| anyhow!(files.describe(&e)))?;
        Ok(Source { files, defs })
    }
}
