//! The files of an input.

use std::path::Path;

use anyhow::{Context, Result};

/// The files below a directory of a root with an ending, by their paths from the root, in their order.
pub fn with_ending(root: &Path, directory: &str, ending: &str) -> Result<Vec<String>> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(root.join(directory)).with_context(|| format!("reading {directory}"))? {
        let entry = entry?;
        let name = format!("{directory}/{}", entry.file_name().to_string_lossy());
        if entry.file_type()?.is_dir() {
            out.extend(with_ending(root, &name, ending)?);
        } else if name.ends_with(ending) {
            out.push(name);
        }
    }
    out.sort();
    Ok(out)
}

/// The text of a file.
pub fn text(root: &Path, name: &str) -> Result<String> {
    let bytes = std::fs::read(root.join(name)).with_context(|| format!("reading {name}"))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}
