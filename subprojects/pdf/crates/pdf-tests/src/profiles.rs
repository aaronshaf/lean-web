//! The cases of `tests/profiles/<text>/` for which a decoder that browsers have does otherwise than the text (spec 004 FR20): what the text says, as `standard`, and
//! what that decoder gives, which `Pdf` doesn't do yet.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{GIVEN, Given};

/// The profile that does as the text says.
pub const STANDARD: &str = "standard";

/// Where they are, from the sub-project's own `tests/`, and what their names begin with in a suite.
pub const FROM_OWN: &str = "../../..";
pub const CASES: &str = "profiles";

/// Whether a profile is one that `Pdf` doesn't have yet.
pub fn is_not_yet(profile: &str) -> bool {
    profile != STANDARD
}

/// The cases of a folder by their names, each of which says what the text gives, and may say what the other decoder does.
pub fn given(folder: &Path, other: &str) -> Result<Vec<(String, Given)>> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?.to_string();
        ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
        let own = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
        checked(&own, other).with_context(|| name.clone())?;
        all.push((name, own));
    }
    ensure!(!all.is_empty(), "{} has no cases", folder.display());
    all.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(all)
}

fn checked(own: &Given, other: &str) -> Result<()> {
    let is_right = |profile: &String| {
        (profile == STANDARD || profile == other) && own.not_yet.contains(profile) == is_not_yet(profile)
    };
    ensure!(
        own.gives.contains_key(STANDARD) && own.gives.keys().all(is_right),
        "there are `{STANDARD}`, and `{other}`, which isn't there yet"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR20: a case says what the text gives, and of the decoder that isn't there that it isn't.
    #[test]
    fn profiles_are_known() {
        let of = |text: &str| checked(&Given::read(text).unwrap(), "pdfium");
        assert!(of("# not yet: pdfium\n# Why.\n\none 1\n\nstandard:\n#.\npdfium:\n..\n").is_ok());
        assert!(of("# Why.\n\none 1\n\nstandard:\n#.\n").is_ok());
        assert!(of("# Why.\n\none 1\n\nstandard:\n#.\npdfium:\n..\n").is_err());
        assert!(of("# not yet: pdfium\n# Why.\n\none 1\n\npdfium:\n..\n").is_err());
        assert!(of("# not yet: webkit\n# Why.\n\none 1\n\nstandard:\n#.\nwebkit:\n..\n").is_err());
        assert!(of("# not yet: standard\n# Why.\n\none 1\n\nstandard:\n#.\n").is_err());
    }
}
