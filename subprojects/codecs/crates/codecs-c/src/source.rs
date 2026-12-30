//! The programs as their RFCs print them: files in blocks of code.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::tokens::Files;

/// Files that the programs include and that the RFCs have not.
const GIVEN: [(&str, &str); 3] = [
    ("c.h", include_str!("given/c.h")),
    ("vpx_codec.h", include_str!("given/vpx_codec.h")),
    ("vpx_config.h", ""),
];

/// The program that the tests of the machine run.
const OWN: &str = include_str!("given/own.c");

/// The files of C's own library. What is used of them is in `c.h`.
const OF_C: [&str; 10] = [
    "assert.h",
    "inttypes.h",
    "malloc.h",
    "setjmp.h",
    "stdarg.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "string.h",
];

/// A program: its files, and the section that each stands in.
#[derive(Default)]
pub struct Program {
    /// How comments name its text: `RFC 6386`.
    pub name: &'static str,
    pub files: Files,
    pub sections: BTreeMap<String, String>,
}

impl Program {
    /// The decoder of RFC 6386, §20, from its text without pages (`rfc_text::corrections::text`).
    pub fn rfc6386(rfc: &str) -> Result<Program> {
        let mut own = Program { name: "RFC 6386", files: Files::new(), sections: BTreeMap::new() };
        for (section, name, text) in files(rfc)? {
            own.sections.insert(name.clone(), format!("§{section}"));
            ensure!(own.files.insert(name.clone(), text).is_none(), "two files are called {name}");
        }
        Ok(own.with_what_is_given())
    }

    /// A program of our own.
    pub fn own() -> Program {
        let files = [("own.c".to_string(), OWN.to_string())].into();
        let sections = [("own.c".to_string(), "of `codecs-c`".to_string())].into();
        Program { name: "a test", files, sections }.with_what_is_given()
    }

    fn with_what_is_given(mut self) -> Program {
        self.files.extend(GIVEN.map(|(name, text)| (name.to_string(), text.to_string())));
        self.files.extend(OF_C.map(|name| (name.to_string(), "#include \"c.h\"\n".to_string())));
        self
    }
}

/// The files of an RFC that has each of them in a section of its own, called by its name: `20.2.  bool_decoder.h`.
fn files(rfc: &str) -> Result<Vec<(String, String, String)>> {
    let lines: Vec<&str> = rfc.lines().collect();
    let mut all = Vec::new();
    let mut title: Option<(String, String)> = None;
    let mut at = 0;
    while at < lines.len() {
        let line = lines[at];
        if let Some((number, name)) = line.split_once(".  ")
            && number.chars().all(|c| c.is_ascii_digit() || c == '.')
            && !number.is_empty()
        {
            title = (name.ends_with(".h") || name.ends_with(".c"))
                .then(|| (number.to_string(), name.to_string()));
        }
        at += 1;
        let (true, Some((number, name))) = (line.starts_with("   ---- Begin code block"), &title) else {
            continue;
        };
        let end = lines[at..].iter().position(|line| line.starts_with("   ---- End code block"));
        let end = at + end.with_context(|| format!("{name} has no end"))?;
        let mut own = String::new();
        for line in &lines[at..end] {
            // Where a page ends in a line that goes on, an empty one is left.
            if !(line.is_empty() && own.ends_with("\\\n")) {
                own += line.strip_prefix("   ").unwrap_or(line.trim_start());
                own.push('\n');
            }
        }
        all.push((number.clone(), name.clone(), own));
        (title, at) = (None, end);
    }
    ensure!(!all.is_empty(), "no files");
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    const RFC: &str = "1.  Title\n\n2.1.  a.h\n\n   ---- Begin code block ---\n\n   int a = \\\n\n     3;\n   int b;\n\n   int c;\n\
        \x20  ---- End code block ---\n\n2.2.  Other\n\n   ---- Begin code block ---\n   x\n   ---- End code block ---\n";

    /// spec 068 FR8: a file is what stands in the block of its section.
    #[test]
    fn files_stand_in_their_sections() {
        let all = files(RFC).unwrap();
        assert_eq!(
            all,
            [("2.1".to_string(), "a.h".to_string(), "\nint a = \\\n  3;\nint b;\n\nint c;\n".to_string())]
        );
        assert!(files("1.  Title\n").is_err());
    }
}
