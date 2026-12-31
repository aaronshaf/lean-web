//! The source of the core specification: every `.spectec` file of its latest release, in the order of
//! their names.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, anyhow, ensure};
use spectec::env::Env;
use spectec::source::Files;
use spectec::{elab, il, parse};

use crate::corrections::{self, Correction};
use crate::{given, numerics};

/// Where the files are in the specification's repository.
pub const FILES: &str = "specification/wasm-latest";

pub struct Source {
    /// The names of the files, from the root of the repository.
    pub files: Files,
    /// Every definition in the internal language.
    pub defs: Vec<il::Def>,
    /// What is known about each name.
    pub env: Env,
    /// Calls that are examples of their functions.
    pub given: Vec<given::Call>,
    /// Whether it is the whole language, with the proposals: then what the generator says of single definitions has to be true.
    pub is_whole: bool,
}

impl Source {
    /// The source as it is written.
    pub fn written(directory: &Path) -> Result<Source> {
        let texts = Source::texts(directory)?;
        Ok(Source { given: given::calls(&texts, false)?, is_whole: true, ..Source::of(&texts)? })
    }

    /// The source with these corrections, and with what the document defines where the source leaves a function to it.
    pub fn read(directory: &Path, corrections: &[Correction]) -> Result<Source> {
        let texts = Source::completed(directory, corrections)?;
        let has_proposals = corrections.iter().any(Correction::is_of_a_proposal);
        Ok(Source {
            given: given::calls(&texts, has_proposals)?,
            is_whole: has_proposals,
            ..Source::of(&texts)?
        })
    }

    /// The files that `read` reads: each with its corrections, and with the clauses that come from the document.
    pub fn completed(directory: &Path, corrections: &[Correction]) -> Result<Vec<(String, String)>> {
        let mut texts = Source::texts(directory)?;
        let page = directory.join(numerics::PAGE);
        let page = fs::read_to_string(&page).with_context(|| format!("reading {}", page.display()))?;
        texts.push((numerics::PAGE.to_string(), page));
        corrections::apply(&mut texts, corrections)?;
        let (_, page) = texts.pop().context("the page")?;
        // What the page says of the functions that the source defines too, to be compared with them.
        let beside = numerics::beside(&texts, &page)?;
        numerics::complete(&mut texts, &page)?;
        texts.push((numerics::BESIDE.to_string(), beside));
        Ok(texts)
    }

    /// The files of the source, by their names.
    fn texts(directory: &Path) -> Result<Vec<(String, String)>> {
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
        let text = |name: &String| {
            let text = fs::read_to_string(folder.join(name)).with_context(|| format!("reading {name}"))?;
            Ok((format!("{FILES}/{name}"), text))
        };
        names.iter().map(text).collect()
    }

    /// Files, by their names and what is in them, in this order.
    pub fn of(texts: &[(String, String)]) -> Result<Source> {
        let mut files = Files::new();
        let mut vars = parse::Vars::default();
        let mut defs = Vec::new();
        for (name, text) in texts {
            files.0.push(name.clone());
            let number = u16::try_from(files.0.len() - 1).context("too many files")?;
            let more = parse::script(number, text, &mut vars);
            defs.extend(more.map_err(|e| anyhow!(files.describe(&e)))?);
        }
        let (defs, env) = elab::script(&defs).map_err(|e| anyhow!(files.describe(&e)))?;
        Ok(Source { files, defs, env, given: vec![], is_whole: false })
    }
}
