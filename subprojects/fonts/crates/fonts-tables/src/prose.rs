//! `prose.txt`: what the pages say in prose, by hand and in our own words: how a structure and its fields are called here, what else their
//! tables do not say, and the comments.
//!
//! ```text
//! module Gpos in gpos
//! > The table `GPOS`, which moves glyphs.
//!
//! words "Anchor tables" = Anchor
//! itself "PairPos subtable"
//!
//! gpos | GPOS Header, version 1.0
//! gpos | GPOS Header, version 1.1
//!   name Header
//!   > The start of the table.
//!   lookupListOffset > "Offset to LookupList table".
//!
//! formats Anchor by uint16
//!   > A point that glyphs are attached by.
//! ```

use anyhow::{Context as _, Result, ensure};

use crate::rows::Place;

fn place(line: &str) -> Result<Place> {
    let (page, caption) = line.split_once(" |").context("a place is `<page> | <caption>`")?;
    Ok((page.to_string(), caption.trim_start().to_string()))
}

/// What is said of one thing by hand: a word, what follows it, and its line in the file.
#[derive(Clone, Debug)]
pub struct Said {
    pub key: String,
    pub value: String,
    pub line: usize,
}

/// One block of `prose.txt`.
#[derive(Clone, Debug, Default)]
pub struct Block {
    /// `formats Anchor by uint16`, `by hand Component`, `structure Panose` or `not yet: <why>`; nothing where the places are all.
    pub head: String,
    /// The tables of the pages that it is about, and what follows each in the file: ` to <field>`.
    pub places: Vec<Place>,
    pub comment: String,
    pub lines: Vec<Said>,
    pub line: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    pub name: String,
    pub namespace: String,
    pub comment: String,
    /// `words`, `itself`, `import` and `functions`, which hold in the whole module.
    pub lines: Vec<Said>,
    pub blocks: Vec<Block>,
}

/// The modules of `prose.txt`, in their order.
pub fn prose(text: &str) -> Result<Vec<Module>> {
    let mut modules: Vec<Module> = Vec::new();
    let mut in_block = false;
    for (line, number) in text.lines().zip(1..) {
        let at = || format!("prose.txt, line {number}: `{line}`");
        if line.starts_with('#') {
            continue;
        }
        if line.is_empty() {
            in_block = false;
            continue;
        }
        if let Some(rest) = line.strip_prefix("module ") {
            let (name, namespace) = rest.split_once(" in ").with_context(at)?;
            modules.push(Module { name: name.into(), namespace: namespace.into(), ..Module::default() });
            continue;
        }
        let module = modules.last_mut().with_context(at)?;
        if let Some(rest) = line.strip_prefix("  ") {
            let block = module.blocks.last_mut().filter(|_| in_block).with_context(at)?;
            if let Some(comment) = rest.strip_prefix("> ") {
                add(&mut block.comment, comment);
            } else {
                let (key, value) = rest.split_once(' ').with_context(at)?;
                block.lines.push(Said { key: key.into(), value: value.into(), line: number });
            }
            continue;
        }
        if let Some(comment) = line.strip_prefix('>').map(str::trim_start) {
            ensure!(module.blocks.is_empty(), "{} is under a block", at());
            add(&mut module.comment, comment);
        } else if let Some((key, value)) =
            line.split_once(' ').filter(|(key, _)| ["words", "itself", "import", "functions"].contains(key))
        {
            module.lines.push(Said { key: key.into(), value: value.into(), line: number });
        } else {
            if !in_block {
                module.blocks.push(Block { line: number, ..Block::default() });
                in_block = true;
            }
            let block = module.blocks.last_mut().expect("one was just added");
            ensure!(block.lines.is_empty() && block.comment.is_empty(), "{} comes after its lines", at());
            if line.contains(" |") {
                block.places.push(place(line).with_context(at)?);
            } else {
                ensure!(block.places.is_empty() && block.head.is_empty(), "{} is of another block", at());
                block.head = line.into();
            }
        }
    }
    Ok(modules)
}

/// One more line of a comment.
pub fn add(comment: &mut String, line: &str) {
    if !comment.is_empty() {
        comment.push('\n');
    }
    comment.push_str(line);
}

impl Block {
    pub fn get(&self, key: &str) -> Option<&Said> {
        self.lines.iter().find(|said| said.key == key)
    }
}

impl Module {
    /// The strings before the `=` of the lines with a key, and what follows it.
    pub fn words(&self, key: &str) -> impl Iterator<Item = (Vec<&str>, &str)> {
        self.lines.iter().filter(move |said| said.key == key).map(|said| {
            let (words, meaning) = said.value.rsplit_once(" = ").unwrap_or((&said.value, ""));
            (words.split('"').skip(1).step_by(2).collect(), meaning)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: what is said by hand is read with the module and the table that it is of.
    #[test]
    fn prose_is_read() {
        let text = "module A in Fonts.A\n> All.\nwords \"B table\" \"B tables\" = B\n\na | H, version 1\na | H, version 2\n  name H\n  > One.\n  > Two.\n  n count 2\n\nformats F by uint16\n  > F.\n";
        let modules = prose(text).unwrap();
        let [module] = &modules[..] else { panic!("one module") };
        assert_eq!((module.namespace.as_str(), module.comment.as_str()), ("Fonts.A", "All."));
        assert_eq!(module.words("words").collect::<Vec<_>>(), [(vec!["B table", "B tables"], "B")]);
        assert_eq!((module.blocks[0].places.len(), module.blocks[0].comment.as_str()), (2, "One.\nTwo."));
        assert_eq!(
            module.blocks[0].get("n").map(|said| (said.value.as_str(), said.line)),
            Some(("count 2", 10))
        );
        assert_eq!(module.blocks[1].head, "formats F by uint16");
        assert!(prose("a | b\n").is_err() && prose("module A in B\n  n count 2\n").is_err());
    }
}
