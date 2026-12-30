//! Pages in reStructuredText: those of the core document, of the legacy instructions, and what a proposal has in the place of one.

use anyhow::{Result, bail};

use crate::{Is, Paragraph};

/// What a block is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
    Text,
    /// A note or a footnote.
    Aside,
    Formula,
    Program,
    Table,
    /// Places that show definitions of the source: `$${rule: …}`.
    Quotes,
}

pub struct Block {
    pub of: Of,
    /// How far it stands to the right.
    pub indent: usize,
    pub text: String,
}

/// A part of a file under one title.
pub struct Section {
    /// As the text writes it.
    pub title: String,
    /// The titles around it and its own, from the outside in.
    pub path: String,
    pub blocks: Vec<Block>,
}

impl Section {
    /// Its title and all that it says, but for notes.
    pub fn says(&self) -> String {
        let blocks =
            self.blocks.iter().filter(|block| block.of != Of::Aside).map(|block| block.text.as_str());
        std::iter::once(self.title.as_str()).chain(blocks).collect::<Vec<_>>().join("\n")
    }
}

/// The line under a title: one sign, again and again.
fn is_line(line: &str) -> bool {
    let first = line.chars().next();
    line.len() >= 3
        && first.is_some_and(|c| c.is_ascii_punctuation() && c != ':')
        && line.chars().all(|c| Some(c) == first)
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// What stands in a directive, and none if it is not in the published text: an entry of the index, a label or a comment.
fn directive(name: &str) -> Result<Option<Of>> {
    Ok(match name.split_once("::").map(|(word, _)| word) {
        Some("note") => Some(Of::Aside),
        Some("math") => Some(Of::Formula),
        Some("code-block") => Some(Of::Program),
        Some("index" | "todo") => None,
        // A label starts with `_`, and a comment has several words.
        Some(word) if !word.contains(' ') && !word.starts_with('_') => {
            bail!("the directive {word} is not known")
        }
        _ => name.starts_with("[#").then_some(Of::Aside),
    })
}

/// A page by its titles, with what stands under each.
pub fn sections(text: &str) -> Result<Vec<Section>> {
    let lines: Vec<&str> = text.lines().map(str::trim_end).collect();
    let mut out = vec![Section { title: String::new(), path: String::new(), blocks: vec![] }];
    // The signs under titles, from the outside in: each is of the level where it comes first.
    let mut signs: Vec<char> = Vec::new();
    let mut titles: Vec<String> = Vec::new();
    // The directives that what follows belongs to, from the outside in, by how far each stands to the right.
    let mut inside: Vec<(usize, Option<Of>)> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if lines[i].is_empty() {
            i += 1;
            continue;
        }
        let at = indent(lines[i]);
        if at == 0 && !is_line(lines[i]) && lines.get(i + 1).is_some_and(|next| is_line(next)) {
            let sign = lines[i + 1].chars().next().unwrap_or_default();
            let level = signs.iter().position(|s| *s == sign).unwrap_or(signs.len());
            signs.truncate(level);
            signs.push(sign);
            titles.truncate(level);
            titles.push(plain(lines[i]));
            out.push(Section { title: lines[i].to_string(), path: titles.join(", "), blocks: vec![] });
            inside.clear();
            i += 2;
            continue;
        }
        // A directive ends where a line stands as far to the left as it does.
        while inside.last().is_some_and(|(of, _)| at <= *of) {
            inside.pop();
        }
        // What is in a directive is a part of it, but for an example in a note.
        let is_new = |name: &&str| match inside.last() {
            None => true,
            Some((_, Some(Of::Aside))) => name.trim_start().starts_with("code-block::"),
            Some(_) => false,
        };
        let name = lines[i].trim_start().strip_prefix("..").filter(is_new);
        let mut end = i + 1;
        let is_of = |line: &str| name.is_none() || indent(line) > at;
        while end < lines.len() && !lines[end].is_empty() && is_of(lines[end]) {
            end += 1;
        }
        let mut text = lines[i..end].join("\n");
        if let Some(name) = name {
            let name = name.trim_start();
            inside.push((at, directive(name)?));
            // A footnote starts in the line that names it.
            if !name.starts_with("[#") {
                text = lines[i + 1..end].join("\n");
            }
        }
        i = end;
        let Some(section) = out.last_mut() else { continue };
        let of = match inside.last().copied() {
            Some((_, None)) => continue,
            // A formula is there from its directive on, and goes on after a blank line.
            Some((_, Some(of @ (Of::Formula | Of::Program)))) => {
                match section.blocks.last_mut().filter(|_| name.is_none()) {
                    Some(last) => last.text += &format!("\n{text}"),
                    None => section.blocks.push(Block { of, indent: at, text }),
                }
                continue;
            }
            _ if text.trim().is_empty() => continue,
            _ if text.trim_start().starts_with("$${") => Of::Quotes,
            Some((_, Some(of))) => of,
            None if text.starts_with("==") => Of::Table,
            None => Of::Text,
        };
        section.blocks.push(Block { of, indent: at, text });
    }
    Ok(out)
}

/// The text without its markup: a reference is what it shows.
pub fn plain(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('`') {
        let (before, after) = rest.split_at(at);
        // `:role:` before the quotation mark.
        let role = before.strip_suffix(':').and_then(|b| b.rfind(':')).unwrap_or(before.len());
        out.push_str(&before[..role]);
        let Some((inside, after)) = after[1..].split_once('`') else { break };
        out.push_str(inside.split_once(" <").map_or(inside, |(shown, _)| shown));
        rest = after;
    }
    out.push_str(rest);
    let out = out.replace(['|', '\\', '*'], "");
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Whether a paragraph is a step of a list with numbers: `1. …`, `a. …`.
pub fn is_step(text: &str) -> bool {
    text.trim_start().split_once(". ").is_some_and(|(n, _)| {
        n == "#"
            || !n.is_empty() && n.len() < 3 && n.chars().all(|c| c.is_ascii_digit())
            || n.len() == 1 && n.chars().all(|c| c.is_ascii_lowercase())
    })
}

/// A page for `texts`. Steps that follow each other are one paragraph, and what shows definitions of the source is none: they are the source's.
pub fn page(text: &str) -> Result<Vec<crate::Section>> {
    let mut out = Vec::new();
    for section in sections(text)? {
        let mut paragraphs: Vec<Paragraph> = Vec::new();
        let mut is_in_steps = false;
        for Block { of, indent, text } in &section.blocks {
            is_in_steps = *of == Of::Text && (is_step(text) || is_in_steps && *indent > 0);
            let (is, words) = match of {
                Of::Quotes => continue,
                Of::Text if is_in_steps => (Is::Algorithm, plain(text)),
                Of::Text => (Is::Prose, plain(text)),
                Of::Aside => {
                    // `.. [#name] …` is a footnote.
                    let own = text.trim_start();
                    (Is::Prose, format!("Note: {}", plain(own.strip_prefix("..").unwrap_or(own))))
                }
                Of::Formula if text.contains("\\production{") => (Is::Grammar, text.clone()),
                Of::Formula => (Is::Rules, text.clone()),
                Of::Program => (Is::Example, text.clone()),
                Of::Table => (Is::Table, text.clone()),
            };
            // `y^? }` has a question mark that ends no sentence, and `~` is a space of its notation.
            let words = words.replace("^? ", "^?~");
            match paragraphs.last_mut().filter(|last| is_in_steps && last.is == Is::Algorithm) {
                Some(last) => *last = Paragraph::new(is, &format!("{} {words}", last.words)),
                None => paragraphs.push(Paragraph::new(is, &words)),
            }
        }
        out.push(crate::Section { name: section.path, paragraphs });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR4, spec 004 FR25: the steps of an instruction are one paragraph, a formula is one, and what shows the source is none. A footnote and a
    /// sentence with `^?` in it are not cut.
    #[test]
    fn documents_have_sections() {
        let text = "Execution\n=========\n\n.. index:: x\n.. _exec:\n\n:math:`\\WAIT~x`\n---------------\n\nIt :ref:`waits <y>` for :math:`\\{ x^? \\}`.\n\n1. Let :math:`F` be it.\n\n   a. Stop.\n\n2. Trap.\n\n\
                    .. note::\n   So it is.\n\n.. [#f]\n   As it was.\n\n.. math::\n   a &=& b \\\\\n\n   c\n\n$${rule: Step/wait}\n\n.. math::\n   \\production{x} & y\n";
        let shown: Vec<String> = page(text)
            .unwrap()
            .iter()
            .flat_map(|own| own.paragraphs.iter().map(|p| format!("{} | {:?} | {}", own.name, p.is, p.words)))
            .collect();
        assert_eq!(
            shown,
            [
                "Execution, WAIT~x | Prose | It waits for { x^?~}.",
                "Execution, WAIT~x | Algorithm | 1. Let F be it. a. Stop. 2. Trap.",
                "Execution, WAIT~x | Prose | Note: So it is.",
                "Execution, WAIT~x | Prose | Note: [#f] As it was.",
                "Execution, WAIT~x | Rules | a &=& b \\\\ c",
                "Execution, WAIT~x | Grammar | \\production{x} & y",
            ]
        );
    }
}
