//! Whole texts: their pieces of code with the sections that they stand in, the slips that are corrected, and a module of Lean for each.

use std::path::Path;

use anyhow::{Context as _, Result, bail};
use codecs_notation::markdown::Kind;
use codecs_notation::pdfs::{self, How};
use generated::Files;
use versions::VersionSet;

use crate::lean::{Placed, definitions};
use crate::{Item, parse};

/// A text with classes.
pub struct Text {
    /// Its name in `external.toml`.
    pub input: &'static str,
    /// The module that its classes are in.
    pub module: &'static str,
    /// Its files, the text itself first and then its amendments.
    pub files: &'static [&'static str],
    /// What the module says of it.
    pub title: &'static str,
}

/// A piece of code with its section, or the name of the heading above it.
pub struct Piece {
    /// The place of its file among those of the text.
    file: usize,
    pub section: String,
    pub source: String,
}

/// One of a text's slips, and what is read instead.
struct Correction {
    section: String,
    line: usize,
    there: String,
    read: String,
}

impl Text {
    pub fn pieces(&self, set: &VersionSet) -> Result<Vec<Piece>> {
        let directory = set.directory(self.input)?;
        let mut out = Vec::new();
        for (at, file) in self.files.iter().enumerate() {
            let path = directory.join(file);
            if file.ends_with(".html") {
                let html =
                    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                out.extend(of_page(&html).with_context(|| path.display().to_string())?);
                continue;
            }
            // An amendment has no sections of its own: it names those of the text that it changes. Its annexes have numbers.
            let amendment = if at == 0 { String::new() } else { format!("amendment {at}, ") };
            for own in pdfs::read(&path, "", How::Tagged, &pdfs::names(set)?)? {
                let place = |line: usize| {
                    if own.number.is_empty() { format!("page {line}") } else { own.number.clone() }
                };
                let code = own.blocks.iter().filter(|block| block.kind == Kind::Code);
                out.extend(code.map(|block| Piece {
                    file: at,
                    section: format!("{amendment}{}", place(block.line)),
                    source: block.source.trim_end().to_string(),
                }));
            }
        }
        Ok(out)
    }

    /// Its classes and functions in their order, all of them, with the slips corrected.
    fn classes(&self, set: &VersionSet, slips: &str) -> Result<Vec<Placed>> {
        let mut pieces = self.pieces(set)?;
        pieces.retain(|piece| parse::has_class(&piece.source));
        for own in corrections(slips, self.input)? {
            own.apply(&mut pieces).with_context(|| self.input)?;
        }
        let mut out: Vec<(usize, Placed)> = Vec::new();
        for piece in pieces {
            let items =
                parse::read(&piece.source).with_context(|| format!("{}, {}", self.input, piece.section))?;
            for item in items {
                // What an amendment defines again takes the place of what was there.
                if let Item::Class(class) = &item {
                    out.retain(|(file, own)| {
                        *file == piece.file
                            || !matches!(&own.item, Item::Class(own) if own.name == class.name)
                    });
                }
                out.push((piece.file, Placed { place: piece.section.clone(), item }));
            }
        }
        Ok(out.into_iter().map(|(_, own)| own).collect())
    }
}

impl Correction {
    fn apply(&self, pieces: &mut [Piece]) -> Result<()> {
        // A section can have several pieces: the line says which.
        let is_there = |piece: &Piece| {
            let line = self.line.checked_sub(1).and_then(|at| piece.source.lines().nth(at));
            piece.section == self.section && line.is_some_and(|line| line.matches(&self.there).count() == 1)
        };
        let mut those = pieces.iter_mut().filter(|piece| is_there(piece));
        let (Some(piece), None) = (those.next(), those.next()) else {
            bail!("{}: `{}` isn't once in line {} of just one piece", self.section, self.there, self.line);
        };
        let lines = piece.source.lines().enumerate().map(|(at, line)| {
            if at + 1 == self.line { line.replace(&self.there, &self.read) } else { line.to_string() }
        });
        piece.source = lines.collect::<Vec<_>>().join("\n");
        Ok(())
    }
}

/// The corrections of a text, from lines as `iso14496-12 8.12.6.2 6: (32 => (32)`.
fn corrections(slips: &str, input: &str) -> Result<Vec<Correction>> {
    let mut out = Vec::new();
    for line in slips.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        let wrong = || format!("a line of `corrections.txt` that is none: {line}");
        let (place, change) = line.split_once(": ").with_context(wrong)?;
        let (there, read) = change.split_once(" => ").with_context(wrong)?;
        let (text, place) = place.split_once(' ').with_context(wrong)?;
        let (section, line) = place.rsplit_once(' ').with_context(wrong)?;
        if text == input {
            out.push(Correction {
                section: section.into(),
                line: line.parse()?,
                there: there.into(),
                read: read.into(),
            });
        }
    }
    Ok(out)
}

/// The modules of some texts, and how many classes and functions each has. Their namespace is that of the directory: `Mp4.Gen`.
pub fn modules(
    texts: &[Text],
    set: &VersionSet,
    slips: &str,
    namespace: &str,
) -> Result<(Files, Vec<(&'static str, usize)>)> {
    for line in slips.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        let is_known = texts.iter().any(|own| line.starts_with(&format!("{} ", own.input)));
        anyhow::ensure!(is_known, "a correction of a text that is not read here: {line}");
    }
    let mut files = Vec::new();
    let mut counts = Vec::new();
    for own in texts {
        let classes = own.classes(set, slips)?;
        let (module, title) = (own.module, own.title);
        let head = format!(
            "import Raster.Sdl\n\n/-!\n# {title}\n\nThe classes of its boxes, by the section in which each stands. A program writes this from the text.\n-/\n\nnamespace \
             {namespace}.{module}\n\nopen Raster.Sdl\n\n"
        );
        let body = definitions(&classes).with_context(|| own.input)?;
        files.push((format!("{module}.lean"), format!("{head}{body}\nend {namespace}.{module}\n")));
        counts.push((own.input, classes.len()));
    }
    Ok((generated::files(files)?, counts))
}

/// `gen` and `gen --check` of a program with some texts; `false` when something in the directory is not what they give.
pub fn generate(
    texts: &[Text],
    set: &VersionSet,
    slips: &str,
    namespace: &str,
    directory: &Path,
    is_check: bool,
) -> Result<bool> {
    let (files, counts) = modules(texts, set, slips, namespace)?;
    let counts: Vec<String> = counts.iter().map(|(input, count)| format!("{count} of {input}")).collect();
    println!("classes: {}", counts.join(", "));
    if is_check {
        return generated::is_right(directory, &files);
    }
    println!("{}", generated::write(directory, &files)?);
    Ok(true)
}

/// The pieces of code of a page, by the names of the headings above them.
fn of_page(html: &str) -> Result<Vec<Piece>> {
    let mut out = Vec::new();
    let mut section = String::new();
    let mut rest = html;
    while let Some(at) = rest.find('<') {
        rest = &rest[at..];
        // What is written for the browser is none of the text.
        if let Some(name) = ["script", "style"].iter().find(|name| rest[1..].starts_with(**name)) {
            let close = format!("</{name}>");
            rest = &rest
                [rest.find(&close).with_context(|| format!("`{name}` without its end"))? + close.len()..];
            continue;
        }
        let end = rest.find('>').context("a tag without its end")?;
        let tag = &rest[..end];
        if let [b'<', b'h', b'1'..=b'6', ..] = tag.as_bytes()
            && let Some(id) = attribute(tag, "id")
        {
            section = id.to_string();
        }
        if tag.starts_with("<pre") {
            let close = rest.find("</pre>").context("`pre` without its end")?;
            out.push(Piece { file: 0, section: section.clone(), source: text(&rest[end + 1..close])? });
            rest = &rest[close..];
        } else {
            rest = &rest[end..];
        }
    }
    Ok(out)
}

fn attribute<'a>(tag: &'a str, name: &str) -> Option<&'a str> {
    let own = tag.split_once(&format!(" {name}=\""))?.1;
    own.split_once('"').map(|(own, _)| own)
}

/// The characters of some HTML without its tags.
fn text(html: &str) -> Result<String> {
    let mut out = String::new();
    let mut rest = html;
    loop {
        let Some(at) = rest.find(['<', '&']) else {
            out.push_str(rest);
            return Ok(out);
        };
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        if rest.starts_with('<') {
            rest = &rest[rest.find('>').context("a tag without its end")? + 1..];
            continue;
        }
        let end = rest.find(';').context("a reference without its end")?;
        out.push(match &rest[..end] {
            "&lt" => '<',
            "&gt" => '>',
            "&amp" => '&',
            "&quot" => '"',
            "&#39" => '\'',
            other => bail!("`{other};` is not known here"),
        });
        rest = &rest[end + 1..];
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR5: the code of a page is under its heading, and what is written for the browser is not read.
    #[test]
    fn pages_have_pieces_under_their_headings() {
        let html = "<style>a > b { }</style><h2 class=\"x\" id=\"lids\">Lids</h2><p>A</p><pre class=\"c\"><b>if</b> (a &lt; 2)</pre><script>'<pre>'</script><pre>b</pre>";
        let pieces = of_page(html).unwrap();
        let found: Vec<(&str, &str)> = pieces.iter().map(|own| (&*own.section, &*own.source)).collect();
        assert_eq!(found, [("lids", "if (a < 2)"), ("lids", "b")]);
        assert!(of_page("<pre>a").is_err() && text("a &star; b").is_err());
    }

    /// spec 066 FR5: a slip is corrected in its line, and a correction that finds nothing, or two places, is refused.
    #[test]
    fn slips_of_classes_are_corrected_in_their_lines() {
        let slips = "# why\nlids 1.2 2: a => a;\nkeys 3 1: b => c\n";
        let own = corrections(slips, "lids").unwrap();
        let piece =
            |section: &str, source: &str| Piece { file: 0, section: section.into(), source: source.into() };
        let mut pieces = [piece("1.2", "x\n b"), piece("1.2", "x\n a\n y"), piece("1.3", "x\n a")];
        own[0].apply(&mut pieces).unwrap();
        assert_eq!((own.len(), &*pieces[1].source, &*pieces[2].source), (1, "x\n a;\n y", "x\n a"));
        let mut twice = [piece("1.2", "\na"), piece("1.2", "\na")];
        assert!(own[0].apply(&mut twice).is_err() && own[0].apply(&mut pieces[..1]).is_err());
        assert!(corrections("lids 1: a", "lids").is_err());
    }
}
