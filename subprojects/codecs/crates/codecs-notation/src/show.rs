//! What the commands show that are for people: how a text is numbered, and what is made of it.

use std::path::Path;

use anyhow::Result;
use units::marks::Declarations;

use crate::coverage::LEAN;
use crate::markdown::{Kind, Section};
use crate::marks::Known;
use crate::scopes::Kind as Of;
use crate::text::Text;
use crate::words::phrases::paragraph;

/// Signs with their numbers, from 1, a line for each.
pub fn numbered(signs: impl IntoIterator<Item = String>) -> String {
    let own = signs.into_iter().enumerate().map(|(at, own)| format!("{} {own}", at + 1));
    own.collect::<Vec<_>>().join("\n")
}

/// The signs of a paragraph.
pub fn words(sections: &[Section], section: &str, number: usize) -> Result<String> {
    let paragraph = paragraph(sections, section, number)?;
    Ok(numbered(paragraph.signs().iter().map(|sign| sign.text.clone())))
}

/// The paragraphs of a section and of those in it with their numbers, and where its pieces and tables stand.
pub fn paragraphs(sections: &[Section], section: &str) -> String {
    let mut out = String::new();
    for own in
        sections.iter().filter(|own| own.number == section || own.number.starts_with(&format!("{section}.")))
    {
        out.push_str(&format!("## {} {}\n", own.number, own.title));
        let (mut at, mut piece, mut table) = (0, 0, 0);
        for block in &own.blocks {
            let number = |count: usize| block.units.as_ref().map_or(count, |own| own.first);
            let line = match block.kind {
                Kind::Prose => {
                    at += 1;
                    let text =
                        block.source.split_whitespace().collect::<Vec<_>>().join(" ").replace('\\', "");
                    format!("{}{} {text}", number(at), " ".repeat(block.depth))
                }
                Kind::Code | Kind::Syntax => {
                    piece += 1;
                    format!("  (piece {}, {} lines)", number(piece), block.source.lines().count())
                }
                Kind::Table => {
                    table += 1;
                    format!("  (table {})", number(table))
                }
                Kind::Picture => "  (a picture)".into(),
                _ => continue,
            };
            out.push_str(&line);
            out.push('\n');
        }
    }
    out
}

/// The paragraphs that a form holds, by their places, and those whose form does not hold, with why.
pub fn forms(text: &Text) -> Result<String> {
    let known = Known::of(text)?;
    let lean = Declarations::of(Path::new(LEAN))?;
    let mut out = String::new();
    for own in &text.sections {
        let blocks = own.blocks.iter().enumerate().filter(|(_, block)| block.kind == Kind::Prose);
        for (number, (at, _)) in blocks.enumerate() {
            match known.form(own, at, &text.marks, &lean)? {
                Some(Ok(form)) => out.push_str(&format!("{}/{} {form}\n", own.number, number + 1)),
                Some(Err(why)) => out.push_str(&format!("{}/{} open: {why}\n", own.number, number + 1)),
                None => {}
            }
        }
    }
    Ok(out)
}

/// Whether all of a text is read and gives the text back: says what is not, and how much there is of each kind.
pub fn is_whole(text: &Text) -> Result<bool> {
    use crate::processes::State;
    let name = text.spec.name.to_uppercase();
    if text.spec.is_begun {
        return is_begun(text);
    }
    let mut good = true;
    for open in &text.open {
        let how = if open.is_meant { "left out" } else { "not read" };
        println!("codecs-notation: {} is {how}: {}", open.place, open.why);
        good &= open.is_meant;
    }
    for own in text.open()? {
        println!("codecs-notation: {own}");
        good = false;
    }
    let syntax = text.pieces.iter().filter(|piece| piece.is_syntax).count();
    println!(
        "codecs-notation: {name}: {syntax} syntax tables and {} blocks of code are read, and give the text back; {} constants",
        text.pieces.len() - syntax,
        text.constants.len()
    );
    let count = |own: &State| text.processes.states.values().filter(|state| *state == own).count();
    println!(
        "codecs-notation: {name}: {} processes and functions from its words: {} paragraphs are read, {} by hand, {} say nothing that is done, {} ask \
        something of streams, and {} are held elsewhere",
        text.processes.routines.len(),
        count(&State::Read),
        count(&State::ByHand),
        count(&State::Remark),
        count(&State::Requires),
        count(&State::Elsewhere)
    );
    let tables = text.check_sizes()?;
    println!("codecs-notation: {name}: {tables} tables of numbers have the sizes that they say");
    text.check_names()?;
    Ok(good)
}

/// How far a text is read of which some is still open. It is no longer one of these when nothing is.
fn is_begun(text: &Text) -> Result<bool> {
    let name = text.spec.name.to_uppercase();
    let pieces = text.open.iter().filter(|own| !own.is_meant).count();
    let open = text.open()?.len();
    println!(
        "codecs-notation: {name}: {} pieces of notation are read and give the text back, {pieces} are not; {open} places are open, which `codecs-notation {} open` shows",
        text.pieces.len(),
        name.to_lowercase()
    );
    text.check_names()?;
    Ok(pieces + open > 0)
}

/// The statements that are made of the words about a process, by its name or its section.
pub fn steps(text: &Text, name: &str) -> String {
    let mut out = String::new();
    let all = text.processes.routines.iter();
    for own in all.filter(|own| own.function.name == name || own.section == name) {
        let inputs = own.function.parameters.join(", ");
        out.push_str(&format!(
            "{} {}( {inputs} ) -> {}\n",
            own.section,
            own.function.name,
            own.outputs.join(", ")
        ));
        for step in &own.function.body {
            let mut signs = Vec::new();
            step.signs(&mut signs);
            out.push_str(&format!("  {}\n", signs.join(" ")));
        }
    }
    let all = text.routines().unwrap_or_default();
    for own in all.iter().filter(|own| own.kind == Of::Code && own.function.name == name) {
        for step in &own.function.body {
            let mut signs = Vec::new();
            step.signs(&mut signs);
            out.push_str(&format!("  {}\n", signs.join(" ")));
        }
    }
    for step in text.processes.behind.get(name).into_iter().flatten() {
        let mut signs = Vec::new();
        step.signs(&mut signs);
        out.push_str(&format!("  {}\n", signs.join(" ")));
    }
    out
}
