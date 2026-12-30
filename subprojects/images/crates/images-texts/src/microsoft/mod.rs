//! Microsoft's pages on bitmaps, icons and cursors (spec 066 FR6, FR18). `sdk-api` has a page for each structure of `wingdi.h`, with its members and their values by name; the header has their types and
//! numbers, and `windows-rs` has these. `win32-docs` says how they stand in a file, and how pixels are compressed.

mod header;
pub mod markdown;
mod resources;
mod structures;

use anyhow::{Result, ensure};
use rfc_text::reading::Reading;

use crate::lean::Module;
use header::Header;

/// Sections that only name others, and what nobody has to know who reads a file, by their titles, with the reason.
const APART: [(&str, &str); 4] = [
    ("-see-also", "it names other pages"),
    ("See also", "it names other pages"),
    ("Related topics", "it names other pages"),
    ("Requirements", "it says which versions of Windows know the structure"),
];

/// Leave these out, and see that nothing formal is left that nobody has read.
fn end(text: &mut Reading) -> Result<()> {
    let all: Vec<(String, &str)> = text
        .sections()
        .iter()
        .filter_map(|own| {
            let (_, why) = APART.iter().find(|(title, _)| *title == own.title)?;
            // A sentence would say more than names.
            let is_short = own.paragraphs.iter().all(|own| !own.text().contains(". "));
            is_short.then(|| (own.name.clone(), *why))
        })
        .collect();
    for (name, why) in all {
        text.skip_section(&format!("§{name}"), why)?;
    }
    let open = text.open_parts();
    ensure!(open.is_empty(), "nobody reads {open:?}");
    Ok(())
}

/// The Lean files from the pages about the structures, by their names in the directory.
pub fn structures(text: &mut Reading, header: &str) -> Result<Vec<(String, String)>> {
    let module = structures::module(text, &Header::read(header)?)?;
    end(text)?;
    Ok(vec![module.file()])
}

/// Those from the pages about files.
pub fn files(text: &mut Reading, _: &str) -> Result<Vec<(String, String)>> {
    let modules = resources::modules(text)?;
    end(text)?;
    Ok(modules.into_iter().map(Module::file).collect())
}
