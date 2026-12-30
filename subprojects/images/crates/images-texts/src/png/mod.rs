//! PNG 3, for what it says formally: its tables, and the values that stand beside them (spec 066 FR1, FR18).

mod chunks;
mod data;
mod examples;
mod filters;
mod gamma;
mod order;
mod values;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use crate::fields::{Field, Fields, Size};
use crate::lean::Module;
use crate::table::Table;

/// The Lean files, by their names in the directory.
pub fn files(png: &mut Reading) -> Result<Vec<(String, String)>> {
    let types = chunks::types(png)?;
    let chunk = chunks::module(png, &types)?;
    let (data, fields) = data::module(png, &types)?;
    let values = values::module(png, &types, &fields)?;
    let order = order::module(png, &types)?;
    let filters = filters::module(png)?;
    let examples = examples::module(png, &types)?;
    let zlib = zlib(png)?;
    let gamma = gamma::module(png)?;
    left_out(png)?;
    Ok([chunk, data, values, order, filters, zlib, gamma, examples].map(Module::file).to_vec())
}

/// The structure of a zlib datastream (§10.1). RFC 1950 defines it, so what is here is only what `Images` holds to that.
fn zlib(png: &mut Reading) -> Result<Module> {
    let about = "What the text says of zlib datastreams (PNG 3 §10.1), which RFC 1950 defines.";
    let mut out = Module::new("Png.Zlib", "PNG 3", about, &[]);
    let fields = Fields::read(&table(png, "§10.1", None)?)?;
    let fields = &fields.only()?.fields;
    let at = fields
        .iter()
        .position(|field| field.size == Size::Some)
        .context("no field has any number of bytes")?;
    let count = |fields: &[Field]| -> Result<usize> {
        let own = |field: &Field| match field.size {
            Size::Exactly(count) => Ok(count),
            _ => bail!("`{}` has {}", field.name, field.says()),
        };
        fields.iter().map(own).sum()
    };
    let says: Vec<String> = fields.iter().map(|field| format!("{}: {}", field.name, field.says())).collect();
    let about = format!(
        "How many bytes stand before and behind the compressed data blocks: {} (§10.1).",
        says.join(", ")
    );
    out.define(
        "zlibBytes",
        &about,
        "Nat × Nat",
        &format!("({}, {})", count(&fields[..at])?, count(&fields[at + 1..])?),
    );
    let sentence = "For PNG compression method 0, the zlib compression method/flags code shall specify method code {n} (deflate compression) \
                    and an LZ77 window size of not more than {n} bytes.";
    let [method, window] = png.numbers::<2>("§10.1", sentence)?;
    let about = |what: &str| {
        format!(
            "{what}: \"{}\" (§10.1).",
            sentence.replacen("{n}", &method.to_string(), 1).replacen("{n}", &window.to_string(), 1)
        )
    };
    out.define("zlibMethod", &about("The method code of zlib"), "Nat", &method.to_string());
    out.define("mostWindow", &about("The largest window"), "Nat", &window.to_string());
    Ok(out)
}

/// The tables that the library has nothing of, each with the reason.
fn left_out(png: &mut Reading) -> Result<()> {
    png.leave_table(
        "§4.7",
        "| Type of information | Description |",
        "it is an overview of the ancillary chunks, and the section of each says what its data are",
    )?;
    png.leave_table(
        "§5.6",
        "| Symbol | Meaning |",
        "it says how the lattice diagrams are drawn, which are no text; table 7 has their rules",
    )?;
    png.leave_table(
        "§D",
        "| Operator | Description |",
        "it tells who does not know C what the signs of the code mean",
    )
}

/// The next table of a section, with the paragraph above it that is its title.
fn table(png: &mut Reading, section: &str, title: Option<&str>) -> Result<Table> {
    if let Some(title) = title {
        png.says(section, title)?;
    }
    Table::read(&png.next(section, Form::Notation)?).with_context(|| format!("the table in {section}"))
}

/// The number that a word is.
fn word(word: &str) -> Result<usize> {
    const WORDS: [&str; 11] =
        ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"];
    let found = WORDS.iter().position(|own| *own == word);
    found.with_context(|| format!("`{word}` is no number"))
}

/// A decimal number as a fraction without a common divisor: `0.00002` is 1/50000.
fn decimal(text: &str) -> Result<(u64, u64)> {
    let (whole, part) = text.split_once('.').unwrap_or((text, ""));
    let is_number = |digits: &str| digits.bytes().all(|b| b.is_ascii_digit());
    ensure!(
        !whole.is_empty() && is_number(whole) && is_number(part) && !text.ends_with('.'),
        "`{text}` is no number"
    );
    let denominator = 10_u64.checked_pow(u32::try_from(part.len())?).context("too many digits")?;
    let numerator: u64 = format!("{whole}{part}").parse()?;
    let (mut a, mut b) = (numerator, denominator);
    while b > 0 {
        (a, b) = (b, a % b);
    }
    if a == 0 {
        bail!("`{text}` is nothing");
    }
    Ok((numerator / a, denominator / a))
}
