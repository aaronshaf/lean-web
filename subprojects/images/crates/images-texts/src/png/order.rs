//! Which chunks may stand where, and how many of them (PNG 3, §5.6, table 7), in the terms of `Images.Png.Order`.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::phrases;
use rfc_text::reading::Reading;

use super::chunks::Chunk;
use super::table;
use crate::lean::{self, Module};

fn is_there(name: &str, types: &[Chunk]) -> Result<()> {
    ensure!(types.iter().any(|chunk| chunk.name == name), "there is no chunk {name}");
    Ok(())
}

/// What a cell of the last column says, as constraints. Each has to say one of these things of chunks that there are.
fn constraints(own: &str, says: &str, types: &[Chunk]) -> Result<Vec<String>> {
    let named = |name: &str| is_there(name, types).map(|()| format!(".{name}"));
    let several = |names: &str| {
        Ok::<_, anyhow::Error>(names.split(" and ").map(named).collect::<Result<Vec<_>>>()?.join(", "))
    };
    let mut found = Vec::new();
    // Two things can stand in one cell, with `; ` or as two sentences.
    let sentences = says.trim_end_matches('.').split("; ").flat_map(|part| part.split(". "));
    for part in sentences.collect::<Vec<_>>() {
        let lower = part.to_lowercase();
        let both = |pattern: &str| {
            phrases::says(part, pattern)
                .ok()
                .filter(|said| said.place == (0..part.len()))
                .map(|said| said.values)
        };
        let constraint = if lower == "none" {
            continue;
        } else if lower == "shall be first" {
            ".first".to_string()
        } else if lower == "shall be last" {
            ".last".to_string()
        } else if part == format!("Multiple {own} chunks shall be consecutive") {
            ".consecutive".to_string()
        } else if let Some([first, second]) =
            both("If the {w} chunk is present, the {w} chunk should not be present").as_deref()
        {
            ensure!(first == own, "the row of {own} is about {first}");
            format!(".notWith {}", named(second)?)
        } else if let Some([first]) = both("One may occur before {w}").as_deref() {
            format!(".atMostOneBefore {}", named(first)?)
        } else if let Some([after]) = both("all others shall be after {w}").as_deref() {
            // The other half of the same rule.
            ensure!(
                found.last() == Some(&format!(".atMostOneBefore {}", named(after)?)),
                "the others are after another chunk"
            );
            continue;
        } else if lower.starts_with("before ") {
            // `Before first IDAT`: what is before the first one is before all of them.
            let names = part["before ".len()..].strip_prefix("first ").unwrap_or(&part["before ".len()..]);
            format!(".before [{}]", several(names)?)
        } else if lower.starts_with("after ") {
            format!(".after [{}]", several(&part["after ".len()..])?)
        } else {
            bail!("nobody knows what `{part}` says of {own}")
        };
        found.push(constraint);
    }
    Ok(found)
}

/// The module with the rules.
pub fn module(png: &mut Reading, types: &[Chunk]) -> Result<Module> {
    let about = "Which chunks may stand where in a datastream, and how many of them (PNG 3 §5.6, table 7).";
    let mut out = Module::new("Png.Order", "PNG 3", about, &["Images.Gen.Png.Chunk", "Images.Png.Order"]);
    let table = table(png, "§5.6", Some("Table 7 Chunk ordering rules"))?;
    let titles = ["Chunk name", "Multiple allowed", "Ordering constraints"];
    let parts = [
        ("Critical chunks\n(shall appear in this order, except PLTE is optional)", "critical"),
        ("Ancillary chunks\n(need not appear in this order)", "ancillary"),
    ];
    let mut rows = table.rows.iter().peekable();
    let mut seen = Vec::new();
    for (title, name) in parts {
        let own = rows.next().with_context(|| format!("no {name} chunks"))?;
        ensure!(own.is_title && own.texts() == [title], "{:?} is no title of {name} chunks", own.texts());
        // Critical ones have to be there, but for those that the title names.
        let optional = title
            .split_once("shall appear in this order, except ")
            .map(|(_, rest)| rest.trim_end_matches(" is optional)"));
        let is_required = |chunk: &str| optional.is_some_and(|optional| optional != chunk);
        optional.map_or(Ok(()), |chunk| is_there(chunk, types))?;
        let own = rows.next().with_context(|| format!("no titles of {name} chunks"))?;
        ensure!(own.is_title && own.texts() == titles, "the titles are {:?}", own.texts());
        let mut rules = Vec::new();
        while let Some(row) = rows.next_if(|row| !row.is_title) {
            let [chunk, multiple, says] = row.texts()[..] else { bail!("{:?} is no rule", row.texts()) };
            let multiple = match multiple {
                "Yes" => true,
                "No" => false,
                _ => bail!("`{multiple}` is neither yes nor no"),
            };
            is_there(chunk, types)?;
            ensure!(!seen.contains(&chunk), "{chunk} has two rules");
            seen.push(chunk);
            let own = constraints(chunk, says, types).with_context(|| chunk.to_string())?;
            let comment = lean::comment(&format!("{chunk}: {}", lean::quoted(says)), 2);
            rules.push(format!(
                "{comment}\n  ⟨.{chunk}, {}, {multiple}, [{}]⟩",
                is_required(chunk),
                own.join(", ")
            ));
        }
        let says = title.lines().last().context("a title without a line")?;
        let about = format!("The rules for {name} chunks: {} (§5.6).", lean::quoted(says));
        out.put(&format!(
            "{}\ndef {name}Chunks : List (Images.Png.Rule ChunkType) := [\n{}]",
            lean::comment(&about, 0),
            rules.join(",\n").replace("/-- ", "/- ")
        ));
    }
    ensure!(
        rows.next().is_none() && seen.len() == types.len(),
        "{} of {} chunks have a rule",
        seen.len(),
        types.len()
    );
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR1, FR18: what a cell says of the places of a chunk, in all of the ways that the table has, and nothing else.
    #[test]
    fn rules_say_where_chunks_stand() {
        let types = ["IHDR", "PLTE", "IDAT", "iCCP", "sRGB", "fcTL"].map(|name| Chunk {
            name: name.to_string(),
            title: String::new(),
            section: String::new(),
            bytes: [0; 4],
        });
        let read = |own: &str, says: &str| constraints(own, says, &types).map(|found| found.join(" ")).ok();
        for (own, says, lean) in [
            ("IHDR", "Shall be first", ".first"),
            ("PLTE", "Before first IDAT", ".before [.IDAT]"),
            ("IDAT", "Multiple IDAT chunks shall be consecutive", ".consecutive"),
            ("sRGB", "None", ""),
            ("sRGB", "After PLTE; before IDAT", ".after [.PLTE] .before [.IDAT]"),
            (
                "iCCP",
                "Before PLTE and IDAT. If the iCCP chunk is present, the sRGB chunk should not be present.",
                ".before [.PLTE, .IDAT] .notWith .sRGB",
            ),
            ("fcTL", "One may occur before IDAT; all others shall be after IDAT", ".atMostOneBefore .IDAT"),
        ] {
            assert_eq!(read(own, says).as_deref(), Some(lean), "{says}");
        }
        for (own, says) in [
            ("IDAT", "Multiple PLTE chunks shall be consecutive"),
            ("sRGB", "If the iCCP chunk is present, the sRGB chunk should not be present."),
            ("fcTL", "One may occur before IDAT; all others shall be after PLTE"),
            ("fcTL", "all others shall be after IDAT"),
            ("PLTE", "Before abCD"),
            ("PLTE", "Near IDAT"),
        ] {
            assert_eq!(read(own, says), None, "{says}");
        }
    }
}
