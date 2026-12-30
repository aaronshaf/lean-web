//! What the pages on bitmaps and on resource files show in code: the structures at the beginning of a group of icons or cursors, a small bitmap file with all of its bytes, and two lots of
//! compressed pixels with what they mean.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use crate::lean::{Module, comment, quoted};
use crate::table::Table;

/// The names of the two kinds of resources, and the structures that have nothing but numbers.
const KINDS: [&str; 2] = ["RES_CURSOR", "RES_ICON"];
const STRUCTURES: [&str; 4] = ["NEWHEADER", "ICONRESDIR", "CURSORDIR", "LOCALHEADER"];

/// The members of a structure of C: `WORD Reserved;`.
fn members(code: &str, name: &str) -> Result<Vec<(String, u64)>> {
    let lines: Vec<&str> = code.lines().map(str::trim).filter(|line| !line.is_empty()).collect();
    let ["typedef struct {", inside @ .., last] = &lines[..] else { bail!("`{code}` is no structure") };
    ensure!(
        [format!("}} {name};"), format!("}} {name}, *{name};")].contains(&last.to_string()),
        "`{last}` is not the end of {name}"
    );
    inside
        .iter()
        .map(|line| {
            let words: Vec<&str> = line
                .strip_suffix(';')
                .with_context(|| format!("`{line}` has no end"))?
                .split_whitespace()
                .collect();
            let [of, name] = words[..] else { bail!("`{line}` is no member") };
            Ok((name.to_string(), size(of)?))
        })
        .collect()
}

/// How many bytes a number of Windows has.
fn size(of: &str) -> Result<u64> {
    Ok(match of {
        "BYTE" => 1,
        "WORD" => 2,
        "DWORD" => 4,
        _ => bail!("nobody knows the type `{of}`"),
    })
}

/// The name of a member as Lean has it: `resCount` for `ResCount`.
fn lower(name: &str) -> String {
    let mut signs = name.chars();
    signs.next().map(|first| first.to_ascii_lowercase().to_string() + signs.as_str()).unwrap_or_default()
}

/// A structure with its layout, and the comments that its page has for the members.
fn structure(text: &Reading, name: &str, members: &[(String, u64)]) -> Result<String> {
    let page = text
        .sections()
        .iter()
        .find(|section| section.name == name)
        .with_context(|| format!("{name} has no page"))?;
    let of_members = text
        .sections()
        .iter()
        .find(|section| section.name == format!("{name}.Members"))
        .with_context(|| format!("{name} has no members"))?;
    let mut said = of_members.paragraphs.iter().map(|own| own.text());
    let mut lean = format!("{}\nstructure {name} where\n", comment(&page.paragraphs[0].text(), 0));
    for (member, _) in members {
        // Its name, its type, and what it is.
        said.by_ref()
            .find(|own| own == member)
            .with_context(|| format!("the page of {name} describes no {member}"))?;
        ensure!(said.next().is_some_and(|own| own.starts_with("Type: ")), "{member} has no type");
        let about = said.next().with_context(|| format!("{member} has no words"))?;
        lean += &format!("{}\n  {} : Nat\n", comment(&about, 2), lower(member));
    }
    let layouts: Vec<String> = members.iter().map(|(_, size)| format!(".little {size}")).collect();
    let (last, before) = layouts.split_last().context("a structure without members")?;
    let layout = before.iter().map(|own| format!(".pair ({own}) <| ")).collect::<String>() + last;
    let names: Vec<String> = members.iter().map(|(name, _)| lower(name)).collect();
    let values: Vec<String> = names.iter().map(|name| format!("x.{name}")).collect();
    let bytes: u64 = members.iter().map(|(_, size)| size).sum();
    lean += &format!(
        "deriving Repr, DecidableEq, Inhabited\n\n/-- Its bytes: {bytes}. -/\ndef {name}.layout : Layout .own {name} :=\n  .map ({layout})\n    (fun ({}) => ⟨{}⟩) fun x => ({})",
        names.join(", "),
        names.join(", "),
        values.join(", ")
    );
    Ok(lean)
}

/// The rows of the table in a section, below its titles.
fn rows(text: &mut Reading, section: &str, titles: &[&str]) -> Result<Vec<Vec<String>>> {
    let table = Table::read(&text.example(&format!("§{section}"), "+---+")?)?;
    let rows = table.below(titles).with_context(|| format!("the table of {section}"))?;
    Ok(rows.iter().map(|row| row.iter().map(|cell| (*cell).to_string()).collect()).collect())
}

/// `0x0E`.
fn hexadecimal(text: &str) -> Result<usize> {
    let digits = text.strip_prefix("0x").with_context(|| format!("`{text}` is no number"))?;
    Ok(usize::from_str_radix(digits, 16)?)
}

/// Pairs of hexadecimal digits.
fn bytes(text: &str) -> Result<Vec<u8>> {
    text.split_whitespace()
        .map(|own| {
            ensure!(own.len() == 2, "`{own}` is no byte");
            u8::from_str_radix(own, 16).with_context(|| format!("`{own}` is no byte"))
        })
        .collect()
}

/// The bytes of a file, sixteen in a line behind their place.
fn dump(code: &str) -> Result<Vec<u8>> {
    let mut all = Vec::new();
    for line in code.lines() {
        let (place, own) = line.split_once(' ').with_context(|| format!("`{line}` has no place"))?;
        ensure!(
            usize::from_str_radix(place, 16).ok() == Some(all.len()),
            "`{line}` stands at {:x}",
            all.len()
        );
        all.extend(bytes(own)?);
    }
    Ok(all)
}

/// What compressed pixels expand to, a step in each line: `04 04 04`, `move current position 5 right and 1 up`, `end of line`, `end of RLE bitmap`.
fn steps(code: &str) -> Result<String> {
    let step = |line: &str| -> Result<String> {
        Ok(match line.trim() {
            "end of line" => ".endOfLine".into(),
            "end of RLE bitmap" => ".endOfBitmap".into(),
            line => match line.strip_prefix("move current position ") {
                Some(rest) => {
                    let (right, up) = rest
                        .strip_suffix(" up")
                        .and_then(|own| own.split_once(" right and "))
                        .with_context(|| format!("`{line}` goes nowhere"))?;
                    format!(".move {} {}", right.parse::<u64>()?, up.parse::<u64>()?)
                }
                None => {
                    let all = line
                        .split(' ')
                        .map(|own| Ok(u8::from_str_radix(own, 16)?.to_string()))
                        .collect::<Result<Vec<_>>>();
                    format!(".pixels [{}]", all.with_context(|| format!("`{line}` is no step"))?.join(", "))
                }
            },
        })
    };
    Ok(format!("[{}]", code.lines().map(step).collect::<Result<Vec<_>>>()?.join(", ")))
}

fn list(bytes: &[u8]) -> String {
    format!("⟨#[{}]⟩", bytes.iter().map(u8::to_string).collect::<Vec<_>>().join(", "))
}

pub fn modules(text: &mut Reading) -> Result<Vec<Module>> {
    let about = "How a group of icons or cursors begins in a resource file. That of an icon file is nearly the same (`Images.Ico`).";
    let mut out =
        Module::new("Ico.Resources", "Microsoft's pages on resource files", about, &["Raster.Layout"]);
    for name in STRUCTURES {
        let code = text.example(&format!("§{name}.Syntax"), "typedef struct {")?.text();
        let members = members(&code, name)?;
        out.put(&structure(text, name, &members)?);
        let bytes: u64 = members.iter().map(|(_, size)| size).sum();
        out.define(&format!("{name}.size"), "How many they are.", "Nat", &bytes.to_string());
    }
    // `RES_ICON 1`.
    for (row, name) in rows(text, "NEWHEADER.Members", &["Value"])?.iter().zip(KINDS) {
        let number = row[0].strip_prefix(name).with_context(|| format!("`{}` is not {name}", row[0]))?;
        out.define(
            name,
            "The number of this kind of resource.",
            "Nat",
            &number.trim().parse::<u64>()?.to_string(),
        );
    }
    // Behind one of two others, for an icon or a cursor.
    let code = text.example("§RESDIR.Syntax", "typedef struct {")?.text();
    let union = "  union\n  {\n      ICONRESDIR   Icon;\n      CURSORDIR    Cursor;\n  };\n";
    ensure!(code.contains(union), "RESDIR begins in another way: {code}");
    let rest = members(&code.replace(union, ""), "RESDIR")?;
    out.put(&structure(text, "RESDIR", &rest)?.replace(
        "structure RESDIR where\n",
        "structure RESDIR where\n  -- An `ICONRESDIR` or a `CURSORDIR` stands in front of these.\n",
    ));

    let about = "A bitmap file with all of its bytes, and compressed pixels with what they mean, as Microsoft's pages show them.";
    let mut examples =
        Module::new("Bmp.Examples", "Microsoft's pages on bitmaps", about, &["Images.Bmp.Rle"]);
    let file = dump(&text.example("§Bitmap_Storage", "0000    42 4d")?.text())?;
    examples.define("redbrick", "The file Redbrick.bmp.", "ByteArray", &list(&file));
    let places: Vec<String> = rows(text, "Bitmap_Storage", &["Structure", "Corresponding bytes"])?
        .iter()
        .map(|row| {
            let (from, to) = row[1].split_once(' ').context("a first and a last byte")?;
            Ok(format!("({}, {}, {})", quoted(&row[0]), hexadecimal(from)?, hexadecimal(to)?))
        })
        .collect::<Result<_>>()?;
    let about = "Which of its bytes are which structure, the first and the last one of each. Two of these numbers are by 1 too large (`docs/spec-issues/bitmap-slips.md`).";
    examples.define(
        "redbrickPlaces",
        about,
        "List (String × Nat × Nat)",
        &format!("[{}]", places.join(", ")),
    );
    // The members of the two later headers, whose pages say the same of them.
    let masks = rows(text, "Bitmap_Header_Types", &["Member"])?.concat();
    ensure!(masks == ["RedMask", "GreenMask", "BlueMask"], "the masks are {masks:?}");
    // The second bytes behind a 0 that are no number of pixels: the end of a line, that of the bitmap, and a move.
    let escapes = rows(text, "Bitmap_Compression", &["Value"])?.concat();
    ensure!(escapes == ["0", "1", "2"], "the bytes behind a 0 are {escapes:?}");
    for (name, beginning, expanded) in [("rle8", "[03 04]", "04 04 04"), ("rle4", "03 04 05 06", "0 4 0")] {
        let own = bytes(&text.example("§Bitmap_Compression", beginning)?.text().replace(['[', ']'], " "))?;
        examples.define(
            name,
            &format!("Pixels with {} bits, compressed.", &name[3..]),
            "ByteArray",
            &list(&own),
        );
        let own = steps(&text.example("§Bitmap_Compression", expanded)?.text())?;
        examples.define(
            &format!("{name}Expanded"),
            "What they mean, step by step.",
            "List Images.Bmp.Step",
            &own,
        );
    }
    Ok(vec![out, examples])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: a structure of C has its members with their sizes, and one with another type, without an end or of another name is refused.
    #[test]
    fn structures_are_read() {
        let code = "typedef struct {\n  WORD A;\n  DWORD      B;\n} X, *X;";
        assert_eq!(members(code, "X").unwrap(), [("A".to_string(), 2), ("B".to_string(), 4)]);
        for (from, to) in [("WORD A", "INT A"), ("A;", "A"), ("} X, *X;", "} Y;"), ("typedef ", "")] {
            assert!(members(&code.replacen(from, to, 1), "X").is_err(), "{to}");
        }
    }

    /// spec 066 FR18: the bytes of a file stand at their places, and each line of an expansion is a step.
    #[test]
    fn examples_are_read() {
        assert_eq!(dump("0000    01 02\n0002    ff").unwrap(), [1, 2, 255]);
        assert!(
            dump("0000    01 02\n0003    ff").is_err()
                && dump("0000    012").is_err()
                && dump("0000    0g").is_err()
        );
        assert_eq!(
            steps("04 1E\nmove current position 5 right and 1 up\nend of line\nend of RLE bitmap").unwrap(),
            "[.pixels [4, 30], .move 5 1, .endOfLine, .endOfBitmap]"
        );
        assert!(steps("move current position 5 up").is_err() && steps("end").is_err());
    }
}
