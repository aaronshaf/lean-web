//! Values that have names, and what the tables say of them (PNG 3, §4.3, §6.1, §11 and §12.2).

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use super::data::Names as Fields;
use super::{chunks::Chunk, code, decimal, table};
use crate::lean::{self, Module, Names};
use crate::table::Table;

/// The module with all of them.
pub fn module(png: &mut Reading, types: &[Chunk], fields: &Fields) -> Result<Module> {
    let about = "The values that the text gives names and meanings to, by its tables (PNG 3 §4.3, §4.5, §6.1, §11 and §12.2).";
    let mut out = Module::new("Png.Values", "PNG 3", about, &["Images.Gen.Png.ChunkData"]);
    out.part("From a reference image to a PNG image (§4.4)");
    code::transformations(png, &mut out)?;
    images(png, &mut out)?;
    private_fields(png, fields, &mut out)?;
    out.part("Colors (§4.3, §11.3.2 and §12.2)");
    priority(png, types, &mut out)?;
    intents(png, &mut out)?;
    let times = scales(png, &mut out)?;
    srgb(png, fields, &mut out)?;
    let primaries = [
        ("ccir709", "§12.2", "Table 29 CCIR 709 primaries and D65 whitepoint"),
        ("smpteC", "§12.2", "Table 30 SMPTE-C video standard"),
    ];
    for (name, section, title) in primaries {
        chromaticities(png, name, section, title, fields, times, &mut out)?;
    }
    out.part("Texts, sizes and frames (§11.3.3, §11.3.4 and §11.3.6)");
    keywords(png, &mut out)?;
    units(png, &mut out)?;
    code::exif(png, &mut out)?;
    let kinds = [
        ("DisposeOp", "APNG_DISPOSE_OP_", "Valid values for dispose_op are:"),
        ("BlendOp", "APNG_BLEND_OP_", "Valid values for blend_op are:"),
    ];
    for (name, prefix, sentence) in kinds {
        operations(png, name, prefix, sentence, &mut out)?;
    }
    Ok(out)
}

/// The fields that can have values of somebody's own (§5.8): a sentence, and a list of them behind it.
fn private_fields(png: &mut Reading, fields: &Fields, out: &mut Module) -> Result<()> {
    let sentence = "Values greater than or equal to {n} in the following fields are private field values:";
    let [first] = png.numbers::<1>("§5.8", sentence)?;
    let about = format!("\"{}\" (§5.8)", sentence.replacen("{n}", &first.to_string(), 1));
    out.define("firstPrivateValue", &about, "Nat", &first.to_string());
    let section = png.sections().iter().find(|section| section.name == "5.8").context("there is no §5.8")?;
    let items: Vec<String> = section
        .paragraphs
        .iter()
        .filter_map(|own| own.lines[0].strip_prefix("o "))
        .map(str::to_string)
        .collect();
    let names = fields.get("IHDR").context("no fields of IHDR")?;
    let mut own = Vec::new();
    for item in items {
        png.says("§5.8", &item)?;
        let name = lean::camel(&item);
        ensure!(names.contains(&name), "IHDR has no field `{item}`");
        own.push(format!("x.{name}"));
    }
    ensure!(!own.is_empty(), "no field can have a private value");
    let about = "The values of a header that can be private (§5.8).";
    out.define("IHDR.privateFields (x : IHDR)", about, "List Nat", &lean::list(&own));
    Ok(())
}

/// The rows of a table whose first cell is a number: the number, and the other cells.
fn numbered<'a>(rows: &[Vec<&'a str>]) -> Result<Vec<(u64, Vec<&'a str>)>> {
    let row = |cells: &Vec<&'a str>| {
        let (first, rest) = cells.split_first().context("a row without cells")?;
        let number: u64 = first.parse().with_context(|| format!("`{first}` is no number"))?;
        ensure!(number.to_string() == *first, "`{first}` is written in another way");
        Ok((number, rest.to_vec()))
    };
    rows.iter().map(row).collect()
}

/// The cells of rows with so many of them.
fn cells<'a, const N: usize>(rows: Vec<Vec<&'a str>>) -> Result<Vec<[&'a str; N]>> {
    let row = |cells: Vec<&'a str>| {
        let count = cells.len();
        cells.try_into().ok().with_context(|| format!("a row with {count} cells, and not {N}"))
    };
    rows.into_iter().map(row).collect()
}

/// The types of images with their color types (§6.1, table 9), depths and samples (§11.2.1, table 12), which §4.5 lists too.
fn images(png: &mut Reading, out: &mut Module) -> Result<()> {
    out.part("The types of images (§4.5, §6.1 and §11.2.1)");
    let sentence = "Corresponding to each type is a color type, which is the sum of the following values: {n} (palette used), {n} \
                    (truecolor used) and {n} (alpha used).";
    let [palette, truecolor, alpha] = png.numbers::<3>("§6.1", sentence)?;
    let table_9 = table(png, "§6.1", Some("Table 9 PNG image types and color types"))?;
    let types = cells::<2>(table_9.below(&["PNG image type", "Color type"])?)?;
    let table_12 = table(png, "§11.2.1", Some("Table 12 Allowed combinations of color type and bit depth"))?;
    let titles = ["PNG image type", "Color type", "Allowed bit depths", "Interpretation"];
    let allowed = cells::<4>(table_12.below(&titles)?)?;
    ensure!(
        types.iter().eq(allowed.iter().map(|[name, number, ..]| [*name, *number]).collect::<Vec<_>>().iter()),
        "tables 9 and 12 have other types"
    );
    let names = Names {
        name: "ImageType",
        about: "The types of PNG images (§6.1).".to_string(),
        values: allowed
            .iter()
            .map(|[name, _, _, says]| (lean::camel(name), format!("{name}: \"{says}\" (§11.2.1)")))
            .collect(),
    };
    out.put(&names.lean());
    let numbers: Vec<u64> = types.iter().map(|[_, number]| number.parse()).collect::<Result<_, _>>()?;
    out.put(&names.numbers("colorType", "Its color type (§6.1).", &numbers));
    let depths = allowed.iter().map(|[_, _, depths, _]| {
        let numbers: Vec<u64> = depths.split(", ").map(str::parse).collect::<Result<_, _>>()?;
        Ok(format!("[{}]", numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")))
    });
    let depths: Vec<String> = depths.collect::<Result<_>>()?;
    out.put(&names.function("bitDepths", "The bit depths that it may have (§11.2.1).", "List Nat", &depths));
    // What a pixel has, by the words of the table.
    let mut samples = Vec::new();
    for ([name, _, _, says], number) in allowed.iter().zip(&numbers) {
        let own =
            says.trim_end_matches('.').strip_prefix("Each pixel is ").with_context(|| format!("`{says}`"))?;
        let (own, with) =
            own.strip_suffix(" followed by an alpha sample").map_or((own, None), |own| (own, Some("alpha")));
        let own = match own {
            "a greyscale sample" => vec!["grey"],
            "an R,G,B triple" => vec!["red", "green", "blue"],
            "a palette index; a PLTE chunk shall appear" => vec!["palette index"],
            _ => bail!("nobody knows what `{own}` is"),
        };
        // The palette has colors, too.
        let sum = match own[0] {
            "grey" => 0,
            "red" => truecolor,
            _ => palette + truecolor,
        };
        ensure!(
            sum + with.map_or(0, |_| alpha) == *number,
            "{name} has the color type {number}, which is no sum of what it uses"
        );
        samples.push((*name, own.into_iter().chain(with).collect::<Vec<_>>()));
    }
    // The list of §4.5 has them in another order of the types.
    let order = ["Truecolor with alpha", "Greyscale with alpha", "Truecolor", "Greyscale", "Indexed-color"];
    for (i, kind) in order.into_iter().enumerate() {
        let own = samples.iter().find(|(name, _)| *name == kind).with_context(|| format!("no {kind}"))?;
        png.says("§4.5", &format!("{}. {kind}: {}.", i + 1, own.1.join(", ")))?;
    }
    ensure!(order.len() == samples.len(), "§4.5 has other types");
    out.put(
        "/-- What a sample of a pixel is about (§4.5). -/\ninductive Sample where\n  | grey | red | green | blue | alpha | paletteIndex\n\
         deriving Repr, DecidableEq",
    );
    let terms: Vec<String> = samples
        .iter()
        .map(|(_, own)| {
            format!(
                "[{}]",
                own.iter().map(|name| format!(".{}", lean::camel(name))).collect::<Vec<_>>().join(", ")
            )
        })
        .collect();
    let about = "\"Within the pixel the samples appear in the following order, depending on the PNG image type\" (§4.5).";
    out.put(&names.function("samples", about, "List Sample", &terms));
    Ok(())
}

/// Which chunk says what the colors are, where several do (§4.3, table 1).
fn priority(png: &mut Reading, types: &[Chunk], out: &mut Module) -> Result<()> {
    let about = png.quote("§4.3", &["If a single image contains more than one of these chunk types"])?;
    let table = table(png, "§4.3", Some("Table 1 Color Chunk Priority"))?;
    let mut found = Vec::new();
    for (i, [chunks, number]) in
        cells::<2>(table.below(&["Chunk Type", "Priority"])?)?.into_iter().enumerate()
    {
        ensure!(number == (i + 1).to_string(), "the priorities are in another order");
        let chunks: Vec<&str> = chunks.split(" and ").collect();
        for chunk in &chunks {
            ensure!(types.iter().any(|own| own.name == *chunk), "there is no chunk {chunk}");
        }
        let chunks: Vec<String> = chunks.iter().map(|chunk| format!(".{chunk}")).collect();
        found.push(format!("[{}]", chunks.join(", ")));
    }
    out.define(
        "colorChunkPriority",
        &format!(
            "The chunks that say what the colors are, the first ones before the others (table 1). {about}"
        ),
        "List (List ChunkType)",
        &lean::list(&found),
    );
    Ok(())
}

/// The rendering intents (§11.3.2.5, table 16).
fn intents(png: &mut Reading, out: &mut Module) -> Result<()> {
    let table = table(png, "§11.3.2.5", Some("Table 16 Rendering intent values"))?;
    let rows = table.below(&["Value", "Name", "Description"])?;
    let rows = numbered(&rows)?;
    let values =
        rows.iter().map(|(_, cells)| (lean::camel(cells[0]), format!("{}: \"{}\"", cells[0], cells[1])));
    let names = Names {
        name: "RenderingIntent",
        about: "The rendering intents (§11.3.2.5).".to_string(),
        values: values.collect(),
    };
    out.put(&names.lean());
    let numbers: Vec<u64> = rows.iter().map(|(number, _)| *number).collect();
    out.put(&names.numbers("value", "Its value in the chunk `sRGB` (§11.3.2.5).", &numbers));
    Ok(())
}

/// The values of `gAMA` and `cHRM` that belong to sRGB (§11.3.2.5, table 17).
fn srgb(png: &mut Reading, fields: &Fields, out: &mut Module) -> Result<()> {
    let table = table(png, "§11.3.2.5", Some("Table 17 gAMA and cHRM values for sRGB"))?;
    // The rows below the name of each chunk.
    let mut parts: Vec<(String, Vec<(&str, u64)>)> = Vec::new();
    for row in &table.rows {
        match (row.texts()[..].to_vec().as_slice(), parts.last_mut()) {
            ([chunk], _) if row.is_title => parts.push(((*chunk).to_string(), Vec::new())),
            ([name, value], Some((_, own))) if !row.is_title => own.push((*name, value.parse()?)),
            _ => bail!("a row of table 17 is no value: {:?}", row.texts()),
        }
    }
    for (chunk, values) in &parts {
        let names = fields.get(chunk).with_context(|| format!("no fields of {chunk}"))?;
        // `gAMA` has one field, and the table calls it by a shorter name.
        let is_same = |(own, (name, _)): (&String, &(&str, u64))| {
            *own == lean::camel(name) || *own == lean::camel(&format!("Image {}", name.to_lowercase()))
        };
        ensure!(
            names.len() == values.len() && names.iter().zip(values).all(is_same),
            "{chunk} has other fields than table 17"
        );
        let terms: Vec<String> =
            names.iter().zip(values).map(|(name, (_, value))| format!("{name} := {value}")).collect();
        let about = format!(
            "The values of `{chunk}` that belong to the chunk `sRGB`: \"Only the following values shall be used\" (§11.3.2.5)."
        );
        out.define(&format!("sRGB.{chunk}"), &about, chunk, &format!("{{ {} }}", terms.join(", ")));
    }
    ensure!(parts.len() == 2, "table 17 has {} parts", parts.len());
    Ok(())
}

/// Primaries and a white point, as `cHRM` has them.
fn chromaticities(
    png: &mut Reading,
    name: &str,
    section: &str,
    title: &str,
    fields: &Fields,
    times: u64,
    out: &mut Module,
) -> Result<()> {
    let table = table(png, section, Some(title))?;
    let [x, y] = cells::<5>(table.below(&["", "R", "G", "B", "White"])?)?[..] else {
        bail!("{title} has other rows")
    };
    ensure!(x[0] == "x" && y[0] == "y", "{title} has other rows");
    let stored = |cell: &str| {
        let (numerator, denominator) = decimal(cell)?;
        ensure!((numerator * times).is_multiple_of(denominator), "`{cell}` has more digits than are stored");
        Ok(numerator * times / denominator)
    };
    let names = fields.get("cHRM").context("no fields of cHRM")?;
    let mut terms = Vec::new();
    for (i, color) in [(4, "White point"), (1, "Red"), (2, "Green"), (3, "Blue")] {
        for (axis, row) in [("x", x), ("y", y)] {
            let field = lean::camel(&format!("{color} {axis}"));
            ensure!(names.contains(&field), "cHRM has no {field}");
            terms.push(format!("{field} := {}", stored(row[i])?));
        }
    }
    ensure!(terms.len() == names.len(), "cHRM has other fields than {title}");
    let about = format!("{title}, as `cHRM` has them: times {times} ({section}).");
    out.define(name, &about, "cHRM", &format!("{{ {} }}", terms.join(", ")));
    Ok(())
}

/// What the values of `cHRM` and `gAMA` are times, by the sentences below their tables. Gives that of `cHRM`.
fn scales(png: &mut Reading, out: &mut Module) -> Result<u64> {
    let mut scale = |section: &str, chunk: &str, sentence: &str| -> Result<u64> {
        let [times] = png.numbers::<1>(section, sentence)?;
        let about = format!("\"{}\" ({section})", sentence.replacen("{n}", &times.to_string(), 1));
        out.define(&format!("{chunk}.scale"), &about, "Nat", &times.to_string());
        Ok(times)
    };
    scale(
        "§11.3.2.2",
        "gAMA",
        "The value is encoded as a PNG four-byte unsigned integer, representing the gamma value times {n}.",
    )?;
    scale(
        "§11.3.2.1",
        "cHRM",
        "Each value is encoded as a PNG four-byte unsigned integer, representing the x or y value times {n}.",
    )
}

/// The keywords of texts (§11.3.3.1, table 21).
fn keywords(png: &mut Reading, out: &mut Module) -> Result<()> {
    let table = table(png, "§11.3.3.1", Some("Table 21 Predefined keywords"))?;
    let rows = cells::<2>(table.below(&["Keyword value", "Description"])?)?;
    let names = Names {
        name: "Keyword",
        about: "The keywords that the text gives a meaning: \"The following keywords are predefined and should be used where appropriate\" \
                (§11.3.3.1)."
            .to_string(),
        values: rows.iter().map(|[name, says]| (lean::camel(name), format!("`{name}`: \"{says}\""))).collect(),
    };
    out.put(&names.lean());
    let texts: Vec<String> = rows.iter().map(|[name, _]| lean::string(name)).collect();
    out.put(&names.function("text", "The keyword itself (§11.3.3.1).", "String", &texts));
    Ok(())
}

/// The units of `pHYs` (§11.3.4.3, table 24).
fn units(png: &mut Reading, out: &mut Module) -> Result<()> {
    let table = table(png, "§11.3.4.3", Some("Table 24 Unit specifier values"))?;
    let rows = table.below(&["Value", "Description"])?;
    let rows = numbered(&rows)?;
    let mut values = Vec::new();
    for (_, cells) in &rows {
        let name =
            cells[0].strip_prefix("unit is ").with_context(|| format!("`{}` names no unit", cells[0]))?;
        values.push((lean::camel(name.trim_start_matches("the ")), format!("\"{}\"", cells[0])));
    }
    let names = Names {
        name: "UnitSpecifier",
        about: "What the pixels of `pHYs` are counted in (§11.3.4.3).".to_string(),
        values,
    };
    out.put(&names.lean());
    let numbers: Vec<u64> = rows.iter().map(|(number, _)| *number).collect();
    out.put(&names.numbers("value", "Its value in the chunk `pHYs` (§11.3.4.3).", &numbers));
    Ok(())
}

/// The values of `dispose_op` or `blend_op` (§11.3.6.2).
fn operations(
    png: &mut Reading,
    name: &'static str,
    prefix: &str,
    sentence: &str,
    out: &mut Module,
) -> Result<()> {
    png.says("§11.3.6.2", sentence)?;
    let table: Table = table(png, "§11.3.6.2", None)?;
    let rows = table.rows()?;
    let rows = numbered(&rows)?;
    let mut values = Vec::new();
    for (number, cells) in &rows {
        let [own] = cells[..] else { bail!("a row of {name} has {} cells", cells.len() + 1) };
        ensure!(own.starts_with(prefix), "`{own}` is no {name}");
        values.push((own.to_string(), format!("{number}.")));
    }
    let field = sentence.split(' ').nth(3).context("the sentence names no field")?;
    let names = Names { name, about: format!("The values of `{field}` (§11.3.6.2)."), values };
    out.put(&names.lean());
    let numbers: Vec<u64> = rows.iter().map(|(number, _)| *number).collect();
    out.put(&names.numbers("value", "Its value in the chunk `fcTL` (§11.3.6.2).", &numbers));
    Ok(())
}
