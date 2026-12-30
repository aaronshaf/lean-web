//! The examples that the text prints for its fields (PNG 3, §4.9.2, §11.3.2.6 to §11.3.2.8). `Images.Test.PngTables` runs them.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use super::chunks::{Chunk, hexadecimal};
use super::{decimal, table};
use crate::lean::{self, Module};
use crate::table::GOES_ON;

/// An example of values that are stored times something: its number and title, the field, and whether its values are pairs.
type Example = (usize, &'static str, &'static str, bool);

const MASTERING: [Example; 8] = [
    (
        5,
        "mDCV chunk mastering display color primaries for HDR [ITU-R-BT.2100]:",
        "masteringDisplayColorPrimaryChromaticities",
        true,
    ),
    (
        6,
        "mDCV chunk mastering display white point for HDR [ITU-R-BT.2100]:",
        "masteringDisplayWhitePointChromaticity",
        true,
    ),
    (
        7,
        "mDCV chunk mastering display maximum luminance for HDR [ITU-R-BT.2100]:",
        "masteringDisplayMaximumLuminance",
        false,
    ),
    (8, "mDCV chunk mastering display minimum luminance:", "masteringDisplayMinimumLuminance", false),
    (
        9,
        "mDCV chunk mastering display color primaries for [Display-P3]:",
        "masteringDisplayColorPrimaryChromaticities",
        true,
    ),
    (
        10,
        "mDCV chunk mastering display white point for [Display-P3]:",
        "masteringDisplayWhitePointChromaticity",
        true,
    ),
    (
        11,
        "mDCV chunk mastering display maximum luminance for [Display-P3]:",
        "masteringDisplayMaximumLuminance",
        false,
    ),
    (
        12,
        "mDCV chunk mastering display minimum luminance for [Display-P3]:",
        "masteringDisplayMinimumLuminance",
        false,
    ),
];

const LIGHT: [Example; 2] = [
    (13, "cLLI chunk Maximum Content Light Level:", "maximumContentLightLevel", false),
    (14, "cLLI chunk Maximum Frame-Average Light Level:", "maximumFrameAverageLightLevel", false),
];

/// The module with the examples.
pub fn module(png: &mut Reading, types: &[Chunk]) -> Result<Module> {
    let about = "The examples of the text for its fields (PNG 3 §4.9.2, §11.3.2.6 to §11.3.2.8).";
    let mut out = Module::new("Png.Examples", "PNG 3", about, &["Images.Gen.Png.ChunkData"]);
    out.part("Sequence numbers of an animation (§4.9.2)");
    sequence(
        png,
        types,
        "sequenceOfFirstFrame",
        "Table 3 If the static image is also the first frame",
        &mut out,
    )?;
    sequence(
        png,
        types,
        "sequenceBesides",
        "Table 4 If the static image is not part of the animation",
        &mut out,
    )?;
    out.part("Code points (§11.3.2.6)");
    code_points(png, &mut out)?;
    for (chunk, section, examples) in
        [("mDCV", "§11.3.2.7", &MASTERING[..]), ("cLLI", "§11.3.2.8", &LIGHT[..])]
    {
        out.part(&format!("Stored values of `{chunk}` ({section})"));
        for (number, title, field, is_pair) in examples {
            stored(png, chunk, section, *number, title, field, *is_pair, &mut out)
                .with_context(|| format!("example {number}"))?;
        }
    }
    Ok(out)
}

/// The chunks of an animation, each with the sequence number that it has.
fn sequence(png: &mut Reading, types: &[Chunk], name: &str, title: &str, out: &mut Module) -> Result<()> {
    let table = table(png, "§4.9.2", Some(title))?;
    let mut rows = Vec::new();
    for row in table.below(&["Sequence number", "Chunk"])? {
        let [number, chunk] = row[..] else { bail!("{row:?} is no chunk of an animation") };
        let number = match number {
            "(none)" => "none".to_string(),
            number => format!("some {}", number.parse::<u64>()?),
        };
        let mut named = types.iter().filter(|own| chunk.split(' ').any(|word| word == own.name));
        let kind = named.next().with_context(|| format!("`{chunk}` names no chunk"))?;
        ensure!(named.next().is_none(), "`{chunk}` names two chunks");
        rows.push(format!("  /- {chunk} -/\n  ({number}, .{})", kind.name));
    }
    let about = format!(
        "{title}: the chunks between `IHDR` and `IEND`, each with its sequence number, if it has one (§4.9.2)."
    );
    out.define(name, &about, "List (Option Nat × ChunkType)", &format!("[\n{}]", rows.join(",\n")));
    Ok(())
}

/// The four examples of `cICP`, each with four bytes.
fn code_points(png: &mut Reading, out: &mut Module) -> Result<()> {
    let says = [
        "a full-range image that uses the color primaries and the PQ transfer function specified at [ITU-R-BT.2100]:",
        "a full-range image that uses the color primaries and the HLG transfer function specified at [ITU-R-BT.2100]:",
        "a narrow-range image that uses the color primaries and the transfer function defined at [ITU-R-BT.709]:",
        "a full-range image that uses the color primaries and the transfer function defined by [Display-P3]:",
    ];
    // How a transfer function goes on below zero, which waits for the functions themselves.
    png.later("§11.3.2.6", "out = sign(in)")?;
    let mut rows = Vec::new();
    for says in says {
        png.says("§11.3.2.6", &format!("cICP chunk field values for {says}"))?;
        let bytes = hexadecimal(&png.next("§11.3.2.6", Form::Code)?.text())?;
        rows.push(format!("  /- {} -/\n  {}", says.trim_end_matches(':'), lean::bytes(&bytes)));
    }
    let about = "Examples 1 to 4: \"cICP chunk field values\" (§11.3.2.6).";
    out.define("cICP.examples", about, "List ByteArray", &format!("[\n{}]", rows.join(",\n")));
    Ok(())
}

/// Values as they are, as they are stored, and the bytes of these.
#[allow(clippy::too_many_arguments)]
fn stored(
    png: &mut Reading,
    chunk: &str,
    section: &str,
    number: usize,
    title: &str,
    field: &str,
    is_pair: bool,
    out: &mut Module,
) -> Result<()> {
    png.says(section, &format!("Example {title}"))?;
    let table = table(png, section, None)?;
    let (titles, rest) = table.rows.split_first().context("a table without rows")?;
    // The titles have `value` or `values`, and pairs have a name before them.
    let titles: Vec<&str> = titles.texts().iter().map(|title| title.trim_end_matches('s')).collect();
    let expected = ["Name", "Actual value", "Stored Decimal value", "Stored Hexadecimal value"];
    ensure!(titles == expected[usize::from(!is_pair)..], "the titles are {titles:?}");
    let mut rows = Vec::new();
    let mut about = String::new();
    for (i, row) in rest.iter().enumerate() {
        let mut cells = row.texts();
        if is_pair {
            let name = cells.remove(0);
            ensure!((i == 0) == (name != GOES_ON), "row {} has the name `{name}`", i + 1);
            about += &if i == 0 { format!(", \"{name}\"") } else { String::new() };
        }
        let [actual, decimals, bytes] = cells[..] else { bail!("{cells:?} is no example") };
        let pair = |text: &str, open: &str, close: &str| -> Result<Vec<String>> {
            if !is_pair {
                return Ok(vec![text.to_string()]);
            }
            let inside = text.strip_prefix(open).and_then(|text| text.strip_suffix(close));
            let own: Vec<String> = inside
                .with_context(|| format!("`{text}` is no pair"))?
                .split(", ")
                .map(str::to_string)
                .collect();
            ensure!(own.len() == 2, "`{text}` is no pair");
            Ok(own)
        };
        let actual =
            if is_pair { actual } else { actual.strip_suffix(" cd/m^{2}").context("no luminance")? };
        let fraction = |text: &String| {
            decimal(text).map(|(a, b)| if b == 1 { a.to_string() } else { format!("{a} / {b}") })
        };
        let actual: Vec<String> = pair(actual, "(", ")")?.iter().map(fraction).collect::<Result<_>>()?;
        let decimals: Vec<u64> =
            pair(decimals, "{ ", " }")?.iter().map(|own| own.parse()).collect::<Result<_, _>>()?;
        let bytes: Vec<Vec<u8>> =
            pair(bytes, "{ ", " }")?.iter().map(|own| hexadecimal(own)).collect::<Result<_>>()?;
        let decimals: Vec<String> = decimals.iter().map(u64::to_string).collect();
        rows.push(format!(
            "([{}], [{}], {})",
            actual.join(", "),
            decimals.join(", "),
            lean::bytes(&bytes.concat())
        ));
    }
    let about = format!(
        "Example {number}, \"Example {}\"{about}: the actual values, the stored ones, and their bytes ({section}).",
        title.trim_end_matches(':')
    );
    out.define(
        &format!("{chunk}.{field}Example{number}"),
        &about,
        "List (List Rat × List Nat × ByteArray)",
        &lean::list(&rows),
    );
    Ok(())
}
