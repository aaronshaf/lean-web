//! The layouts and weights of PVRTC1, §24.2 and §24.3.

use anyhow::{Result, bail, ensure};

use crate::etc::fields;
use crate::lean::{Module, Text, number, plain, shown};
use crate::table::{Cell, Table};

pub fn write(text: &Text, out: &mut Module) -> Result<()> {
    colors(text, out)?;
    modulation(text, out)?;
    weights(text, out)
}

/// The two colors of a word, each with two layouts: a title, the numbers of the bits, and what they are.
fn colors(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.captioned("Data layout of color segments in a PVRTC1 word")?;
    let mut rows = Vec::new();
    for own in table.rows.chunks(3) {
        let [title, numbers, names] = own else { bail!("a layout of a color has three rows") };
        let title = plain(&title[0]);
        let color = title.strip_prefix("Color ").and_then(|own| own.chars().next());
        let is_opaque = title.contains(" opaque ");
        ensure!(title.ends_with(if is_opaque { "= 1)" } else { "= 0)" }), "the flag of `{title}`");
        let Some(color @ ('A' | 'B')) = color else { bail!("`{title}` is no color") };
        rows.push(format!(
            "(({:?}, {is_opaque}), {})",
            color.to_string(),
            shown(&fields(&[numbers], &[names])?)
        ));
    }
    ensure!(rows.len() == 4, "{} layouts of colors", rows.len());
    let about = format!(
        "§{section}, by the color and whether its highest bit is set: “opaque color mode” with it, “translucent color mode” without it."
    );
    out.list(&about, "pvrtcColors", "(String × Bool) × Fields", &rows);
    Ok(())
}

/// The flags of a layout, each with its bit.
type Flags = Vec<(String, i64)>;

/// Which bits the modulation of each texel is, `3,3` for x and y. What has another name is a flag.
fn texels(numbers: &[Cell], names: &[Cell]) -> Result<(Vec<String>, Flags)> {
    let (mut all, mut flags) = (Vec::new(), Vec::new());
    let mut at = 0;
    for (count, cell) in Table::once(names) {
        let (high, low) = (number(&numbers[at])?, number(&numbers[at + count - 1])?);
        at += count;
        let name = plain(cell);
        match name.split_once(',') {
            Some((x, y)) => {
                let (x, y): (u8, u8) = (x.trim().parse()?, y.trim().parse()?);
                all.push((y, x, format!("(({x}, {y}), ({high}, {low}))")));
            }
            None => flags.push((name, low)),
        }
    }
    all.sort();
    Ok((all.into_iter().map(|(_, _, own)| own).collect(), flags))
}

fn modulation(text: &Text, out: &mut Module) -> Result<()> {
    let flag = |name: &str, bit: i64| (name.to_string(), bit);
    let (section, table) = text.captioned("Texel Data format for PVRTC1 4bpp compressed texture formats")?;
    let of_word = fields(&[&table.rows[1]], &[&table.rows[2]])?;
    ensure!(
        of_word == ["(\"ColorB\", [(63, 48)])", "(\"ColorA\", [(47, 33)])", "(\"M\", [(32, 32)])"],
        "a word is {of_word:?}"
    );
    let (all, flags) = texels(&table.rows[4], &table.rows[5])?;
    ensure!(all.len() == 16 && flags.is_empty(), "{} texels and the flags {flags:?}", all.len());
    let about = |section: &str, what: &str| {
        format!("§{section}: the bits with the modulation of each texel, {what}.")
    };
    const OF: &str = "(Nat × Nat) × (Nat × Nat)";
    out.list(&about(section, "with 4 bits for a texel"), "pvrtcFour", OF, &all);
    let (section, table) = text.captioned("Texel Data format for PVRTC1 2bpp compressed texture formats")?;
    let parts = [
        ("pvrtcDirect", "where the flag M is 0", 32, vec![]),
        ("pvrtcCheckerboard", "where M is 1 and bit 0 is 0", 16, vec![flag("0", 0)]),
        ("pvrtcLines", "where both are 1", 16, vec![flag("F", 20), flag("1", 0)]),
    ];
    for (own, (name, what, count, its_flags)) in table.rows[2..].chunks(3).zip(parts) {
        let [_, numbers, names] = own else { bail!("a layout of the modulation has three rows") };
        let (all, flags) = texels(numbers, names)?;
        ensure!(
            all.len() == count && flags == its_flags,
            "{name} has {} texels and the flags {flags:?}",
            all.len()
        );
        out.list(&about(section, what), name, OF, &all);
    }
    Ok(())
}

/// The weights of the second color in eighths, for the two bits of a texel.
fn weights(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("PVRTC1ModulationWeights")?;
    let (mut own, mut punched) = (Vec::new(), Vec::new());
    for (i, row) in table.rows[2..].iter().enumerate() {
        ensure!(
            [0, 3].iter().all(|&at| plain(&row[at]) == format!("{i:02b}")),
            "the rows of the weights have another order"
        );
        own.push(number(&row[1])?);
        let is_punched = match plain(&row[5]).trim_matches(['"', '“', '”', ' ']) {
            "Normal" => false,
            "Punch-through" => true,
            other => bail!("the alpha `{other}`"),
        };
        punched.push(format!("({}, {is_punched})", number(&row[4])?));
    }
    ensure!(own.len() == 4, "{} weights", own.len());
    let about = format!("§{section}, PVRTC1ModulationWeights, “Standard bilinear”.");
    out.define(&about, &format!("def pvrtcWeights : List Nat := {}", shown(&own)));
    let about = format!("§{section}, PVRTC1ModulationWeights, “Punch-through”, with whether the alpha is 0.");
    out.define(&about, &format!("def pvrtcPunchThrough : List (Nat × Bool) := {}", shown(&punched)));
    Ok(())
}
