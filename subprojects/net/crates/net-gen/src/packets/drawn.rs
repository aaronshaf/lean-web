//! What RFCs draw below a ruler of bits, as the structures that QUIC's notation has. The drawings have no names, so `drawings.txt` gives each one.
//! What a drawing can't show, sentences say, as for the other notation.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::drawings::{self, Drawing, Part};
use rfc_text::layouts::{Extent, Field, Structure, Value};

const NAMES: &str = include_str!("drawings.txt");

/// Names that a field has in the structures of one kind, by the last word of theirs, and what the sentences call it there.
const RENAMED: [(&str, &str, &str); 18] = [
    ("Chunk", "Type", "Chunk Type"),
    ("Chunk", "Flags", "Chunk Flags"),
    ("Chunk", "Length", "Chunk Length"),
    ("Chunk", "I", "I bit"),
    ("Chunk", "U", "U bit"),
    ("Chunk", "B", "B bit"),
    ("Chunk", "E", "E bit"),
    ("Chunk", "T", "T bit"),
    ("Message", "U", "U bit"),
    ("Chunk", "Stream Identifier S", "Stream Identifier"),
    ("Chunk", "Stream Sequence Number n", "Stream Sequence Number"),
    ("Chunk", "zero or more Error Causes", "Error Causes"),
    ("Chunk", "one or more Error Causes", "Error Causes"),
    // Success has a parameter of its own (RFC 5061, 4.2.5).
    ("Parameter", "Error Cause(s) or Success Indication", "Error Causes"),
    ("Parameter", "Type", "Parameter Type"),
    ("Parameter", "Heartbeat Info Type", "Parameter Type"),
    ("Parameter", "Length", "Parameter Length"),
    ("Parameter", "HB Info Length", "Parameter Length"),
];

/// What a drawing is called, with the names of the group of fields that it has several times, and of those that are there or not together, and the
/// field that is not counted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Named {
    name: String,
    each: Option<String>,
    optional: Option<String>,
    without: Option<String>,
}

/// The names of a text, by its sections.
fn names(file: &str, text: &str) -> Result<BTreeMap<String, Vec<Named>>> {
    let mut found: BTreeMap<String, Vec<Named>> = BTreeMap::new();
    let mut is_it = false;
    for line in file.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let Some(line) = line.strip_prefix("  ") else {
            is_it = line == text;
            continue;
        };
        if !is_it {
            continue;
        }
        let (section, own) = line.split_once(' ').with_context(|| format!("`{line}` names nothing"))?;
        let mut parts = own.split(", ");
        let mut named = Named { name: parts.next().unwrap_or_default().into(), ..Named::default() };
        for part in parts {
            let (word, name) = part.split_once(' ').with_context(|| format!("`{part}` says nothing"))?;
            let place = match word {
                "each" => &mut named.each,
                "optional" => &mut named.optional,
                "without" => &mut named.without,
                _ => bail!("nobody knows what `{part}` is"),
            };
            *place = Some(name.to_string());
        }
        found.entry(section.into()).or_default().push(named);
    }
    Ok(found)
}

/// The drawings of a text as structures, by the names of the sections.
pub fn structures(text: &str, drawings: &[(String, Vec<Drawing>)]) -> Result<Vec<(String, Vec<Structure>)>> {
    let mut names = names(NAMES, text)?;
    let mut found = Vec::new();
    for (section, all) in drawings {
        let named =
            names.remove(section).with_context(|| format!("§{section} has a drawing without a name"))?;
        ensure!(named.len() == all.len(), "§{section} has {} drawings, and {} names", all.len(), named.len());
        let mut structures = Vec::new();
        for (named, drawing) in named.iter().zip(all) {
            structures
                .extend(structure(named, drawing).with_context(|| format!("§{section}, {}", named.name))?);
        }
        found.push((section.clone(), structures));
    }
    ensure!(names.is_empty(), "nothing is drawn in {:?}", names.keys());
    Ok(found)
}

/// A drawing, behind the structures that are only in it.
fn structure(named: &Named, drawing: &Drawing) -> Result<Vec<Structure>> {
    let (mut found, mut fields, mut optional) = (Vec::new(), Vec::new(), Vec::new());
    let mut each = named.each.clone();
    let mut parts = drawing.parts()?;
    if let Some(without) = &named.without {
        let is_it = |part: &Part| matches!(part, Part::One(own) if own.name == *without);
        let count = parts.iter().rev().take_while(|part| is_it(part)).count();
        parts.truncate(parts.len() - count);
        ensure!(count > 0 && !parts.iter().any(is_it), "it does not end with {without}");
    }
    for part in &parts {
        ensure!(
            optional.is_empty() || matches!(part, Part::One(own) if is_optional(own)),
            "something is behind what is optional"
        );
        match part {
            Part::One(own) if is_optional(own) => optional.push(field(&named.name, own, None)?),
            Part::One(own) => fields.push(field(&named.name, own, None)?),
            Part::Many { fields: all, last, .. } if all.len() == 1 => {
                let last = last.as_ref().map(|last| format!("1 to {last}"));
                let mut own = field(&named.name, &all[0], last)?;
                own.is_repeated = true;
                fields.push(own);
            }
            Part::Many { name, fields: all, last } => {
                let name = name
                    .clone()
                    .or_else(|| each.take())
                    .context("nobody says what is there several times")?;
                let own: Vec<Field> = all.iter().map(|own| field(&name, own, None)).collect::<Result<_>>()?;
                let extent = Extent::Bits(own.iter().filter_map(bits).sum());
                ensure!(own.iter().all(|own| bits(own).is_some()), "a group of fields has no length");
                let mut field = Field::new(name.clone(), extent, None, true);
                field.comment = last.as_ref().map(|last| (1, format!("1 to {last}")));
                fields.push(field);
                found.push(Structure { name, fields: own, picture: Some(Vec::new()) });
            }
        }
    }
    ensure!(each.is_none(), "nothing is there several times that needs the name {each:?}");
    ensure!(
        named.optional.is_some() != optional.is_empty(),
        "something is optional without a name, or the other way round"
    );
    if let Some(name) = &named.optional {
        let extent = Extent::Bits(optional.iter().filter_map(bits).sum());
        let mut field = Field::new(name.clone(), extent, None, false);
        field.is_optional = true;
        fields.push(field);
        found.push(Structure { name: name.clone(), fields: optional, picture: Some(Vec::new()) });
    }
    found.push(Structure { name: named.name.clone(), fields, picture: Some(drawing.picture()) });
    Ok(found)
}

fn bits(own: &Field) -> Option<u64> {
    if let Extent::Bits(bits) = own.extent { Some(bits) } else { None }
}

fn is_optional(own: &drawings::Field) -> bool {
    own.note.as_deref() == Some("optional")
}

/// A field of a structure with this name.
fn field(of: &str, own: &drawings::Field, note: Option<String>) -> Result<Field> {
    let kind = of.rsplit(' ').next().unwrap_or(of);
    let renamed = RENAMED.iter().find(|(of, name, _)| *of == kind && *name == own.name);
    let name = renamed.map_or(own.name.as_str(), |(.., name)| name);
    let extent = own.bits.map_or(Extent::Between(None, None), |bits| Extent::Bits(bits as u64));
    let value = match &own.value {
        Some(drawings::Value::Is(value, written)) => Some(Value::is(*value, written.clone())),
        // The drawing holds these to its groups itself (`Drawing::parts`).
        _ => None,
    };
    let mut field = Field::new(name.into(), extent, value, false);
    field.comment = own.note.clone().filter(|_| !is_optional(own)).or(note).map(|note| (1, note));
    Ok(field)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rfc_text::reading::Reading;

    fn of(named: &str, drawn: &str) -> Result<Vec<Structure>> {
        let indented: String = drawn.lines().map(|line| format!("   {line}\n")).collect();
        let mut reading = Reading::new(&format!("\n1.  A\n\n{indented}"));
        let drawings = reading.drawings()?;
        let named = names(&format!("rfc1\n  1 {named}\n"), "rfc1")?;
        structure(&named["1"][0], &drawings[0].1[0])
    }

    /// spec 069 FR1: a drawing is a structure as the other notation has them. A group of fields that is there several times is one of its own, and so
    /// are fields that are only there together.
    #[test]
    fn drawings_are_structures() {
        let edge = "+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+";
        let drawn = format!(
            "{edge}\n|   Type = 1    | Blocks = N    |\n{edge}\n| Block #1 A    |  Block #1 B   |\n{edge}\n/              ...              /\n{edge}\n\
             | Block #N A    |  Block #N B   |\n{edge}\n|        More (optional)        |\n{edge}\n|      PAD      |      PAD      |\n{edge}"
        );
        let shown = |all: Vec<Structure>| -> Vec<String> {
            let fields = |own: &Structure| own.fields.iter().map(Field::said).collect::<Vec<_>>().join(", ");
            all.iter().map(|own| format!("{}: {}", own.name, fields(own))).collect()
        };
        assert_eq!(
            shown(of("ONE Chunk, optional Rest, without PAD", &drawn).unwrap()),
            [
                "Block: A (8), B (8)",
                "Rest: More (16)",
                "ONE Chunk: Chunk Type (8) = 1, Blocks (8), Block (16) ..., [Rest (16)]",
            ]
        );
        for (named, why) in [
            ("ONE Chunk, without PAD", "something is optional without a name"),
            ("ONE Chunk, optional Rest", "something is behind what is optional"),
            ("ONE Chunk, optional Rest, without PAD, each Other", "nothing is there several times"),
            ("ONE Chunk, whole Rest", "nobody knows what `whole Rest` is"),
        ] {
            let found = format!("{:#}", of(named, &drawn).unwrap_err());
            assert!(found.contains(why), "{named}: {found}");
        }
    }
}
