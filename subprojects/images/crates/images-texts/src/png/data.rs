//! The data of each type of chunk (PNG 3, §11.2 and §11.3), from the tables of their fields.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use super::chunks::Chunk;
use super::{decimal, table, word};
use crate::fields::{Field, Fields, Group, Note, Size};
use crate::lean::{self, Case, Member, Module, Part};

/// The fields that a table names, by the chunk that has them. The module of the values that the text gives for some of them needs their names.
pub type Names = BTreeMap<String, Vec<String>>;

/// What the text has of the data of a chunk: the table with this title, or for a chunk whose data have no fields the words that say so.
enum Data {
    /// `Table 13 cHRM chunk components`; none for a table without a title.
    Table(Option<&'static str>),
    /// Entries of a palette, each with the fields of the table: the sentence that says how many there are, and of how many bytes.
    Entries(&'static str),
    /// All bytes of the chunk are one thing, which has this name.
    Bytes(&'static str, &'static [&'static str]),
    Nothing(&'static [&'static str]),
}

/// The chunks, by the order of their sections.
const DATA: [(&str, Data); 25] = [
    ("IHDR", Data::Table(None)),
    (
        "PLTE",
        Data::Entries(
            "The PLTE chunk contains from {n} to {n} palette entries, each a {w}-byte series of the form:",
        ),
    ),
    ("IDAT", Data::Bytes("Image data", &["The IDAT chunk contains the actual image data"])),
    ("IEND", Data::Nothing(&["The chunk's data field is empty."])),
    ("tRNS", Data::Table(None)),
    ("cHRM", Data::Table(Some("Table 13 cHRM chunk components"))),
    ("gAMA", Data::Table(None)),
    ("iCCP", Data::Table(None)),
    ("sBIT", Data::Table(Some("Table 14 sBIT chunk contents"))),
    ("sRGB", Data::Table(Some("Table 15 sRGB chunk contents"))),
    ("cICP", Data::Table(Some("Table 18 cICP chunk components"))),
    ("mDCV", Data::Table(Some("Table 19 mDCV chunk components"))),
    ("cLLI", Data::Table(Some("Table 20 cLLI chunk components"))),
    ("tEXt", Data::Table(None)),
    ("zTXt", Data::Table(None)),
    ("iTXt", Data::Table(None)),
    ("bKGD", Data::Table(Some("Table 22 bKGD chunk contents"))),
    ("hIST", Data::Table(None)),
    ("pHYs", Data::Table(Some("Table 23 pHYs chunk contents"))),
    ("sPLT", Data::Table(Some("Table 25 sPLT chunk contents"))),
    ("eXIf", Data::Bytes("Exif profile", &["The data segment of the eXIf chunk contains an Exif profile"])),
    ("tIME", Data::Table(Some("Table 26 tIME chunk contents"))),
    ("acTL", Data::Table(None)),
    ("fcTL", Data::Table(Some("Table 27 fcTL chunk contents"))),
    ("fdAT", Data::Table(Some("Table 28 fdAT chunk contents"))),
];

/// The module with a type for the data of each chunk, and the names of their fields.
pub fn module(png: &mut Reading, types: &[Chunk]) -> Result<(Module, Names)> {
    let about = "What the data of each type of chunk are, by the tables of their fields (PNG 3 §11.2 and §11.3). A layout says which values \
                 some bytes are; what the text asks of the values besides is no part of it.";
    let mut out = Module::new("Png.ChunkData", "PNG 3", about, &["Images.Gen.Png.Chunk", "Raster.Layout"]);
    ensure!(
        types.iter().map(|chunk| chunk.name.as_str()).eq(DATA.iter().map(|(name, _)| *name)),
        "the text has other chunks than are read here"
    );
    let mut names = Names::new();
    // Which chunks have other data for each color type.
    let mut by_color = Vec::new();
    for (chunk, (_, data)) in types.iter().zip(&DATA) {
        out.part(&format!("{}: {} ({})", chunk.name, chunk.title, chunk.section));
        match data {
            Data::Bytes(name, says) => {
                let member = Member {
                    name: lean::camel(name),
                    about: png.quote(&chunk.section, says)?,
                    part: Part::to_end("ByteArray", ".rest"),
                    depends: None,
                };
                out.put(&lean::structure(&chunk.name, &about_of(chunk), &[member], ""));
            }
            Data::Nothing(says) => {
                let about = format!("{} {}", about_of(chunk), png.quote(&chunk.section, says)?);
                out.put(&lean::structure(&chunk.name, &about, &[], ""));
            }
            Data::Entries(sentence) => {
                let says = png.says(&chunk.section, sentence)?;
                let fields =
                    Fields::read(&table(png, &chunk.section, None)?).with_context(|| chunk.name.clone())?;
                let group = fields.only()?;
                ensure!(
                    group.goes_on.is_none() && word(&says[2])? == size(&group.fields)?,
                    "an entry has {} bytes",
                    says[2]
                );
                let about = format!("An entry of a palette ({}).", chunk.section);
                out.put(&lean::structure("PLTE.Entry", &about, &members(&group.fields)?, ""));
                let entries = Member {
                    name: "entries".to_string(),
                    about: format!(
                        "\"from {} to {} palette entries\" ({}).",
                        says[0], says[1], chunk.section
                    ),
                    part: Part::new("PLTE.Entry", "PLTE.Entry.layout").many(),
                    depends: None,
                };
                out.put(&lean::structure("PLTE", &about_of(chunk), &[entries], ""));
            }
            Data::Table(title) => {
                let fields =
                    Fields::read(&table(png, &chunk.section, *title)?).with_context(|| chunk.name.clone())?;
                let own = fields
                    .groups
                    .iter()
                    .flat_map(|group| &group.fields)
                    .map(|field| lean::camel(&field.name));
                names.insert(chunk.name.clone(), own.collect());
                if fields.groups.iter().any(|group| group.title.is_some()) {
                    by_color.push(chunk.name.as_str());
                    out.put(&by_color_type(chunk, &fields)?);
                } else {
                    put(png, chunk, fields.only()?, &mut out).with_context(|| chunk.name.clone())?;
                }
            }
        }
    }
    all(types, &by_color, &mut out);
    Ok((out, names))
}

fn about_of(chunk: &Chunk) -> String {
    format!("The data of the chunk `{}`: {} ({}).", chunk.name, chunk.title, chunk.section)
}

/// What the table says of a field.
fn about(field: &Field) -> String {
    let divisor =
        field.divisor.as_ref().map(|divisor| format!(", with the divisor {divisor}")).unwrap_or_default();
    format!("{}: {}{divisor}.", field.name, field.says())
}

/// The members of some fields. A text has the zero byte behind it with it, and what is left goes to the end.
fn members(fields: &[Field]) -> Result<Vec<Member>> {
    let mut found = Vec::new();
    let mut fields = fields.iter().peekable();
    while let Some(field) = fields.next() {
        let is_separator = |field: &Field| field.size == Size::Exactly(1) && field.notes == [Note::Null];
        let separator = fields.next_if(|next| is_separator(next));
        ensure!(!is_separator(field), "a separator behind a separator");
        let is_text = field.notes == [Note::Text];
        let part = match (field.size, separator) {
            (Size::Between(least, most), Some(_)) if is_text => {
                Part::new("ByteArray", &format!(".text {least} (some {most})"))
            }
            (Size::AtLeast(least), Some(_)) => Part::new("ByteArray", &format!(".text {least} none")),
            (Size::Exactly(count), None) if !is_text => Part::new("Nat", &format!(".number {count}")),
            (Size::AtLeast(0) | Size::Some, None) if fields.peek().is_none() => {
                Part::to_end("ByteArray", ".rest")
            }
            _ => bail!("nobody knows what `{}` with {} is", field.name, field.says()),
        };
        let behind =
            separator.map(|separator| format!(" Behind it, {}", about(separator))).unwrap_or_default();
        found.push(Member {
            name: lean::camel(&field.name),
            about: about(field) + &behind,
            part,
            depends: None,
        });
    }
    Ok(found)
}

/// The type of the data of a chunk whose fields are the same for every image.
fn put(png: &mut Reading, chunk: &Chunk, group: &Group, out: &mut Module) -> Result<()> {
    match chunk.name.as_str() {
        "hIST" => {
            let [field] = &group.fields[..] else { bail!("{} fields", group.fields.len()) };
            ensure!(
                group.goes_on == Some(None) && field.notes == [Note::Unsigned],
                "the frequencies do not go on"
            );
            let mut member = members(&group.fields)?.remove(0);
            member.part = member.part.many();
            out.put(&lean::structure("hIST", &about_of(chunk), &[member], ""));
        }
        "sPLT" => suggested_palette(png, chunk, group, out)?,
        "mDCV" => mastering_display(png, chunk, group, out)?,
        name => {
            ensure!(group.goes_on.is_none(), "the fields of {name} go on");
            out.put(&lean::structure(name, &about_of(chunk), &members(&group.fields)?, ""));
        }
    }
    ranges(chunk, &group.fields, out)?;
    divisors(chunk, &group.fields, out)
}

/// How many bytes fields have together.
fn size(fields: &[Field]) -> Result<usize> {
    let own = |field: &Field| match field.size {
        Size::Exactly(count) => Ok(count),
        _ => bail!("nobody knows how many bytes `{}` has", field.name),
    };
    fields.iter().map(own).sum()
}

/// A palette whose entries have one or two bytes for each sample, by the depth that stands before them.
fn suggested_palette(png: &mut Reading, chunk: &Chunk, group: &Group, out: &mut Module) -> Result<()> {
    ensure!(group.goes_on == Some(None), "the entries do not go on");
    let at = group.fields.iter().position(|field| matches!(field.size, Size::Either(..)));
    let (head, entry) = group.fields.split_at(at.context("no field has one size or another")?);
    let sentence = "Each palette entry is {w} bytes or {w} bytes containing {w} unsigned integers ({w} {w} {w} {w} and {w}).";
    let says = png.says(&chunk.section, sentence)?;
    let counts: Vec<usize> = says[..3].iter().map(|own| word(own)).collect::<Result<_>>()?;
    let sizes = |is_large: bool| {
        let own = |field: &Field| match field.size {
            Size::Either(one, other) => {
                Ok(Field { size: Size::Exactly(if is_large { other } else { one }), ..field.clone() })
            }
            Size::Exactly(_) => Ok(field.clone()),
            _ => bail!("`{}` has another size", field.name),
        };
        entry.iter().map(own).collect::<Result<Vec<_>>>()
    };
    let (small, large) = (sizes(false)?, sizes(true)?);
    ensure!(
        [size(&small)?, size(&large)?, entry.len()] == counts[..],
        "an entry has other fields than the text says"
    );
    // The table says which order the fields have, and this sentence names them in another one: docs/spec-issues/png-suggested-palette-order.md.
    const PRINTED_OTHERWISE: [&str; 5] = ["red", "blue", "green", "alpha", "frequency"];
    ensure!(
        says[3..].iter().map(|own| own.trim_end_matches(',')).eq(PRINTED_OTHERWISE),
        "the sentence below the table names the fields of an entry otherwise than it did"
    );
    let mut names: Vec<String> = entry.iter().map(|field| field.name.to_lowercase()).collect();
    let mut printed = PRINTED_OTHERWISE.map(str::to_string);
    names.sort();
    printed.sort();
    ensure!(names == printed, "the sentence below the table names other fields than the table");
    let depths = "This shall be divisible by {n} if the sPLT sample depth is {n}, or by {n} if the sPLT sample depth is {n}.";
    let [one, depth, two, larger] = png.numbers::<4>(&chunk.section, depths)?;
    ensure!([one as usize, two as usize] == counts[..2], "an entry has other sizes than the text says");
    let mut own = members(&small)?;
    for (member, field) in own.iter_mut().zip(entry) {
        member.about = about(field);
        if let Size::Either(..) = field.size {
            member.part.layout = ".number bytes".to_string();
        }
    }
    let about =
        format!("An entry of a suggested palette, with so many bytes for each sample ({}).", chunk.section);
    out.put(&lean::structure("sPLT.Entry", &about, &own, "(bytes : Nat) "));
    let [small, large] = [&small[0], &large[0]].map(|field| size(std::slice::from_ref(field)));
    let mut members = members(head)?;
    let sample_depth = members.last().context("nothing before the entries")?.name.clone();
    members.push(Member {
        name: "entries".to_string(),
        about: format!("The entries: for a depth of {depth} each sample has one byte, and for {larger} two."),
        part: Part::to_end(
            "Array sPLT.Entry",
            &format!(
                "match {sample_depth} with\n| {depth} => .many (Entry.layout {})\n| {larger} => .many (Entry.layout {})\n| _ => .never",
                small?, large?
            ),
        ),
        depends: Some(sample_depth),
    });
    out.put(&lean::structure("sPLT", &about_of(chunk), &members, ""));
    Ok(())
}

/// Chromaticities, which are pairs of numbers, and luminances.
fn mastering_display(png: &mut Reading, chunk: &Chunk, group: &Group, out: &mut Module) -> Result<()> {
    let [primaries, white, most, least] = &group.fields[..] else { bail!("{} fields", group.fields.len()) };
    let section = chunk.section.as_str();
    let says = png.says(
        section,
        "The color primaries are encoded as {w} pairs of PNG {w}-byte unsigned integers, in the order x and then y, each representing the \
         x or y primary chromaticity value divided by the divisor value.",
    )?;
    let (pairs, bytes) = (word(&says[0])?, word(&says[1])?);
    let order = png.quote(
        section,
        &["They are ordered starting with the primary", "For RGB color spaces, this corresponds"],
    )?;
    let says = png.says(
        section,
        "The white point is encoded as a pair of PNG {w}-byte unsigned integers, in the order x and then y,",
    )?;
    ensure!(word(&says[0])? == bytes, "the white point has other numbers than the primaries");
    let says = png.says(
        section,
        "The maximum and minimum luminance values are encoded as PNG {w}-byte unsigned integers,",
    )?;
    let luminance = Size::Exactly(word(&says[0])?);
    ensure!(
        primaries.size == Size::Exactly(2 * bytes * pairs) && white.size == Size::Exactly(2 * bytes),
        "the chromaticities have other sizes than the text says"
    );
    ensure!(
        most.size == luminance && least.size == luminance,
        "the luminances have other sizes than the text says"
    );
    let coordinate = |name: &str| Member {
        name: name.to_string(),
        about: format!("{name}, divided by the divisor."),
        part: Part::new("Nat", &format!(".number {bytes}")),
        depends: None,
    };
    let about = format!("A chromaticity: \"in the order x and then y\" ({section}).");
    out.put(&lean::structure("mDCV.Chromaticity", &about, &[coordinate("x"), coordinate("y")], ""));
    let mut own = members(&group.fields)?;
    own[0].part = Part::new("Array mDCV.Chromaticity", &format!(".array {pairs} mDCV.Chromaticity.layout"));
    own[0].about = format!("{} {order}", own[0].about);
    own[1].part = Part::new("mDCV.Chromaticity", "mDCV.Chromaticity.layout");
    out.put(&lean::structure("mDCV", &about_of(chunk), &own, ""));
    Ok(())
}

/// The numbers that the table itself allows for its fields.
fn ranges(chunk: &Chunk, fields: &[Field], out: &mut Module) -> Result<()> {
    let mut found = Vec::new();
    let mut said = Vec::new();
    for field in fields {
        let name = lean::camel(&field.name);
        for note in &field.notes {
            match note {
                Note::Range(0, most) => found.push(format!("x.{name} ≤ {most}")),
                Note::Range(least, most) => found.push(format!("{least} ≤ x.{name} && x.{name} ≤ {most}")),
                Note::Png(count) if word(count)? == 4 && field.size == Size::Exactly(4) => {
                    found.push(format!("x.{name} ≤ mostInteger"));
                }
                Note::Png(count) => bail!("`{}` has {}, and {count} by its note", field.name, field.says()),
                _ => continue,
            }
            said.push(format!("{} ({})", field.name, note.print()));
        }
    }
    if !found.is_empty() {
        let about = format!(
            "Whether the numbers are among those that the table names ({}): {}.",
            chunk.section,
            said.join(", ")
        );
        out.define(&format!("{0}.isInRange (x : {0})", chunk.name), &about, "Bool", &found.join(" && "));
    }
    Ok(())
}

/// By what the values of the fields are divided to be stored.
fn divisors(chunk: &Chunk, fields: &[Field], out: &mut Module) -> Result<()> {
    for field in fields {
        let Some(divisor) = &field.divisor else { continue };
        let number = divisor.strip_suffix(" cd/m^{2}").unwrap_or(divisor);
        let (numerator, denominator) = decimal(number)?;
        let about =
            format!("{}: the actual value divided by {divisor} is stored ({}).", field.name, chunk.section);
        let name = format!("{}.{}Divisor", chunk.name, lean::camel(&field.name));
        out.define(&name, &about, "Rat", &format!("{numerator} / {denominator}"));
    }
    Ok(())
}

/// The color types that the title of a group names: `Color types 2 and 3`.
fn color_types(title: &str) -> Result<Vec<String>> {
    let named = title.strip_prefix("Color types ").or_else(|| title.strip_prefix("Color type "));
    let named = named.with_context(|| format!("`{title}` names no color type"))?;
    let types: Vec<String> = named.split(" and ").map(str::to_string).collect();
    ensure!(types.iter().all(|own| own.parse::<u8>().is_ok()), "`{title}` names no color type");
    ensure!(
        (types.len() > 1) == title.starts_with("Color types"),
        "`{title}` names {} color types",
        types.len()
    );
    Ok(types)
}

/// The type of the data of a chunk that has other fields for each color type.
fn by_color_type(chunk: &Chunk, fields: &Fields) -> Result<String> {
    let mut cases = Vec::new();
    for group in &fields.groups {
        let title = group.title.as_deref().context("a group without a color type")?;
        let mut own = members(&group.fields)?;
        let says: Vec<String> = group.fields.iter().map(about).collect();
        let mut says = says.join(" ");
        if let Some(size) = group.goes_on {
            own = vec![series(&group.fields, size)?];
            says += " And so on.";
        }
        cases.push(Case {
            name: lean::camel(title),
            about: format!("{title}. {says}"),
            members: own,
            when: color_types(title)?,
        });
    }
    let about = format!("{} It has other fields for each color type.", about_of(chunk));
    Ok(lean::cases(&chunk.name, &about, &cases, "(colorType : Nat)"))
}

/// `Alpha for palette index 0`, `Alpha for palette index 1`, and so on: one member with all of them.
fn series(fields: &[Field], size: Option<Size>) -> Result<Member> {
    let name = |field: &Field, i: usize| {
        field.name.strip_suffix(&i.to_string()).map(str::trim_end).map(str::to_string)
    };
    let names: Vec<Option<String>> = fields.iter().enumerate().map(|(i, field)| name(field, i)).collect();
    let first = names.first().cloned().flatten().context("the fields have no numbers")?;
    ensure!(names.iter().all(|own| own.as_ref() == Some(&first)), "the fields that go on have other names");
    ensure!(fields.iter().all(|field| Some(field.size) == size), "the fields that go on have other sizes");
    let mut member = members(&fields[..1])?.remove(0);
    member.name = lean::camel(&first);
    member.part = member.part.many();
    Ok(member)
}

/// The type of the data of any chunk, and their layout by the type of the chunk and the color type.
fn all(types: &[Chunk], by_color: &[&str], out: &mut Module) {
    out.part("The data of any chunk");
    let mut lean =
        "/-- The data of a chunk whose type the text defines. -/\ninductive ChunkData where\n".to_string();
    for chunk in types {
        lean += &format!(
            "  /-- {} ({}). -/\n  | {} (data : {})\n",
            chunk.title, chunk.section, chunk.name, chunk.name
        );
    }
    out.put(&(lean + "deriving Repr, DecidableEq"));
    let mut lean = "/-- The bytes of the data of a chunk with this type, in an image with this color type. -/\ndef ChunkData.layout (chunkType : \
                    ChunkType) (colorType : Nat) : Layout .rest ChunkData :=\n  match chunkType with"
        .to_string();
    for chunk in types {
        let name = &chunk.name;
        let own = if by_color.contains(&name.as_str()) {
            format!("({name}.layout colorType)")
        } else {
            format!("(.toEnd {name}.layout)")
        };
        lean += &format!("\n  | .{name} => .case {own} .{name} fun | .{name} data => some data | _ => none");
    }
    out.put(&lean);
}
