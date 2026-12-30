//! GIF89a (spec 066 FR2, FR18): its blocks from their drawings, the values that are fixed, the table of all blocks, the grammar, and the passes of an
//! interlaced image. Its words may not be in the repository (spec 003 FR14), so nothing here has more of them than names, and what a sentence says of a number is
//! found by the signs around it.

mod drawings;
mod order;
pub mod text;

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use crate::lean::{self, Member, Module, Part, camel, comment};
use drawings::{Block, Field, Kind};

const TEXT: &str = "GIF89a";

/// The blocks that have a drawing: the section, the name in Lean, and a title for each of its boxes that has a structure of its own.
const BLOCKS: &[(&str, &str)] = &[
    ("§17", "Header"),
    ("§18", "LogicalScreenDescriptor"),
    ("§20", "ImageDescriptor"),
    ("§23", "GraphicControlExtension"),
    ("§24", "CommentExtension"),
    ("§25", "PlainTextExtension"),
    ("§26", "ApplicationExtension"),
];

/// What the fields of a block mean, in our own words, by block and name.
const ABOUT: &[(&str, &str, &str)] = &[
    ("Header", "Version", "The version: `87a`, `89a`, or another one."),
    ("LogicalScreenDescriptor", "Logical Screen Width", "How many columns the screen has."),
    ("LogicalScreenDescriptor", "Logical Screen Height", "How many rows it has."),
    ("LogicalScreenDescriptor", "Global Color Table Flag", "Whether a Global Color Table follows."),
    ("LogicalScreenDescriptor", "Color Resolution", "The bits of a primary color in the original, less 1."),
    ("LogicalScreenDescriptor", "Sort Flag", "Whether the table has the most important colors first."),
    (
        "LogicalScreenDescriptor",
        "Size of Global Color Table",
        "By which number the table has its size (`entries`).",
    ),
    (
        "LogicalScreenDescriptor",
        "Background Color Index",
        "Which color of the table the screen has where no image is.",
    ),
    (
        "LogicalScreenDescriptor",
        "Pixel Aspect Ratio",
        "By which number a pixel has its shape (`aspectRatio`), or 0.",
    ),
    ("ImageDescriptor", "Image Left Position", "The column of the screen in which the image begins."),
    ("ImageDescriptor", "Image Top Position", "The row in which it begins."),
    ("ImageDescriptor", "Image Width", "How many columns it has."),
    ("ImageDescriptor", "Image Height", "How many rows it has."),
    ("ImageDescriptor", "Local Color Table Flag", "Whether a Local Color Table follows."),
    ("ImageDescriptor", "Interlace Flag", "Whether its rows come in four passes."),
    ("ImageDescriptor", "Sort Flag", "Whether the table has the most important colors first."),
    ("ImageDescriptor", "Reserved", "Two bits that are 0."),
    ("ImageDescriptor", "Size of Local Color Table", "By which number the table has its size (`entries`)."),
    ("GraphicControlExtension", "Reserved", "Three bits that are 0."),
    (
        "GraphicControlExtension",
        "Disposal Method",
        "What happens to the graphic after it was shown (`Disposal.of?`).",
    ),
    ("GraphicControlExtension", "User Input Flag", "Whether to wait for the user."),
    ("GraphicControlExtension", "Transparent Color Flag", "Whether there is a transparent index."),
    (
        "GraphicControlExtension",
        "Delay Time",
        "How long to wait after the graphic, in hundredths of a second.",
    ),
    ("GraphicControlExtension", "Transparent Color Index", "The index that leaves a pixel as it is."),
    ("CommentExtension", "Comment Data", "The text, in its sub-blocks."),
    ("PlainTextExtension", "Text Grid Left Position", "The column of the screen in which the grid begins."),
    ("PlainTextExtension", "Text Grid Top Position", "The row in which it begins."),
    ("PlainTextExtension", "Text Grid Width", "How many columns of pixels it has."),
    ("PlainTextExtension", "Text Grid Height", "How many rows of pixels it has."),
    ("PlainTextExtension", "Character Cell Width", "How many columns of pixels a cell has."),
    ("PlainTextExtension", "Character Cell Height", "How many rows of pixels a cell has."),
    (
        "PlainTextExtension",
        "Text Foreground Color Index",
        "The color of the letters in the Global Color Table.",
    ),
    ("PlainTextExtension", "Text Background Color Index", "The color behind them."),
    ("PlainTextExtension", "Plain Text Data", "The letters, in their sub-blocks."),
    ("ApplicationExtension", "Application Identifier", "Eight letters that say whose it is."),
    ("ApplicationExtension", "Appl. Authentication Code", "Three bytes that belong to them."),
    ("ApplicationExtension", "Application Data", "What the application has there, in its sub-blocks."),
];

/// The names of fields that one item calls otherwise than the drawing does.
const CALLED: &[(&str, &str)] = &[
    ("Graphic Control Label", "Graphic Control Label"),
    ("Transparent Color Flag", "Transparency Flag"),
    ("Transparent Color Index", "Transparency Index"),
    ("Text Grid Width", "Image Grid Width"),
    ("Text Grid Height", "Image Grid Height"),
    ("Appl. Authentication Code", "Application Authentication Code"),
    ("Application Label", "Application Extension Label"),
    ("Extension Label", "Application Extension Label"),
];

/// The Lean files, by their names in the directory.
pub fn files(gif: &mut Reading) -> Result<Vec<(String, String)>> {
    let mut blocks = Module::new(
        "Gif.Blocks",
        TEXT,
        "The blocks of a GIF file by their drawings (§15 to §27), with the names of the text. A layout says which values some bytes are. The label with which a \
         block begins is no part of it (`Label`), and data in sub-blocks are bytes, in as many sub-blocks as they were.",
        &["Images.Gif.SubBlocks", "Raster.Layout"],
    );
    let mut labels: BTreeMap<String, u64> = BTreeMap::new();
    // The drawings of a sub-block, of the end of them, of the color tables, of the image data and of the trailer have forms of their own.
    let sub = drawing(gif, "§15")?;
    ensure!(is_like(&sub, &[&[("Block Size", 1), ("Data Values", 255)]]), "§15 draws {sub:?}");
    let end = drawing(gif, "§16")?;
    ensure!(is_like(&end, &[&[("Block Size", 1)]]), "§16 draws {end:?}");
    blocks.part("The parts of all blocks");
    blocks.define(
        "blockTerminator",
        "What the last sub-block says for its size (§16).",
        "Nat",
        &fixed(gif, "§16", "")?.to_string(),
    );
    for (section, name) in BLOCKS {
        let drawn = drawing(gif, section)?;
        if *name == "Header" {
            blocks.define(
                "signature",
                "With which bytes a file begins (§17).",
                "String",
                &lean::string(&signature(gif)?),
            );
        }
        blocks.part(&format!("{} ({section})", words_of(name)));
        block(gif, section, name, drawn, &mut blocks, &mut labels)?;
    }
    for section in ["§19", "§21"] {
        color_table(gif, section)?;
    }
    image_data(gif)?;
    // The value of the trailer stands in front of its drawing.
    labels.insert("Trailer".to_string(), fixed(gif, "§27", "")?);
    let trailer = drawing(gif, "§27")?;
    ensure!(is_like(&trailer, &[&[("GIF Trailer", 1)]]), "§27 draws {trailer:?}");
    Ok([blocks, order::order(gif, &labels)?, order::passes(gif)?, order::screen(gif)?]
        .into_iter()
        .map(Module::file)
        .collect())
}

/// `Logical Screen Descriptor` of `LogicalScreenDescriptor`.
fn words_of(name: &str) -> String {
    let mut out = String::new();
    for c in name.chars() {
        if c.is_uppercase() && !out.is_empty() {
            out.push(' ');
        }
        out.push(c);
    }
    out
}

/// A drawing by its boxes. What it only draws, such as how many lines stand between two others, is held by a number of all of its lines.
fn drawing(gif: &mut Reading, section: &str) -> Result<Vec<Block>> {
    let paragraph = gif.next(section, Form::Notation)?;
    let read = drawings::read(&paragraph.lines).with_context(|| format!("the drawing of {section}"))?;
    held(section, &paragraph.lines)?;
    Ok(read)
}

/// The numbers of all drawings, by their sections. In a text with another one somebody has to look at it again.
const DRAWN: &[(&str, u64)] = &[
    ("§15", 0x97bb7dbc16725a07),
    ("§16", 0x48c08dba9a7a8f44),
    ("§17", 0x6ff1cf0a5f80559e),
    ("§18", 0xbf2c6266e85e1de0),
    ("§20", 0x6e3309263fa3e5ac),
    ("§23", 0xf7075caccd2b5d2b),
    ("§24", 0x3f0c34806def4323),
    ("§25", 0x865cd1633a120275),
    ("§26", 0xae1c0bc831271732),
    ("§19", 0x683a48a56cc66ec1),
    ("§21", 0x683a48a56cc66ec1),
    ("§22", 0x42ac930636bee57d),
    ("§27", 0xcfc92cfe5b40edc7),
];

fn held(section: &str, lines: &[String]) -> Result<()> {
    let own = units::marks::number_of(&lines.join("\n"));
    let known = DRAWN.iter().find(|(name, _)| *name == section).map(|(_, number)| *number);
    ensure!(known == Some(own), "{section} is drawn in another way: its number is {own:#018x}");
    Ok(())
}

/// Whether a drawing has these boxes with these fields, each with so many bytes.
fn is_like(drawn: &[Block], expected: &[&[(&str, usize)]]) -> bool {
    drawn.len() == expected.len()
        && drawn.iter().zip(expected).all(|(block, own)| {
            block.fields.iter().map(|field| (field.name.as_str(), field.count)).eq(own.iter().copied())
        })
}

/// The number that a field always has, by what stands behind it: the first words of the next item. Nothing else of the sentence is taken.
fn fixed(gif: &mut Reading, section: &str, behind: &str) -> Result<u64> {
    let [number] = gif.numbers::<1>(section, &format!("fixed value {{n}}.{behind}"))?;
    Ok(number)
}

/// The three letters with which a file begins.
fn signature(gif: &mut Reading) -> Result<String> {
    let found = gif.says("§17", "fixed value '{w}'.")?;
    Ok(found[0].clone())
}

/// The structure of a block with its layout: what is always the same is no member, but `exactly`, and the label stands in front of the rest.
fn block(
    gif: &mut Reading,
    section: &str,
    name: &str,
    drawn: Vec<Block>,
    module: &mut Module,
    labels: &mut BTreeMap<String, u64>,
) -> Result<()> {
    let is_extension = drawn.len() > 1;
    let mut members: Vec<Member> = Vec::new();
    let mut lead: Vec<String> = Vec::new();
    let fields: Vec<(usize, &Block, &Field)> = drawn
        .iter()
        .enumerate()
        .flat_map(|(i, block)| block.fields.iter().map(move |field| (i, block, field)))
        .collect();
    // The items below the drawing are numbered through, and have the names of the drawing or others.
    let items = items(gif, section)?;
    let item = |field: &str| -> Result<usize> {
        let own: Vec<&str> = CALLED
            .iter()
            .filter(|(drawn, _)| *drawn == field)
            .map(|(_, said)| *said)
            .chain([field])
            .collect();
        let found = items.iter().position(|item| own.contains(&item.as_str()));
        found.with_context(|| format!("{section} has no item for `{field}`: {items:?}"))
    };
    let about = |field: &str| -> Result<String> {
        let found = ABOUT.iter().find(|(block, own, _)| *block == name && *own == field);
        found
            .map(|(_, _, about)| about.to_string())
            .with_context(|| format!("nobody says what `{field}` of {name} is"))
    };
    // What stands behind the item of a field: the number of the next one.
    let behind = |field: &str| -> Result<String> {
        let next = item(field)? + 1;
        Ok(if next < items.len() { format!(" {})", ROMAN[next]) } else { String::new() })
    };
    let mut size = 0;
    let mut said_size = None;
    for (at, own, field) in &fields {
        match (field.name.as_str(), field.kind) {
            // With which byte it begins, and what kind of extension it is.
            ("Extension Introducer", Kind::Byte) => {
                let number = fixed(gif, section, &behind(&field.name)?)?;
                let before = labels.insert("Extension Introducer".to_string(), number);
                ensure!(before.is_none_or(|before| before == number), "two introducers of extensions");
            }
            ("Image Separator", Kind::Byte) => {
                labels.insert(name.to_string(), fixed(gif, section, &behind(&field.name)?)?);
            }
            (label, Kind::Byte) if is_extension && *at == 0 => {
                labels.insert(name.to_string(), fixed(gif, section, &behind(label)?)?);
            }
            ("Block Size", Kind::Byte) => said_size = Some(fixed(gif, section, &behind("Block Size")?)?),
            ("Block Terminator", Kind::Byte) => ensure!(own.fields.len() == 1, "{name} ends in the middle"),
            ("Signature", Kind::Bytes(3)) => lead.push("(.exactly signature.toUTF8)".to_string()),
            (_, Kind::Packed) => {
                size += 1;
                for (part, count) in &field.bits {
                    if part != "Reserved" {
                        item(part)?;
                    }
                    let of = if *count == 1 { "Bool" } else { "Nat" };
                    members.push(Member {
                        name: camel(part),
                        about: about(part)?,
                        part: Part::new(of, &bits(*count)),
                        depends: None,
                    });
                }
            }
            (own, kind) => {
                // The data of an application have no item: the drawing alone says that they are sub-blocks.
                if own != "Application Data" {
                    item(own)?;
                }
                let part = match kind {
                    Kind::Byte => Part::new("Nat", ".number 1"),
                    Kind::Unsigned => Part::new("Nat", ".little 2"),
                    Kind::Bytes(count) => Part::new("ByteArray", &format!(".bytes {count}")),
                    Kind::SubBlocks => Part::new("Array ByteArray", "Images.Gif.subBlocks"),
                    Kind::Packed => bail!("a byte with parts is read above"),
                };
                size += if kind == Kind::SubBlocks { 0 } else { field.count };
                members.push(Member { name: camel(own), about: about(own)?, part, depends: None });
            }
        }
    }
    // The size that an extension says is that of the box behind it.
    if let Some(said) = said_size {
        ensure!(said == size as u64, "{name} says {said} bytes, and the drawing has {size}");
        lead.push(format!("(.exactly ⟨#[{said}]⟩)"));
    }
    let ends = fields.last().is_some_and(|(_, _, field)| field.name == "Block Terminator")
        && !fields.iter().any(|(_, _, field)| field.kind == Kind::SubBlocks);
    module.put(&structure(name, section, &members, &lead, ends)?);
    Ok(())
}

/// The layout of the bits of a byte.
fn bits(count: usize) -> String {
    if count == 1 { ".flag".to_string() } else { format!(".number {count}") }
}

/// The numbers of items.
const ROMAN: [&str; 13] = ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii", "xiii"];

/// The names of the items of a section, `iv) Disposal Method - …`, in the order of their numbers. The recommendations behind them have items of their own.
fn items(gif: &Reading, section: &str) -> Result<Vec<String>> {
    let own = gif.sections().iter().find(|own| Some(own.name.as_str()) == section.strip_prefix('§'));
    let own = own.with_context(|| format!("there is no {section}"))?;
    let mut found: Vec<String> = Vec::new();
    for paragraph in &own.paragraphs {
        let text = paragraph.text().split_whitespace().collect::<Vec<_>>().join(" ");
        let Some((number, rest)) = text.split_once(") ") else { continue };
        if ROMAN.get(found.len()) == Some(&number) {
            let end = [" - ", ". "].iter().filter_map(|sign| rest.find(sign)).min();
            found.push(end.map_or(rest, |end| &rest[..end]).trim_end_matches('.').to_string());
        }
    }
    Ok(found)
}

/// A structure whose members follow each other in bytes; those of a packed byte are taken out of it together. `lead` are the bytes in front that are always the same.
fn structure(name: &str, section: &str, members: &[Member], lead: &[String], ends: bool) -> Result<String> {
    let mut out = format!(
        "{}\nstructure {name} where\n",
        comment(&format!("The {} (§{}).", words_of(name), &section[2..]), 0)
    );
    for member in members {
        out += &format!("{}\n  {} : {}\n", comment(&member.about, 2), member.name, member.part.of);
    }
    // Members of a packed byte have layouts of bits.
    let is_bit = |member: &Member| {
        member.part.layout == ".flag"
            || member.part.of == "Nat" && {
                let packed = [".number 2", ".number 3"];
                packed.contains(&member.part.layout.as_str())
            }
    };
    let mut parts: Vec<(String, Vec<&str>)> = Vec::new();
    let mut i = 0;
    while i < members.len() {
        if is_bit(&members[i]) {
            let run: Vec<&Member> = members[i..].iter().take_while(|member| is_bit(member)).collect();
            let layouts: Vec<String> = run.iter().map(|member| lean::argument(&member.part.layout)).collect();
            let (last, first) = layouts.split_last().context("a part of a byte")?;
            let chain = first.iter().rev().fold(last.clone(), |after, own| format!("(.pair {own} {after})"));
            parts.push((
                format!("(.bigBits {chain})"),
                run.iter().map(|member| member.name.as_str()).collect(),
            ));
            i += run.len();
        } else {
            parts.push((lean::argument(&members[i].part.layout), vec![members[i].name.as_str()]));
            i += 1;
        }
    }
    let tuple = |names: &[&str]| {
        if names.len() == 1 { names[0].to_string() } else { format!("({})", names.join(", ")) }
    };
    let (last, first) = parts.split_last().context("a block without fields")?;
    let mut layout = if ends {
        format!(".before {} (.exactly ⟨#[blockTerminator.toUInt8]⟩)", last.0)
    } else {
        last.0.clone()
    };
    for (own, _) in first.iter().rev() {
        layout = format!(".pair {own} <| {layout}");
    }
    for own in lead.iter().rev() {
        layout = format!(".behind {own} <| {layout}");
    }
    let names: Vec<&str> = members.iter().map(|member| member.name.as_str()).collect();
    let groups: Vec<String> = parts.iter().map(|(_, names)| tuple(names)).collect();
    let back: Vec<String> = parts
        .iter()
        .map(|(_, names)| {
            tuple(
                &names
                    .iter()
                    .map(|name| format!("x.{name}"))
                    .collect::<Vec<_>>()
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    let of = |all: &[String]| tuple(&all.iter().map(String::as_str).collect::<Vec<_>>());
    out += &format!(
        "deriving Repr, DecidableEq, Inhabited\n\n/-- Its bytes, behind its label. -/\ndef {name}.layout : Layout .own {name} :=\n  .map ({layout})\n    (fun {} => ⟨{}⟩) fun x => {}",
        of(&groups),
        names.join(", "),
        of(&back),
    );
    Ok(out)
}

/// A color table is drawn with 256 entries of three bytes, red, green and blue.
fn color_table(gif: &mut Reading, section: &str) -> Result<()> {
    let paragraph = gif.next(section, Form::Notation)?;
    let numbered: Vec<(String, String)> = paragraph
        .lines
        .iter()
        .filter(|line| line.contains("Byte"))
        .map(|line| {
            let line = line.replace('|', " ");
            let words: Vec<&str> = line.split_whitespace().collect();
            let (number, words) = match words[0].parse::<usize>() {
                Ok(_) => (words[0], &words[1..]),
                Err(_) => ("", &words[..]),
            };
            (number.to_string(), words.join(" "))
        })
        .collect();
    let names = ["Red", "Green", "Blue"];
    let expected: Vec<(String, String)> = [0, 1, 2, 3, 4, 766, 767]
        .iter()
        .map(|byte| {
            let has_number = *byte < 4 || *byte == 767;
            let number = if has_number { byte.to_string() } else { String::new() };
            (number, format!("{} {} Byte", names[byte % 3], byte / 3))
        })
        .collect();
    ensure!(numbered == expected, "{section} draws {numbered:?}");
    held(section, &paragraph.lines)
}

fn image_data(gif: &mut Reading) -> Result<()> {
    let drawn = drawing(gif, "§22")?;
    let kinds: Vec<Vec<(&str, Kind)>> = drawn
        .iter()
        .map(|block| block.fields.iter().map(|own| (own.name.as_str(), own.kind)).collect())
        .collect();
    ensure!(
        kinds == [[("LZW Minimum Code Size", Kind::Byte)], [("Image Data", Kind::SubBlocks)]],
        "§22 draws {kinds:?}"
    );
    Ok(())
}
