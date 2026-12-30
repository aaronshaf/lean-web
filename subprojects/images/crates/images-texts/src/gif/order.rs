//! What GIF89a says of all blocks together: the table of appendix A, the grammar of appendix B with the ranges of labels of §12, the passes of appendix E, and the
//! sequences of appendix G.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use super::TEXT;
use crate::lean::{self, Module, comment};

/// The blocks by the names that the table has, and how they are called here. `Image Data` is in the grammar alone.
const NAMES: &[(&str, &str)] = &[
    ("Application Extension", "applicationExtension"),
    ("Comment Extension", "commentExtension"),
    ("Global Color Table", "globalColorTable"),
    ("Graphic Control Extension", "graphicControlExtension"),
    ("Header", "header"),
    ("Image Descriptor", "imageDescriptor"),
    ("Local Color Table", "localColorTable"),
    ("Logical Screen Descriptor", "logicalScreenDescriptor"),
    ("Plain Text Extension", "plainTextExtension"),
    ("Trailer", "trailer"),
    ("Image Data", "imageData"),
];

fn named(name: &str) -> Result<&'static str> {
    let found = NAMES.iter().find(|(own, _)| *own == name);
    found.map(|(_, lean)| *lean).with_context(|| format!("no block is called `{name}`"))
}

/// A row of the table: `Trailer  Req. (1)   0x3B (059)  no     87a`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    name: String,
    is_required: bool,
    /// Whether there can be several of them.
    is_repeated: bool,
    label: Option<u64>,
    is_extension: bool,
    /// The version that has it, 0 for the one that every file has.
    version: u64,
}

impl Row {
    fn read(line: &str) -> Result<Row> {
        let columns: Vec<&str> = line.split("  ").map(str::trim).filter(|word| !word.is_empty()).collect();
        let [name, count, label, extension, version] = columns[..] else {
            bail!("`{line}` is no row of a block")
        };
        let row = Row {
            name: name.to_string(),
            is_required: count.starts_with("Req."),
            is_repeated: count.ends_with("(*)"),
            label: label.strip_prefix("0x").map(|rest| u64::from_str_radix(&rest[..2], 16)).transpose()?,
            is_extension: extension == "yes",
            version: version.split(['a', ' ']).next().and_then(|number| number.parse().ok()).unwrap_or(0),
        };
        // Printed again: the label in both ways, and the second version of blocks that got new fields.
        let count = format!(
            "{} ({})",
            if row.is_required { "Req." } else { "Opt." },
            if row.is_repeated { "*" } else { "1" }
        );
        let label = row.label.map_or("none".to_string(), |label| format!("0x{label:02X} ({label:03})"));
        let has_both = ["Image Descriptor", "Logical Screen Descriptor"].contains(&row.name.as_str());
        let version = match row.version {
            0 => "N/A".to_string(),
            own => format!("{own}a{}", if has_both { " (89a)" } else { "" }),
        };
        let printed =
            [row.name.as_str(), &count, &label, if row.is_extension { "yes" } else { "no" }, &version];
        ensure!(columns == printed, "`{line}` is read as {printed:?}");
        Ok(row)
    }
}

/// The groups that the table has below the list of all, and how a kind of blocks is called here.
const GROUPS: &[(&str, Option<&str>)] = &[
    ("Unlabeled Blocks", None),
    ("Graphic-Rendering Blocks", Some("graphicRendering")),
    ("Control Blocks", Some("control")),
    ("Special Purpose Blocks", Some("specialPurpose")),
];

/// Which blocks are in each group, in their order there.
const ORDER: &[(&str, &[&str])] = &[
    ("Unlabeled Blocks", &["Header", "Logical Screen Descriptor", "Global Color Table", "Local Color Table"]),
    ("Graphic-Rendering Blocks", &["Plain Text Extension", "Image Descriptor"]),
    ("Control Blocks", &["Graphic Control Extension"]),
    ("Special Purpose Blocks", &["Trailer", "Comment Extension", "Application Extension"]),
];

pub fn order(gif: &mut Reading, labels: &BTreeMap<String, u64>) -> Result<Module> {
    let all = gif.passage("§A", "Block Name", Some("legend:"))?;
    let mut parts = all.split("\n\n");
    let first = parts.next().context("an empty table")?;
    let (titles, first) = first.split_once('\n').context("a table without rows")?;
    let titles: Vec<&str> = titles.split("  ").map(str::trim).filter(|word| !word.is_empty()).collect();
    ensure!(titles == ["Block Name", "Required", "Label", "Ext.", "Vers."], "the titles are {titles:?}");
    let rows: Vec<Row> = first.lines().map(Row::read).collect::<Result<_>>()?;
    let mut kinds: BTreeMap<&str, &str> = BTreeMap::new();
    let mut groups = GROUPS.iter();
    for part in parts {
        let (title, own) = part.split_once('\n').with_context(|| format!("`{part}` is no group"))?;
        let (expected, kind) = groups.next().context("one group more than there should be")?;
        ensure!(title.trim() == *expected, "`{title}` stands where `{expected}` should");
        // The rows of the group in the order in which they were found.
        let mut found: Vec<&str> = Vec::new();
        for line in own.lines() {
            let row = Row::read(line)?;
            let known = rows
                .iter()
                .find(|one| **one == row)
                .with_context(|| format!("`{line}` is another row than above"))?;
            found.push(known.name.as_str());
            match kind {
                Some(kind) => {
                    let before = kinds.insert(known.name.as_str(), kind);
                    ensure!(before.is_none(), "`{}` is in two groups", known.name);
                }
                None => ensure!(known.label.is_none(), "`{}` has a label", known.name),
            }
        }
        let order =
            ORDER.iter().find(|(name, _)| name == expected).map(|(_, order)| *order).unwrap_or_default();
        ensure!(found == order, "`{expected}` are {found:?}, and not {order:?}");
    }
    ensure!(groups.next().is_none(), "a group is missing");
    for row in &rows {
        ensure!(
            row.label.is_none() || kinds.contains_key(row.name.as_str()),
            "`{}` is in no group",
            row.name
        );
        // The labels are those of the sections.
        let own: String = row.name.split(' ').collect();
        let said = labels.get(&own).copied();
        ensure!(
            row.label == said,
            "`{}` has the label {:?} here and {said:?} in its section",
            row.name,
            row.label
        );
    }
    let mut module = Module::new(
        "Gif.Order",
        TEXT,
        "Which blocks there are (appendix A), the labels of the ones that have one, with what their ranges say of blocks that nobody knows (§12), and in which order \
         they stand (appendix B).",
        &[],
    );
    module.put(&format!(
        "{}\ninductive Block where{}\nderiving Repr, DecidableEq, Inhabited",
        comment("A block, by its name in the grammar.", 0),
        NAMES.iter().map(|(_, lean)| format!("\n  | {lean}")).collect::<String>()
    ));
    module.part("The table of all blocks");
    let arms = |value: &dyn Fn(&Row) -> String| -> Result<String> {
        rows.iter().map(|row| Ok(format!("\n  | .{} => {}", named(&row.name)?, value(row)))).collect()
    };
    let introducer = labels.get("Extension Introducer").context("no section says how an extension begins")?;
    module.define(
        "extensionIntroducer",
        "With which byte every extension begins, in front of its label (§23 to §26).",
        "Nat",
        &format!("0x{introducer:02X}"),
    );
    module.put(&format!(
        "/-- The label of a block. That of an extension stands behind `extensionIntroducer`. -/\ndef Block.label? : Block → Option Nat{}\n  | .imageData => none",
        arms(&|row| row.label.map_or("none".into(), |label| format!("some 0x{label:02X}")))?
    ));
    module.put(&format!(
        "/-- Whether a file has to have it. An image has to have its data. -/\ndef Block.isRequired : Block → Bool{}\n  | .imageData => false",
        arms(&|row| row.is_required.to_string())?
    ));
    module.put(&format!(
        "/-- Whether there can be more than one of them. -/\ndef Block.isRepeated : Block → Bool{}\n  | .imageData => true",
        arms(&|row| row.is_repeated.to_string())?
    ));
    module.put(&format!(
        "/-- The first version that has it, 87 or 89, and 0 for the one that every file has. -/\ndef Block.version : Block → Nat{}\n  | .imageData => 87",
        arms(&|row| row.version.to_string())?
    ));
    ranges(gif, &rows, &kinds, &mut module)?;
    grammar(gif, &mut module)?;
    Ok(module)
}

/// The ranges of labels, which say of a block that nobody knows what kind it has. Only the numbers are read here, each in both of its ways; the sentences around them wait for a mark.
fn ranges(gif: &mut Reading, rows: &[Row], kinds: &BTreeMap<&str, &str>, module: &mut Module) -> Result<()> {
    // Each range by its last number and the words behind it; the numbers in parentheses are the same ones in decimal digits.
    let last = |gif: &mut Reading, sentence: &str| -> Result<(u64, u64)> {
        let [most, least, same] = gif.numbers::<3>("§12", sentence)?;
        ensure!(most == same, "`{sentence}` has {most} and {same}");
        Ok((least, most))
    };
    let rendering = last(gif, "-{n} ({n}-{n}) are the Graphic Rendering")?;
    // The first range is without the label of the trailer, and §12 names the trailer among the blocks for control.
    let [without] = gif.numbers::<1>("§12", "excluding the Trailer ({n})")?;
    let control = last(gif, "-{n} ({n}-{n}) are the Control")?;
    let special = last(gif, "-{n} ({n}-{n}) are the Special Purpose")?;
    ensure!(
        rendering.0 == 0 && rendering.1 + 1 == control.0 && control.1 + 1 == special.0 && special.1 == 255,
        "the ranges are {rendering:?}, {control:?} and {special:?}"
    );
    module.part("Kinds of blocks, by their labels");
    module.put(
        "/-- What a block is there for: it draws something, it says something about the one behind it or about the whole, or a decoder can go past it. -/\n\
         inductive BlockKind where\n  | graphicRendering\n  | control\n  | specialPurpose\nderiving Repr, DecidableEq, Inhabited",
    );
    ensure!(
        rows.iter().any(|row| row.name == "Trailer" && row.label == Some(without)),
        "§12 leaves out 0x{without:02X}, which is not the label of the trailer"
    );
    module.put(&format!(
        "/-- The kind of a block with this label, also when nobody knows it (§12). That of the trailer is taken out of the labels of those that draw, and §12 names the trailer among the blocks for control. -/\n\
         def BlockKind.of (label : Nat) : BlockKind :=\n  if label = 0x{without:02X} then .control else if label ≤ 0x{:02X} then .graphicRendering else if label ≤ 0x{:02X} then .control else .specialPurpose",
        rendering.1, control.1
    ));
    // The table says the same of all that it has, but of the trailer, which it has among those for a special purpose.
    for row in rows {
        let Some(label) = row.label else { continue };
        let kind = match label {
            _ if label == without => "control",
            _ if label <= rendering.1 => "graphicRendering",
            _ if label <= control.1 => "control",
            _ => "specialPurpose",
        };
        let said = kinds.get(row.name.as_str()).copied().unwrap_or_default();
        ensure!(
            kind == said || row.name == "Trailer",
            "`{}` is for {said} by the table, and for {kind} by its label",
            row.name
        );
    }
    Ok(())
}

/// The rules of the grammar, `<name> ::= [Block] <other name>`.
fn grammar(gif: &mut Reading, module: &mut Module) -> Result<()> {
    let text = gif.passage("§B", "<GIF Data Stream> ::=     Header", Some("NOTE :"))?;
    let mut rules: Vec<(String, String)> = Vec::new();
    for line in text.lines().map(str::trim).filter(|line| !line.is_empty()) {
        match line.split_once("::=") {
            Some((name, own)) => {
                let name = name.trim().strip_prefix('<').and_then(|name| name.strip_suffix('>'));
                rules.push((
                    name.with_context(|| format!("`{line}` has no name"))?.to_string(),
                    own.trim().to_string(),
                ));
            }
            None => {
                let last = rules.last_mut().context("a rule goes on that has not begun")?;
                last.1 += &format!(" {line}");
            }
        }
    }
    let word = |name: &str| -> String {
        let words = name.split([' ', '-']);
        let word = |(i, word): (usize, &str)| {
            let lower = word.to_lowercase();
            if i == 0 { lower } else { lower[..1].to_uppercase() + &lower[1..] }
        };
        words.enumerate().map(word).collect()
    };
    module.part("The grammar");
    module.put(
        "/-- What a rule says. -/\ninductive Phrase where\n  | block (own : Block)\n  | rule (name : String)\n  | optional (own : Phrase)\n  | many (own : Phrase)\n  \
         | all (parts : List Phrase)\n  | one (of : List Phrase)\nderiving Repr, Inhabited",
    );
    let known: Vec<String> = rules.iter().map(|(name, _)| name.clone()).collect();
    let mut arms = Vec::new();
    for (name, own) in &rules {
        let sides: Vec<String> =
            own.split(" | ").map(|side| sequence(side.trim(), &known, &word)).collect::<Result<_>>()?;
        let lean = if sides.len() == 1 { sides[0].clone() } else { format!(".one [{}]", sides.join(", ")) };
        arms.push(format!("({}, {lean})", lean::string(&word(name))));
    }
    module.define(
        "grammar",
        "The rules in their order; the first one is a whole file (appendix B).",
        "List (String × Phrase)",
        &format!("[{}]", arms.join(",\n    ")),
    );
    Ok(())
}

/// One side of a rule: words in `<>` are rules, `[…]` may be there, `*` says that there are as many as one likes, and all other words are blocks.
fn sequence(text: &str, known: &[String], word: &dyn Fn(&str) -> String) -> Result<String> {
    let mut parts = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (part, after) = if let Some(own) = rest.strip_prefix('<') {
            let (name, after) = own.split_once('>').with_context(|| format!("`{rest}` has no end"))?;
            ensure!(known.iter().any(|own| own == name), "no rule is called `{name}`");
            (format!(".rule {}", lean::string(&word(name))), after)
        } else if let Some(own) = rest.strip_prefix('[') {
            let (name, after) = own.split_once(']').with_context(|| format!("`{rest}` has no end"))?;
            (format!(".optional (.block .{})", named(name.trim())?), after)
        } else {
            // The longest name of a block with which the rest begins.
            let found =
                NAMES.iter().filter(|(name, _)| rest.starts_with(name)).max_by_key(|(name, _)| name.len());
            let (name, lean) = found.with_context(|| format!("`{rest}` begins with no block"))?;
            (format!(".block .{lean}"), &rest[name.len()..])
        };
        let (part, after) = match after.strip_prefix('*') {
            Some(after) => (format!(".many ({part})"), after),
            None => (part, after),
        };
        parts.push(part);
        rest = after.trim_start();
    }
    Ok(if parts.len() == 1 { parts.remove(0) } else { format!(".all [{}]", parts.join(", ")) })
}

/// The four passes of an interlaced image (appendix E), and the example that shows them.
pub fn passes(gif: &mut Reading) -> Result<Module> {
    let mut all: Vec<(u64, u64)> = Vec::new();
    let text = gif.paragraph("§E", "Group 1")?;
    for (i, line) in text.lines.iter().enumerate() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let [_, group, _, _, step, _, _, _, _, row, _, pass] = words[..] else {
            bail!("`{line}` is no pass")
        };
        let number =
            |text: &str| -> Result<u64> { Ok(text.trim_matches(|c: char| !c.is_ascii_digit()).parse()?) };
        ensure!(
            number(group)? == i as u64 + 1 && number(pass)? == i as u64 + 1,
            "`{line}` is not pass {}",
            i + 1
        );
        all.push((number(row)?, number(step)?));
        let (row, step) = all[i];
        let end = if step == 2 { "nd" } else { "th" };
        let printed =
            format!("Group {0} : Every {step}{end}. row, starting with row {row}. (Pass {0})", i + 1);
        ensure!(words.join(" ") == printed, "`{line}` is read as `{printed}`");
    }
    ensure!(all.len() == 4, "an image has {} passes", all.len());
    // The example has a line for each row, and at its end the number of the pass.
    let example = gif.paragraph("§E", "0    -----")?;
    for (row, line) in example.lines.iter().enumerate() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let [number, bar, pass] = words[..] else { bail!("`{line}` is no row of the example") };
        let expected = all
            .iter()
            .position(|(first, step)| row as u64 >= *first && (row as u64 - first).is_multiple_of(*step));
        let is_it = number.parse() == Ok(row)
            && expected.map(|i| (i + 1).to_string()).as_deref() == Some(pass)
            && bar == "-".repeat(41);
        ensure!(is_it, "the example has `{line}` for row {row}, and the passes say {expected:?}");
    }
    ensure!(example.lines.len() == 20, "the example has {} rows", example.lines.len());
    let mut module =
        Module::new("Gif.Interlace", TEXT, "How an interlaced image orders its rows (appendix E).", &[]);
    let list: Vec<String> = all.iter().map(|(first, step)| format!("({first}, {step})")).collect();
    module.define(
        "passes",
        "Of each pass its first row, and how many rows it is to the next one.",
        "List (Nat × Nat)",
        &format!("[{}]", list.join(", ")),
    );
    Ok(module)
}

/// The names in the form of a terminal's answer, in their order.
const ANSWER: [&str; 8] = [
    "version",
    "protocol",
    // Of each device.
    "dev",
    "width",
    "height",
    // Of its colors.
    "color-bits",
    "color-res",
    // The carriage return.
    "CR",
];

/// The sequences by which a host and a terminal agree on GIF (appendix G), which are bytes.
pub fn screen(gif: &mut Reading) -> Result<Module> {
    let mut module = Module::new(
        "Gif.Dialogue",
        TEXT,
        "What a host and a terminal send each other to agree on GIF (appendix G). No file has any of it.",
        &[],
    );
    let bytes = |text: &str, sign: &str| -> Result<Vec<u8>> {
        let own: Vec<u8> = text
            .split_whitespace()
            .filter_map(|word| word.strip_prefix("0x"))
            .map(|word| u8::from_str_radix(word, 16))
            .collect::<Result<_, _>>()?;
        // `ESC[>0g`, sign by sign.
        let said: Vec<u8> = [0x1B].into_iter().chain(sign.trim_start_matches("ESC").bytes()).collect();
        ensure!(own == said, "`{sign}` stands beside {own:02x?}");
        Ok(own)
    };
    let ask = gif.paragraph("§G", "ESC[>0g")?.text();
    let ask = bytes(&ask, ask.split_whitespace().next().unwrap_or_default())?;
    module.define("enquiry", "The question which graphics a terminal has.", "ByteArray", &lean::bytes(&ask));
    // The form of the answer, and the answer that is shown.
    let form = gif.paragraph("§G", "#version")?.text();
    let names: Vec<&str> =
        form.split(|c: char| !c.is_ascii_alphabetic() && c != '-').filter(|own| !own.is_empty()).collect();
    let signs: String =
        form.chars().filter(|c| !c.is_ascii_alphabetic() && !c.is_whitespace() && *c != '-').collect();
    ensure!(signs == "#;{;,,,,}...<>" && names == ANSWER, "the answer has the form `{form}`");
    let example = gif.paragraph("§G", "#87a;")?.text();
    let example = example.trim().trim_end_matches("<CR>");
    module.define(
        "answer",
        "The answer that the text shows, of a terminal with three modes. It ends with a carriage return.",
        "String",
        &format!("\"{example}\\r\""),
    );
    for (sign, name, about) in [
        ("ESC[>1g", "onScreen", "What is sent before an image that is to go on the screen."),
        ("ESC[>2g", "onPrinter", "What is sent before one that is to go to a printer."),
    ] {
        // The sequence stands in front of a sentence, which waits for a mark.
        let own = gif.says("§G", &format!("{sign} {{w}}"))?;
        ensure!(own == ["Display"], "`{sign}` stands before `{own:?}`");
        let own = gif.paragraph("§G", "0x1B")?.text();
        module.define(name, about, "ByteArray", &lean::bytes(&bytes(&own, sign)?));
    }
    Ok(module)
}
