//! The code of the text and what it draws with letters (PNG 3, §4.4, §8.1, §11.3.4.5.2, §12.4, §13.10 and annex D).

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::c::{Expr, Item, Source, Statement};
use rfc_text::reading::Reading;
use units::sentences::Form;

use super::chunks::hexadecimal;
use super::reasons;
use crate::lean::{self, Module};

/// The transformations of a reference image, by what the text calls them, and their names in Lean.
const TRANSFORMATIONS: [(&str, &str, &str); 5] = [
    ("alpha separation", "alphaSeparation", "§4.4.1"),
    ("indexing", "indexing", "§4.4.2"),
    ("RGB merging", "rgbMerging", "§4.4.3"),
    ("alpha compaction", "alphaCompaction", "§4.4.4"),
    ("sample depth scaling", "sampleDepthScaling", "§4.4.5"),
];

/// The module about the passes of an interlaced image (§8.1 and §13.10).
pub fn interlace(png: &mut Reading) -> Result<Module> {
    let about = "The passes of interlace method 1, Adam7: the pattern (PNG 3 §8.1), and the code that shows them as they come (§13.10).";
    let mut out = Module::new("Png.Interlace", "PNG 3", about, &["Images.Png.Loops"]);
    let sentence = "The pass in which each pixel is transmitted (numbered from {n} to {n}) is defined by replicating the following {n}-by-{n} \
                    pattern over the entire image, starting at the upper left corner:";
    let [first, last, height, width] = png.numbers::<4>("§8.1", sentence)?;
    let mut rows = Vec::new();
    for line in png.next("§8.1", Form::Code)?.lines {
        let row: Vec<u64> =
            line.split(' ').map(str::parse).collect::<Result<_, _>>().with_context(|| line.clone())?;
        ensure!(
            row.len() as u64 == width && row.iter().all(|pass| (first..=last).contains(pass)),
            "`{line}` is no row"
        );
        rows.push(lean::numbers(&row));
    }
    ensure!(rows.len() as u64 == height, "the pattern has {} rows", rows.len());
    let words = sentence.replace("{n}", "{}").trim_end_matches(':').to_string();
    let words =
        [first, last, height, width].iter().fold(words, |words, n| words.replacen("{}", &n.to_string(), 1));
    out.define(
        "adam7",
        &format!("\"{words}\" (§8.1)"),
        "List (List Nat)",
        &format!("[\n    {}]", rows.join(",\n    ")),
    );
    // The code: what is declared elsewhere, arrays, variables, and loops.
    let elsewhere = png.next("§13.10", Form::Code)?.lines.join(" ");
    let elsewhere =
        elsewhere.trim().strip_prefix("/*").and_then(|text| text.strip_suffix("*/")).context("no comment")?;
    let elsewhere = elsewhere.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut arrays = Vec::new();
    for line in png.next("§13.10", Form::Code)?.lines {
        let (name, values) = array(&line)?;
        ensure!(values.len() as u64 == last + 1 - first, "{name} has {} values", values.len());
        out.define(&name, &format!("`{line}` (§13.10)"), "List Nat", &lean::numbers(&values));
        arrays.push(name);
    }
    let variables = png.next("§13.10", Form::Code)?.text();
    let code = png.next("§13.10", Form::Code)?;
    let code_text = code.text();
    let source = Source::read_statements(
        "void visits(long height, long width)",
        &format!("{variables}\n{code_text}"),
    )?;
    let [(Item::Function(function), _)] = &source.items[..] else { bail!("the code is no function") };
    let mut declared = Vec::new();
    let mut statements = Vec::new();
    for statement in &function.body.statements {
        match statement {
            Statement::Declare(_, own) => declared.extend(own.iter().map(|variable| variable.name.clone())),
            _ => statements.push(statement),
        }
    }
    let given = ["height".to_string(), "width".to_string()];
    let mut counted = Vec::new();
    let lean = loops(&statements, &arrays, &given, "  ", &mut counted)?;
    ensure!(declared == counted, "the code declares {declared:?}, and counts with {counted:?}");
    let shown: Vec<String> = code.lines.iter().map(|line| format!("  {line}")).collect();
    out.put(&format!(
        "/-- What the code of the text visits, in its order: the row and the column of each pixel, and the height and the width of the rectangle \
         that\nit paints (§13.10).\n{}\n```\n{}\n``` -/\ndef visits (height width : Nat) : List (Nat × Nat × Nat × Nat) :=\n{lean}",
        lean::wrapped(&format!("\"{elsewhere}\" (§13.10)"), 0),
        shown.join("\n")
    ));
    Ok(out)
}

/// `int starting_row[7]  = { 0, 0, 4, 0, 2, 0, 1 };`
fn array(line: &str) -> Result<(String, Vec<u64>)> {
    let said = || format!("`{line}` is no array");
    let (left, right) = line.split_once('=').with_context(said)?;
    let (name, size) =
        left.trim().strip_prefix("int ").and_then(|left| left.split_once('[')).with_context(said)?;
    let size: usize = size.trim_end_matches(']').parse().with_context(said)?;
    let values =
        right.trim().strip_prefix('{').and_then(|right| right.strip_suffix("};")).with_context(said)?;
    let values: Vec<u64> =
        values.split(',').map(|value| value.trim().parse()).collect::<Result<_, _>>().with_context(said)?;
    ensure!(values.len() == size, "{name} has {} values, and not {size}", values.len());
    Ok((name.to_string(), values))
}

/// Loops that count, `x = a; while (x < b) { …; x = x + c; }`, one in another, around a call: a list of the arguments of the call.
fn loops(
    statements: &[&Statement],
    arrays: &[String],
    known: &[String],
    indent: &str,
    counted: &mut Vec<String>,
) -> Result<String> {
    let [Statement::Assign(Expr::Name(name), sign, start), Statement::While(test, body)] = statements else {
        bail!("this is no loop that counts: {statements:?}");
    };
    ensure!(sign == "=", "a loop begins with `{sign}`");
    counted.push(name.clone());
    let term = |term: &Expr| expression(term, arrays, known);
    let is_own = |own: &Expr| *own == Expr::Name(name.clone());
    let stop = match test {
        Expr::Binary(sign, own, stop) if sign == "<" && is_own(own) => stop,
        _ => bail!("the loop of {name} has another test"),
    };
    let (last, inside) = body.statements.split_last().context("a loop is empty")?;
    let step = match last {
        Statement::Assign(own, sign, Expr::Binary(plus, again, step))
            if is_own(own) && sign == "=" && plus == "+" && is_own(again) =>
        {
            step
        }
        _ => bail!("the loop of {name} does not end with a step"),
    };
    let head = format!(
        "(countedFrom {} {} {})",
        argument(&term(start)?),
        argument(&term(stop)?),
        argument(&term(step)?)
    );
    let known: Vec<String> = known.iter().cloned().chain([name.clone()]).collect();
    let inside: Vec<&Statement> = inside.iter().collect();
    Ok(match inside[..] {
        [Statement::Do(Expr::Call(called, given))] if **called == Expr::Name("visit".to_string()) => {
            let given: Vec<String> =
                given.iter().map(|given| expression(given, arrays, &known)).collect::<Result<_>>()?;
            format!("{indent}{head}.map fun {name} =>\n{indent}  ({})", given.join(", "))
        }
        _ => format!(
            "{indent}{head}.flatMap fun {name} =>\n{}",
            loops(&inside, arrays, &known, &format!("{indent}  "), counted)?
        ),
    })
}

fn argument(term: &str) -> String {
    lean::argument(term)
}

/// A number, a variable, an element of an array, a sum or a difference, or the least of two.
fn expression(term: &Expr, arrays: &[String], known: &[String]) -> Result<String> {
    let own = |term: &Expr| expression(term, arrays, known);
    Ok(match term {
        Expr::Number(number) => number.clone(),
        Expr::Name(name) if known.contains(name) => name.clone(),
        Expr::Index(array, i) => match &**array {
            Expr::Name(name) if arrays.contains(name) => format!("{name}[{}]!", own(i)?),
            _ => bail!("nobody knows what is taken an element of"),
        },
        Expr::Binary(sign, a, b) if sign == "+" || sign == "-" => format!("{} {sign} {}", own(a)?, own(b)?),
        Expr::Call(called, given) if **called == Expr::Name("min".to_string()) && given.len() == 2 => {
            format!("min {} {}", argument(&own(&given[0])?), argument(&own(&given[1])?))
        }
        _ => bail!("nobody knows what {term:?} is"),
    })
}

/// The module with the code for the check value of chunks (annex D) and its polynomial (§5.5).
pub fn crc(png: &mut Reading) -> Result<Module> {
    let about = "The check value of chunks: its polynomial (PNG 3 §5.5), and the code of annex D, which is informative.";
    let mut out = Module::new("Png.Crc", "PNG 3", about, &[]);
    let exponents = png.numbers::<13>("§5.5", &format!("{} + x + 1", vec!["x^{{n}}"; 13].join(" + ")))?;
    let powers: Vec<u64> = exponents.into_iter().chain([1, 0]).collect();
    ensure!(powers.windows(2).all(|two| two[0] > two[1]), "the polynomial is written in another order");
    let shown: Vec<String> = exponents.iter().map(|n| format!("x^{{{n}}}")).collect();
    let about = format!("The exponents of the CRC polynomial, \"{} + x + 1\" (§5.5).", shown.join(" + "));
    out.define("crcPolynomial", &about, "List Nat", &lean::numbers(&powers));
    png.leave_table(
        "§D",
        "| Operator | Description |",
        "it tells who does not know C what the signs of the code mean",
    )?;
    let code = Source::read(&png.passage("§D", "/* Table of CRCs", None)?)?;
    out.put(&code.lean(&[], |_| None)?);
    Ok(out)
}

/// The order of the transformations of a reference image (§4.4): what is in square brackets is optional, and `or` has two sides.
pub fn transformations(png: &mut Reading, out: &mut Module) -> Result<()> {
    let sentence = png.quote("§4.4", &["The transformations are applied in the following sequence"])?;
    let lines = png.next("§4.4", Form::Code)?.lines;
    // Every sequence that a part of a line allows.
    let sequences = |part: &str| -> Result<Vec<Vec<&'static str>>> {
        let mut found = vec![Vec::new()];
        let mut rest = part.trim();
        while !rest.is_empty() {
            let (name, after, is_optional) = match rest.strip_prefix('[') {
                Some(inside) => {
                    let (name, after) = inside.split_once(']').context("a bracket is open")?;
                    (name, after, true)
                }
                None => (rest, "", false),
            };
            let (_, lean, _) = TRANSFORMATIONS
                .iter()
                .find(|(own, ..)| *own == name)
                .with_context(|| format!("`{name}` is no transformation"))?;
            let with: Vec<_> =
                found.iter().map(|before: &Vec<_>| before.iter().copied().chain([*lean]).collect()).collect();
            found = if is_optional { with.into_iter().chain(found).collect() } else { with };
            rest = after.trim();
        }
        Ok(found)
    };
    let mut all: Vec<Vec<&str>> = vec![Vec::new()];
    for line in &lines {
        let own = match line.split_once(" or ") {
            Some((one, other)) => {
                let other = other
                    .trim()
                    .strip_prefix('(')
                    .and_then(|other| other.strip_suffix(')'))
                    .with_context(|| line.clone())?;
                [sequences(one)?, sequences(other)?].concat()
            }
            None => sequences(line)?,
        };
        all = all
            .iter()
            .flat_map(|before| own.iter().map(|after| [&before[..], &after[..]].concat()))
            .collect();
    }
    let names = lean::Names {
        name: "Transformation",
        about: "What is done to a reference image to make a PNG image of it (§4.4).".to_string(),
        values: TRANSFORMATIONS
            .iter()
            .map(|(says, name, section)| (name.to_string(), format!("{says} ({section}).")))
            .collect(),
    };
    out.put(&names.lean());
    let rows: Vec<String> = all
        .iter()
        .map(|own| format!("[{}]", own.iter().map(|name| format!(".{name}")).collect::<Vec<_>>().join(", ")))
        .collect();
    let about = format!("Every sequence of them that the text allows. {sentence} `{}`", lines.join("` `"));
    out.define(
        "transformations",
        &about,
        "List (List Transformation)",
        &format!("[\n    {}]", rows.join(",\n    ")),
    );
    Ok(())
}

/// The first bytes of an Exif profile, one line for each order of bytes: `49 49 2A 00 (ASCII "II", 16-bit little-endian integer 42)`.
pub fn exif(png: &mut Reading, out: &mut Module) -> Result<()> {
    for (order, name) in [("little", "eXIf.littleEndian"), ("big", "eXIf.bigEndian")] {
        if order == "big" {
            png.leave("§11.3.4.5.2", "or", reasons::INTRODUCES)?;
        }
        let line = png.next("§11.3.4.5.2", Form::Code)?.text();
        let (digits, says) = line.split_once(" (").with_context(|| format!("`{line}` has no parenthesis"))?;
        let bytes: [u8; 4] = hexadecimal(digits)?.try_into().ok().context("four bytes")?;
        let word = [bytes[2], bytes[3]];
        let value = if order == "little" { u16::from_le_bytes(word) } else { u16::from_be_bytes(word) };
        let letters = std::str::from_utf8(&bytes[..2])?;
        let expected = format!("ASCII \"{letters}\", 16-bit {order}-endian integer {value})");
        ensure!(says == expected, "`{line}` are not `{expected}`");
        let about =
            format!("How an Exif profile begins whose numbers are {order}-endian: `{line}` (§11.3.4.5.2).");
        out.define(name, &about, "ByteArray", &lean::bytes(&bytes));
    }
    Ok(())
}

/// The example of left bit replication (§12.4): a sample of 5 bits, and the same with 8.
pub fn replication(png: &mut Reading, out: &mut Module) -> Result<()> {
    let sentence = "Assume that {n}-bit samples are being scaled up to {n} bits. If the source sample value is {n} (in the range from {n}-{n}), \
                    then the original bits are:";
    let [from, to, value, least, most] = png.numbers::<5>("§12.4", sentence)?;
    ensure!(least == 0 && most == (1 << from) - 1, "the range is {least} to {most}");
    // The numbers of the bits, a line, and the bits, with a gap where others begin.
    let drawn = |value: u64, width: u64, gap: Option<u64>| -> Vec<String> {
        let line = |cell: &dyn Fn(u64) -> u64| -> String {
            let cells = (0..width).rev().map(|i| {
                let before = if i + 1 == width {
                    ""
                } else if gap == Some(i) {
                    "  "
                } else {
                    " "
                };
                format!("{before}{}", cell(i))
            });
            cells.collect()
        };
        let places = line(&|i| i);
        let dashes = "-".repeat(places.len());
        vec![places, dashes, line(&|i| value >> i & 1)]
    };
    let small = png.next("§12.4", Form::Code)?.lines;
    ensure!(small == drawn(value, from, None), "the bits of {value} are not {small:?}");
    let [again] = png.numbers::<1>("§12.4", "Left bit replication gives a value of {n}:")?;
    let large = png.next("§12.4", Form::Code)?.lines;
    ensure!((3..60).contains(&from) && to > from + 1 && to < 64, "{from} and {to} bits");
    let bar = |bits: u64| format!("|{}|", "=".repeat(2 * bits as usize - 3));
    let legend = [
        format!("{}  {}", bar(from), bar(to - from)),
        "    |      Leftmost Bits Repeated to Fill Open Bits".to_string(),
        "    |".to_string(),
        "Original Bits".to_string(),
    ];
    let expected: Vec<String> = drawn(again, to, Some(to - from - 1)).into_iter().chain(legend).collect();
    ensure!(large == expected, "the bits of {again} are not {large:?}");
    let about = "The example of left bit replication: how many bits a sample has, its value, how many it gets, and what it becomes (§12.4).";
    out.define(
        "replicationExample",
        about,
        "Nat × Nat × Nat × Nat",
        &format!("({from}, {value}, {to}, {again})"),
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR1, FR18: arrays are lists, loops that count are lists of what they visit, and code that does something else is refused.
    #[test]
    fn loops_are_lists() {
        assert_eq!(array("int a[2] = { 0, 4 };").unwrap(), ("a".to_string(), vec![0, 4]));
        for line in ["int a[2] = { 0 };", "int a = 1;", "long a[1] = { 0 };", "int a[1] = { x };"] {
            assert!(array(line).is_err(), "{line}");
        }
        let read = |code: &str| -> Result<String> {
            let source = Source::read_statements("void f(long n)", code)?;
            let [(Item::Function(function), _)] = &source.items[..] else { bail!("no function") };
            let statements: Vec<&Statement> = function.body.statements.iter().collect();
            loops(&statements, &["a".to_string()], &["n".to_string()], "", &mut Vec::new())
        };
        let inner = "y = 0; while (y < n) { visit(y, min(a[x], n - y)); y = y + 1; }";
        assert_eq!(
            read(&format!("x = a[0]; while (x < n) {{ {inner} x = x + a[1]; }}")).unwrap(),
            "(countedFrom a[0]! n a[1]!).flatMap fun x =>\n  (countedFrom 0 n 1).map fun y =>\n    (y, min a[x]! (n - y))"
        );
        for code in [
            // No loop, one that counts otherwise, one that does not end with its step, and names that nobody knows.
            "visit(n);",
            "x = 0; while (x <= n) { visit(x); x = x + 1; }",
            "x = 0; while (x < n) { visit(x); x = x * 2; }",
            "x = 0; while (x < n) { x = x + 1; visit(x); }",
            "x = 0; while (x < n) { visit(z); x = x + 1; }",
            "x = 0; while (x < n) { visit(b[x]); x = x + 1; }",
            "x = 0; while (x < n) { show(x); x = x + 1; }",
        ] {
            assert!(read(code).is_err(), "{code}");
        }
    }
}
