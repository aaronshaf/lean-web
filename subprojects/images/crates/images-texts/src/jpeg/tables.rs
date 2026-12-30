//! The tables of T.81 as Lean: the markers (table B.1), the probability estimates of the arithmetic coder (table D.3), and the zig-zag order (figure A.6).

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use super::boxes::{Sign, Term};
use super::flow::number;
use super::program::Said;
use crate::lean::{Module, comment, wrapped};
use crate::table::{Row, Table};

/// The next table of a section.
pub fn next(text: &mut Reading, section: &str) -> Result<Table> {
    Table::read(&text.next(section, Form::Notation)?).with_context(|| format!("the table in {section}"))
}

/// `X’5A1D’`
pub fn hexadecimal(text: &str) -> Result<u32> {
    let digits = text.strip_prefix("X’").and_then(|rest| rest.strip_suffix('’'));
    let digits = digits.with_context(|| format!("`{text}` is no hexadecimal number"))?;
    u32::from_str_radix(digits, 16).with_context(|| format!("`{text}` is no hexadecimal number"))
}

/// Markers that belong together, `X’FFC0’` with its symbol, or a range of them.
struct Marker {
    first: u8,
    last: u8,
    /// `SOF_0`, `RST_m`
    symbol: String,
    /// Whether nothing belongs to it (§B.1.1.3).
    is_alone: bool,
    /// Whether it begins a frame: the process of that, whether it has differences, and whether it is coded arithmetically.
    frame: Option<(&'static str, bool, bool)>,
}

/// Whether words are those that the list has a number for.
pub fn hold(said: &Said, place: &str, words: &str) -> Result<()> {
    let own = number(words);
    let known = said.remarks.get(place).with_context(|| format!("`words.txt` has no remark {place}"))?;
    ensure!(*known == own, "the words of {place} are others, with the number {own:08x}");
    Ok(())
}

/// What the row of a frame says of its process.
fn process(words: &str) -> Result<&'static str> {
    Ok(match words {
        "Baseline DCT" => "baseline",
        "Extended sequential DCT" | "Differential sequential DCT" => "sequential",
        "Progressive DCT" | "Differential progressive DCT" => "progressive",
        "Lossless (sequential)" | "Differential lossless (sequential)" => "lossless",
        _ => bail!("nobody knows the process `{words}`"),
    })
}

fn markers(text: &mut Reading, said: &Said) -> Result<Vec<Marker>> {
    let table = next(text, "§B.1.1.3")?;
    let titles = table.rows.first().map(|row| row.texts()).unwrap_or_default();
    ensure!(titles == ["Code Assignment", "Symbol", "Description"], "table B.1 has the titles {titles:?}");
    let mut found = Vec::new();
    let mut kind: Option<(bool, bool)> = None;
    let mut remarks = Vec::new();
    for row in &table.rows[1..] {
        if let [title] = &row.cells[..] {
            // What it is about, whether it has differences, and how it is coded.
            kind = match title.text.split(", ").collect::<Vec<_>>()[..] {
                [about, difference, coding] => {
                    remarks.push(about);
                    Some((
                        match difference {
                            "differential" => true,
                            "non-differential" => false,
                            _ => bail!("nobody knows whether `{difference}` has differences"),
                        },
                        match coding {
                            "Huffman coding" => false,
                            "arithmetic coding" => true,
                            _ => bail!("nobody knows how `{coding}` codes"),
                        },
                    ))
                }
                _ => {
                    remarks.push(&title.text);
                    None
                }
            };
            continue;
        }
        let [code, symbol, about] = row.texts()[..] else { bail!("a marker with {} cells", row.cells.len()) };
        let (first, last) = code.split_once(" through ").unwrap_or((code, code));
        let byte = |code: &str| -> Result<u8> {
            let code = hexadecimal(code)?;
            ensure!(code >> 8 == 0xFF, "{code:X} is no marker");
            Ok((code & 0xFF) as u8)
        };
        let is_alone = symbol.ends_with('*');
        let symbol = symbol.trim_end_matches('*').replace(['{', '}'], "");
        let frame = match kind.filter(|_| symbol.starts_with("SOF")) {
            Some((is_differential, is_arithmetic)) => {
                ensure!(
                    about.starts_with("Differential") == is_differential,
                    "`{symbol}` stands below another title"
                );
                Some((process(about)?, is_differential, is_arithmetic))
            }
            None => {
                remarks.push(about);
                None
            }
        };
        found.push(Marker { first: byte(first)?, last: byte(last)?, symbol, is_alone, frame });
    }
    hold(said, "B.1", &remarks.join(" "))?;
    let mut all: Vec<&Marker> = found.iter().collect();
    all.sort_by_key(|marker| marker.first);
    ensure!(
        all.windows(2).all(|two| u16::from(two[0].last) + 1 == u16::from(two[1].first)),
        "the markers leave a code out"
    );
    let is_all =
        all.first().is_some_and(|own| own.first == 1) && all.last().is_some_and(|own| own.last == 0xFE);
    ensure!(is_all, "the markers do not go from 01 to FE");
    Ok(found)
}

/// The markers, by their second byte.
fn marker_module(text: &mut Reading, said: &Said) -> Result<Module> {
    let about = "The markers of T.81 (table B.1), by their second byte: the first one is X'FF'.";
    let mut out = Module::new("Jpeg.Marker", "ITU-T T.81", about, &[]);
    let markers = markers(text, said)?;
    let name = |marker: &Marker| -> (String, bool) {
        let (name, index) = marker.symbol.split_once('_').unwrap_or((&marker.symbol, ""));
        let is_many = marker.last > marker.first;
        // `JPG` is one, and `JPG_n` are others.
        let is_alone = !is_many || !markers.iter().any(|other| other.symbol == name);
        let index = if is_many && is_alone { "" } else { index };
        (format!("{}{}", name.to_lowercase(), index.to_uppercase()), is_many)
    };
    let mut body = format!(
        "{}\ninductive Marker where\n",
        comment("A marker, by its symbol. Of several with one symbol there is the number, from 0.", 0)
    );
    for marker in &markers {
        let (name, is_many) = name(marker);
        // Of several the text names the number: `RST_m`.
        let index = marker.symbol.split_once('_').map_or("n", |(_, index)| index);
        let index = if is_many { format!(" ({} : Nat)", index.to_lowercase()) } else { String::new() };
        body += &format!("  | {name}{index}\n");
    }
    out.put(&(body + "deriving Repr, DecidableEq"));
    let mut arms = String::new();
    for marker in &markers {
        let (name, is_many) = name(marker);
        arms += &match is_many {
            true => format!(
                "  else if {} ≤ b ∧ b ≤ {} then some (.{name} (b.toNat - {}))\n",
                marker.first, marker.last, marker.first
            ),
            false => format!("  else if b = {} then some .{name}\n", marker.first),
        };
    }
    let arms = arms.replacen("  else if", "  if", 1);
    out.put(&format!(
        "/-- The marker with a second byte. None has 0 or X'FF' (§B.1.1.2). -/\ndef Marker.of? (b : UInt8) : Option Marker :=\n{arms}  else none"
    ));
    let bytes: Vec<String> = markers
        .iter()
        .map(|marker| match name(marker) {
            (name, true) => format!("  | .{name} n => {} + n.toUInt8\n", marker.first),
            (name, false) => format!("  | .{name} => {}\n", marker.first),
        })
        .collect();
    out.put(&format!(
        "/-- The second byte of a marker. -/\ndef Marker.byte : Marker → UInt8\n{}",
        bytes.concat().trim_end()
    ));
    let alone: Vec<String> = markers
        .iter()
        .filter(|marker| marker.is_alone)
        .map(|marker| {
            let (name, is_many) = name(marker);
            format!(".{name}{}", if is_many { " _" } else { "" })
        })
        .collect();
    out.put(&format!(
        "/-- Whether it stands alone: no parameters follow it (§B.1.1.3). -/\ndef Marker.isAlone : Marker → Bool\n  | {} => true\n  | _ => false",
        alone.join(" | ")
    ));
    let frames: Vec<String> = markers
        .iter()
        .filter_map(|marker| Some((name(marker).0, marker.frame?)))
        .map(|(name, (process, is_differential, is_arithmetic))| {
            format!(
                "  | .{name} => some {{ process := .{process}, isDifferential := {is_differential}, isArithmetic := {is_arithmetic} }}\n"
            )
        })
        .collect();
    out.put(
        "/-- How the samples of a frame become numbers to code. -/\ninductive Process where\n  /-- Blocks of 8 by 8 samples, one after the other, and no more than the simplest \
         decoder knows (annex F). -/\n  | baseline\n  /-- The same with samples of 12 bits and more tables. -/\n  | sequential\n  /-- Blocks whose coefficients come in several scans (annex G). \
         -/\n  | progressive\n  /-- Samples as differences to their neighbors (annex H). -/\n  | lossless\nderiving Repr, DecidableEq, Inhabited",
    );
    out.put(
        "/-- How a frame is coded. -/\nstructure Coding where\n  process : Process\n  /-- Whether it has differences to the frame before it (annex J). -/\n  \
         isDifferential : Bool\n  isArithmetic : Bool\nderiving Repr, DecidableEq, Inhabited",
    );
    out.put(&format!(
        "/-- What a marker says of the frame that it begins. -/\ndef Marker.coding? : Marker → Option Coding\n{}  | _ => none",
        frames.concat()
    ));
    Ok(out)
}

/// Why a drawing is left out whose letters are the names in it.
const FIGURE: &str = "it is a picture of what formulas say, and has nothing but their names";

/// The zig-zag order: for each place of a block, by rows, the number that it has in the sequence.
fn zigzag(text: &mut Reading) -> Result<Vec<usize>> {
    text.leave_table("§A.4", "FDCT", FIGURE)?;
    let table = next(text, "§A.4")?;
    let rows = table.rows()?;
    ensure!(
        rows.len() == 8 && rows.iter().all(|row| row.len() == 8),
        "figure A.6 has not 8 rows of 8 numbers"
    );
    let numbers: Vec<usize> = rows
        .concat()
        .iter()
        .map(|cell| cell.parse().with_context(|| format!("`{cell}` is no number")))
        .collect::<Result<_>>()?;
    let mut sorted = numbers.clone();
    sorted.sort_unstable();
    ensure!(sorted.iter().copied().eq(0..64), "figure A.6 has not every number from 0 to 63 once");
    Ok(numbers)
}

/// The lines of table D.3, which stand beside each other twice.
fn states(text: &mut Reading, said: &Said) -> Result<Vec<[u32; 4]>> {
    let table = next(text, "§D.1.5.1")?;
    let [first, second, rows @ ..] = &table.rows[..] else { bail!("table D.3 has no rows") };
    hold(said, "D.3", &[first.texts(), second.texts()].concat().join(" "))?;
    let mut found: Vec<(usize, [u32; 4])> = Vec::new();
    for row in rows {
        for own in row.texts().chunks(5) {
            if own.iter().all(|cell| cell.is_empty()) {
                continue;
            }
            let [index, qe, lps, mps, switch] = own else {
                bail!("a line of table D.3 has {} cells", own.len())
            };
            found.push((index.parse()?, [hexadecimal(qe)?, lps.parse()?, mps.parse()?, switch.parse()?]));
        }
    }
    found.sort_by_key(|(index, _)| *index);
    let count = u32::try_from(found.len())?;
    ensure!(found.iter().map(|(index, _)| *index).eq(0..found.len()), "table D.3 leaves an index out");
    let is_right =
        |[qe, lps, mps, switch]: &[u32; 4]| *qe < 0x8000 && *lps < count && *mps < count && *switch < 2;
    ensure!(found.iter().all(|(_, own)| is_right(own)), "a line of table D.3 leads nowhere");
    Ok(found.into_iter().map(|(_, own)| own).collect())
}

fn data_module(text: &mut Reading, said: &Said) -> Result<Module> {
    let about = "The numbers that T.81 gives in tables: the order of the coefficients of a block (figure A.6), and the probability estimates of the arithmetic coder (table D.3).";
    let mut out = Module::new("Jpeg.Tables", "ITU-T T.81", about, &[]);
    let order: Vec<String> = zigzag(text)?.iter().map(usize::to_string).collect();
    let rows: Vec<String> = order.chunks(8).map(|row| row.join(", ")).collect();
    out.define(
        "zigzag",
        "The place in the zig-zag sequence that each coefficient of a block has, row by row (figure A.6).",
        "Array Nat",
        &format!("#[\n  {}]", rows.join(",\n  ")),
    );
    out.put(
        "/-- A line of table D.3: the estimate, the lines behind it for each of the two symbols, and whether the more probable symbol changes. -/\nstructure State where\n  qe : Nat\n  \
         nextLps : Nat\n  nextMps : Nat\n  switchMps : Nat\nderiving Repr, DecidableEq, Inhabited",
    );
    let lines: Vec<String> = states(text, said)?
        .iter()
        .map(|[qe, lps, mps, switch]| format!("⟨0x{qe:04X}, {lps}, {mps}, {switch}⟩,"))
        .collect();
    let all = wrapped(lines.join(" ").trim_end_matches(','), 2);
    out.define("states", "The lines of table D.3, by their index.", "Array State", &format!("#[\n  {all}]"));
    Ok(out)
}

/// The tables with the context-indices, by their sections: what each is called here, and what it is about.
const MODELS: [(&str, &str, &str, &str); 4] = [
    ("§F.1.4.4.1.3", "F.4", "dcContexts", "a DC difference"),
    ("§F.1.4.4.2.2", "F.5", "acContexts", "the AC coefficients"),
    ("§G.2", "G.2", "refinedContexts", "the AC coefficients in a scan that adds a bit to them"),
    ("§H.1.2.3.2", "H.3", "losslessContexts", "a difference of the lossless process"),
];

/// The names that the charts use.
const CONTEXTS: [&str; 8] = ["SE", "S0", "SS", "SP", "SN", "SC", "X1", "X2"];

/// What a table says of a context-index: a term, or that its estimate is fixed.
type Contexts = BTreeMap<String, Option<Term>>;

/// The context-indices of a table. Between those that it has are others, for which it has dots: each X and each M is behind the one before it, and an M is
/// 14 behind its X, which is how the figures F.8, F.9, F.23 and F.24 count.
fn contexts(text: &mut Reading, section: &str) -> Result<Contexts> {
    let table = next(text, section)?;
    let titles = table.rows.first().map(|row| row.texts()).unwrap_or_default();
    let is_right = titles.len() == 3
        && titles[0] == "Context-index"
        && ["Value", "AC coding"].contains(&titles[1])
        && titles[2] == "Coding decision";
    ensure!(is_right, "a table of contexts has the titles {titles:?}");
    let mut found = Contexts::new();
    let mut decisions: BTreeMap<String, String> = BTreeMap::new();
    for row in &table.rows[1..] {
        let [names, value, decision] = row.texts()[..] else {
            bail!("a context with {} cells", row.cells.len())
        };
        if names == "." {
            ensure!(value == "." && decision == ".", "dots that stand for something");
            continue;
        }
        for name in names.split(',') {
            let term = if value == "Fixed estimate" { None } else { Some(Term::read(value)?) };
            ensure!(found.insert(name.to_string(), term).is_none(), "`{name}` stands there twice");
            decisions.insert(name.to_string(), decision.to_string());
        }
    }
    let number = |name: &str| name[1..].parse::<u32>().ok().filter(|n| *n > 0);
    // Where a name is, as so many places behind another one.
    let behind = |name: &str| match found.get(name) {
        Some(Some(Term::Two(a, Sign::Plus, b))) => match (&**a, &**b) {
            (Term::Name(from), Term::Number(count)) => Some((from.clone(), *count)),
            _ => None,
        },
        _ => None,
    };
    for (name, decision) in &decisions {
        let Some(n) = number(name).filter(|_| name.starts_with(['X', 'M'])) else {
            let known = DECISIONS.iter().find(|(own, _)| own == name).map_or(&[][..], |(_, known)| known);
            ensure!(known.contains(&decision.as_str()), "`{name}` is for `{decision}`");
            continue;
        };
        let bound = if n < 4 { (1 << n).to_string() } else { format!("2^{{{n}}}") };
        let expected = if name.starts_with('X') {
            format!("Sz < {bound}")
        } else {
            format!("Magnitude bits if Sz < {bound}")
        };
        ensure!(*decision == expected, "`{name}` is for `{decision}`");
        let from = if name.starts_with('X') {
            behind(name).filter(|(from, _)| from.starts_with('X'))
        } else {
            behind(name)
        };
        if let Some((from, count)) = from {
            let first = number(&from)
                .filter(|_| from.starts_with('X'))
                .with_context(|| format!("`{name}` is behind `{from}`"))?;
            let far = if name.starts_with('X') { n - first } else { 14 };
            ensure!(
                count == u64::from(far) && (name.starts_with('X') || first == n),
                "`{name}` is {count} behind `{from}`"
            );
        }
    }
    Ok(found)
}

/// A term with the names that a table defines put in for what they are, as Lean. The others are what somebody gives.
fn expanded(term: &Term, all: &Contexts, given: &mut Vec<String>) -> Result<String> {
    let own = |term: &Term, given: &mut Vec<String>| expanded(term, all, given);
    Ok(match term {
        Term::Name(name) => match all.get(name) {
            Some(Some(term)) => format!("({})", own(term, given)?),
            Some(None) => bail!("`{name}` has no index"),
            None => {
                if !given.contains(name) {
                    given.push(name.clone());
                }
                name.clone()
            }
        },
        // A function that the text names, of what it names.
        Term::Of(name, terms) => {
            let own: Vec<String> = terms.iter().map(|term| own(term, given)).collect::<Result<_>>()?;
            let function = format!("({name} :{} Int)", " Int →".repeat(own.len()));
            if !given.contains(&function) {
                given.push(function);
            }
            format!("{name} {}", own.join(" "))
        }
        Term::Number(number) => number.to_string(),
        Term::Inside(term) => format!("({})", own(term, given)?),
        Term::Two(a, Sign::Plus, b) => format!("{} + {}", own(a, given)?, own(b, given)?),
        Term::Two(a, Sign::Minus, b) => format!("{} - {}", own(a, given)?, own(b, given)?),
        Term::Two(a, Sign::Times, b) => format!("{} * {}", own(a, given)?, own(b, given)?),
        other => bail!("nobody knows what `{other}` is in a table"),
    })
}

fn context_module(text: &mut Reading) -> Result<Module> {
    let about = "The context-indices of the arithmetic coder, by the tables with the statistical models of T.81. The functions that they name are given to them. \
                 A context whose estimate is fixed has no index.";
    let mut out = Module::new("Jpeg.Contexts", "ITU-T T.81", about, &[]);
    out.put(&format!(
        "/-- What a decision is about, by the names in the figures. -/\ninductive Context where\n  | {}\nderiving Repr, DecidableEq, Inhabited",
        CONTEXTS.join(" | ")
    ));
    for (section, number, name, about) in MODELS {
        let all = contexts(text, section).with_context(|| format!("table {number}"))?;
        let mut given = Vec::new();
        let mut arms = String::new();
        for name in CONTEXTS {
            match all.get(name) {
                Some(Some(term)) => {
                    arms += &format!("\n  | .{name} => some ({})", expanded(term, &all, &mut given)?)
                }
                Some(None) => arms += &format!("\n  | .{name} => none"),
                None => {}
            }
        }
        let is_all = CONTEXTS.iter().all(|name| all.contains_key(*name));
        let rest = if is_all { "" } else { "\n  | _ => none" };
        out.put(&format!(
            "/-- Table {number}: the contexts of {about}. -/\ndef {name} {} : Context → Option Int{arms}{rest}",
            given
                .iter()
                .map(|one| if one.starts_with('(') { one.clone() } else { format!("({one} : Int)") })
                .collect::<Vec<_>>()
                .join(" ")
        ));
    }
    Ok(out)
}

/// How each of the names is described in the tables, but for the X and M, which have a pattern.
const DECISIONS: [(&str, &[&str]); 6] = [
    ("SE", &["K = EOB"]),
    ("S0", &["V = 0"]),
    ("SS", &["Sign of V", "Sign"]),
    ("SP", &["Sz < 1 if V > 0", "Sz < 1"]),
    ("SN", &["Sz < 1 if V < 0", "Sz < 1"]),
    ("SC", &["LSB ZZ(K) = 1"]),
];

/// The lines of the sheets of a table, which stand behind their titles.
fn sheets(text: &mut Reading, section: &str, count: usize, titles: &[&str]) -> Result<Vec<Row>> {
    let mut found = Vec::new();
    for _ in 0..count {
        let mut table = next(text, section)?;
        ensure!(table.rows[0].texts() == titles, "a sheet has the titles {:?}", table.rows[0].texts());
        found.extend(table.rows.drain(1..));
    }
    Ok(found)
}

/// The test sequence of the arithmetic coder (§K.4.1): tables K.7 and K.8, which have what the registers are before each decision.
fn sequence_module(text: &mut Reading, said: &Said) -> Result<Module> {
    let about = "The test sequence of T.81 for its arithmetic coder (§K.4.1): what the registers are before each decision, by the tables K.7 and K.8.";
    let mut out = Module::new("Jpeg.Sequence", "ITU-T T.81", about, &[]);
    let bytes = |beginning: &str, text: &mut Reading| -> Result<String> {
        let digits = text.paragraph("§K.4.1", beginning)?.lines.join(" ");
        let digits = digits.strip_prefix("X’").and_then(|rest| rest.strip_suffix('’'));
        let digits: String = digits.context("the bytes stand in no quotes")?.split(' ').collect();
        let all: Vec<&str> = (0..digits.len()).step_by(2).filter_map(|at| digits.get(at..at + 2)).collect();
        ensure!(
            digits.len() == 64 && all.iter().all(|byte| u8::from_str_radix(byte, 16).is_ok()),
            "`{digits}` are not 256 bits"
        );
        Ok(wrapped(&all.iter().map(|byte| format!("0x{byte},")).collect::<Vec<_>>().join(" "), 2)
            .trim_end_matches(',')
            .to_string())
    };
    let (decided, coded) = (bytes("X’00020051", text)?, bytes("X’655B5144", text)?);
    out.define(
        "sequence",
        "The decisions, the first one in the highest bit of the first byte.",
        "ByteArray",
        &format!("⟨#[\n  {decided}]⟩"),
    );
    out.define(
        "codedSequence",
        "What they are coded as, with a marker behind them.",
        "ByteArray",
        &format!("⟨#[\n  {coded}]⟩"),
    );
    let hexadecimal = ["Qe", "A", "C"].map(|name| format!("{name} (hexadecimal)"));
    let [qe, a, c] = hexadecimal.each_ref().map(String::as_str);
    let word = |digits: &str, count: usize| -> Result<String> {
        ensure!(
            digits.len() == count && digits.bytes().all(|b| b.is_ascii_hexdigit()),
            "`{digits}` are not {count} digits"
        );
        Ok(format!("0x{digits}"))
    };
    let number =
        |cell: &str| -> Result<u32> { cell.parse().with_context(|| format!("`{cell}` is no number")) };
    out.put(
        "/-- The registers before a decision, and that. -/\nstructure Step where\n  /-- The decision. -/\n  D : Nat\n  /-- The more probable symbol. -/\n  MPS : Nat\n  \
         /-- Whether the two parts of the interval change their places in this step. -/\n  isExchanged : Bool\n  Qe : Nat\n  A : Nat\n  C : Nat\n  CT : Nat\n\
         deriving Repr, DecidableEq, Inhabited",
    );
    let exchange = |cell: &str| match cell {
        "" => Ok(false),
        "CE" => Ok(true),
        _ => bail!("nobody knows what `{cell}` is"),
    };
    let mut lines = Vec::new();
    let rows = sheets(text, "§K.4.1", 7, &["EC", "D", "MPS", "CX", qe, a, c, "CT", "ST", "Bx", "B"])?;
    let (flush, rows) = rows.split_last().context("table K.7 has no rows")?;
    for (i, row) in rows.iter().enumerate() {
        let [event, d, mps, cx, qe, a, c, ct, st, changed, new] = row.texts()[..] else {
            bail!("a row of table K.7")
        };
        ensure!(number(event)? as usize == i + 1, "event {event} is not at its place");
        let own = format!(
            "⟨{}, {}, {}, {}, {}, {}, {}⟩",
            number(d)?,
            number(mps)?,
            exchange(cx)?,
            word(qe, 4)?,
            word(a, 4)?,
            word(c, 8)?,
            number(ct)?
        );
        lines.push(format!("({own}, {}, {}, {}),", number(st)?, written(changed)?, written(new)?));
    }
    ensure!(lines.len() == 256, "table K.7 has {} events", lines.len());
    out.define(
        "encoderSteps",
        "Table K.7: the registers of the encoder, how many bytes X'FF' are stacked (ST), what the last byte before became by a carry, and the bytes that the decision before \
         completed.",
        "Array (Step × Nat × List UInt8 × List UInt8)",
        &format!("#[\n  {}]", lines.join("\n  ").trim_end_matches(',')),
    );
    let [title, "", "", "", "", a, c, ct, st, "", new] = flush.texts()[..] else {
        bail!("the last row of table K.7")
    };
    ensure!(title == "Flush:", "the last row of table K.7 is `{title}`");
    out.define(
        "flush",
        "The last line of table K.7: A, C, CT and ST before the end, and the bytes that this writes.",
        "(Nat × Nat × Nat × Nat) × List UInt8",
        &format!("(({}, {}, {}, {}), {})", word(a, 4)?, word(c, 8)?, number(ct)?, number(st)?, written(new)?),
    );
    let [qe, a, c] = hexadecimal.each_ref().map(String::as_str);
    let rows = sheets(text, "§K.4.1", 7, &["EC", "D", "MPS", "CX", qe, a, c, "CT", "B"])?;
    let mut lines: Vec<String> = Vec::new();
    let mut is_marked = false;
    for row in &rows {
        // On its last sheet the table has no lines between the first columns.
        let words = row.texts().join(" ");
        let words: Vec<&str> = words.split_whitespace().collect();
        if words.first().is_some_and(|word| word.parse::<u32>().is_err()) {
            hold(said, "K.8", &words.join(" "))?;
            is_marked = true;
            continue;
        }
        let (own, new) = match words[..] {
            [event, d, mps, "CE", qe, a, c, ct, ref new @ ..] => ([event, d, mps, "CE", qe, a, c, ct], new),
            [event, d, mps, qe, a, c, ct, ref new @ ..] => ([event, d, mps, "", qe, a, c, ct], new),
            _ => bail!("a row of table K.8: {words:?}"),
        };
        let [event, d, mps, cx, qe, a, c, ct] = own;
        ensure!(number(event)? as usize == lines.len() + 1, "event {event} is not at its place");
        let own = format!(
            "⟨{}, {}, {}, {}, {}, {}, {}⟩",
            number(d)?,
            number(mps)?,
            exchange(cx)?,
            word(qe, 4)?,
            word(a, 4)?,
            word(c, 8)?,
            number(ct)?
        );
        // Where a marker is found, a zero is read.
        let new = if std::mem::take(&mut is_marked) { "[0]".to_string() } else { written(&new.join(" "))? };
        lines.push(format!("({own}, {new}),"));
    }
    ensure!(lines.len() == 256, "table K.8 has {} events", lines.len());
    out.define(
        "decoderSteps",
        "Table K.8: the registers of the decoder, and the bytes that were read since the decision before. Where a marker was found, that is a zero.",
        "Array (Step × List UInt8)",
        &format!("#[\n  {}]", lines.join("\n  ").trim_end_matches(',')),
    );
    Ok(out)
}

/// `F6 FFD9`: bytes.
fn written(cell: &str) -> Result<String> {
    let digits: String = cell.split_whitespace().collect();
    ensure!(digits.len() % 2 == 0 && digits.bytes().all(|b| b.is_ascii_hexdigit()), "`{cell}` are no bytes");
    let all: Vec<String> =
        (0..digits.len()).step_by(2).map(|at| format!("0x{}", &digits[at..at + 2])).collect();
    Ok(format!("[{}]", all.join(", ")))
}

/// The tables of Huffman codes that annex K gives as examples: their lists (§K.3.3), and what the codes are by the tables K.3 to K.6.
fn typical_module(text: &mut Reading) -> Result<Module> {
    let about = "Tables that annex K of T.81 gives as examples, which many files have: for the quantization (§K.1), and Huffman codes (§K.3) both as lists and with their codes.";
    let mut out = Module::new("Jpeg.Typical", "ITU-T T.81", about, &[]);
    for (name, about) in [("luminanceQuantization", "Table K.1"), ("chrominanceQuantization", "Table K.2")] {
        let table = next(text, "§K.1")?;
        let rows = table.rows()?;
        let is_number = |cell: &&str| cell.parse::<u8>().is_ok_and(|n| n > 0);
        ensure!(
            rows.len() == 8 && rows.iter().all(|row| row.len() == 8 && row.iter().all(is_number)),
            "{about} has not 8 rows of 8 numbers"
        );
        let rows: Vec<String> = rows.iter().map(|row| row.join(", ")).collect();
        out.define(
            name,
            &format!("{about}, row by row."),
            "Array Nat",
            &format!("#[\n  {}]", rows.join(",\n  ")),
        );
    }
    let numbers =
        |section: &str, beginning: &str, until: Option<&str>, text: &mut Reading| -> Result<Vec<u8>> {
            let digits = match until {
                Some(until) => text.passage(section, beginning, Some(until))?,
                None => text.paragraph(section, beginning)?.text(),
            };
            let digits = digits.trim().strip_prefix("X’").and_then(|rest| rest.strip_suffix('’'));
            let digits =
                digits.with_context(|| format!("what begins with {beginning} stands in no quotes"))?;
            digits
                .split_whitespace()
                .map(|byte| u8::from_str_radix(byte, 16).with_context(|| format!("`{byte}`")))
                .collect()
        };
    let dc: [(&str, &str, &str, &str); 2] = [
        ("luminanceDc", "X’00 01 05", "X’00 01 02", "K.3"),
        ("chrominanceDc", "X’00 03 01", "X’00 01 02", "K.4"),
    ];
    let ac: [(&str, &str, &str, &str); 2] = [
        ("luminanceAc", "X’00 02 01 03", "X’01 02 03", "K.5"),
        ("chrominanceAc", "X’00 02 01 02", "X’00 01 02", "K.6"),
    ];
    out.put(
        "/-- A table of Huffman codes, as files have it: how many there are of each length from 1 to 16, and what they stand for (§C.1). -/\nstructure Huffman where\n  BITS : \
         Array Nat\n  HUFFVAL : Array Nat\nderiving Repr, DecidableEq, Inhabited",
    );
    let mut codes = Vec::new();
    for (name, _, _, table) in dc {
        codes.push((
            name,
            table,
            code_words(sheets(text, "§K.3.1", 1, &["Category", "Code length", "Code word"])?, false)?,
        ));
    }
    for (name, _, _, table) in ac {
        codes.push((
            name,
            table,
            code_words(sheets(text, "§K.3.2", 4, &["Run/Size", "Code length", "Code word"])?, true)?,
        ));
    }
    for (i, (name, first, values, _)) in dc.into_iter().chain(ac).enumerate() {
        let (section, until) =
            if i < 2 { ("§K.3.3.1", None) } else { ("§K.3.3.2", [Some("For Table K.6"), Some("")][i - 2]) };
        let bits = numbers(section, first, None, text)?;
        let all = match until {
            Some("") => {
                let rest = text.passage(section, values, None)?;
                let digits = rest
                    .trim()
                    .strip_prefix("X’")
                    .and_then(|rest| rest.strip_suffix('’'))
                    .context("the values stand in no quotes")?;
                digits
                    .split_whitespace()
                    .map(|byte| Ok(u8::from_str_radix(byte, 16)?))
                    .collect::<Result<Vec<u8>>>()?
            }
            until => numbers(section, values, until, text)?,
        };
        let count: usize = bits.iter().map(|n| usize::from(*n)).sum();
        ensure!(
            bits.len() == 16 && all.len() == count,
            "`{name}` has {} lengths and {} values, and not {count}",
            bits.len(),
            all.len()
        );
        let list = |all: &[u8]| wrapped(&all.iter().map(u8::to_string).collect::<Vec<_>>().join(", "), 4);
        let (name, table, words) =
            &codes[codes.iter().position(|(own, ..)| *own == name).context("no codes")?];
        out.define(
            name,
            &format!("The table whose codes are those of table {table} ({section})."),
            "Huffman",
            &format!("{{\n  BITS := #[{}]\n  HUFFVAL := #[\n    {}] }}", list(&bits), list(&all)),
        );
        out.define(
            &format!("{name}Codes"),
            &format!("Table {table}: what a code stands for, its length, and the code."),
            "Array (Nat × Nat × Nat)",
            &format!("#[\n  {}]", wrapped(&words.join(", "), 2)),
        );
    }
    Ok(out)
}

/// The codes of a table: by a category, or by a run of zeros and the category of the number behind it, which make one byte (§F.1.2.2.1).
fn code_words(rows: Vec<Row>, has_runs: bool) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for row in rows {
        let [symbol, length, word] = row.texts()[..] else { bail!("a code with {} cells", row.cells.len()) };
        let symbol = match symbol {
            "0/0 (EOB)" => "0/0",
            "F/0 (ZRL)" => "F/0",
            other => other,
        };
        let digit =
            |digit: &str| u32::from_str_radix(digit, 16).with_context(|| format!("`{symbol}` is no symbol"));
        let symbol = match (symbol.split_once('/'), has_runs) {
            (Some((run, size)), true) => digit(run)? * 16 + digit(size)?,
            (None, false) => symbol.parse()?,
            _ => bail!("`{symbol}` is no symbol"),
        };
        ensure!(length.parse() == Ok(word.len()), "`{word}` has not {length} bits");
        found.push(format!("({symbol}, {length}, 0b{})", u32::from_str_radix(word, 2).map(|_| word)?));
    }
    Ok(found)
}

/// The categories of numbers, by the tables that have them: each with a number of bits, and with the numbers from a first to a last one.
const CATEGORIES: [(&str, &str, &str); 6] = [
    ("§F.1.2.1.2", "F.1", "DIFF values"),
    ("§F.1.2.2.1", "F.2", "AC coefficients"),
    ("§F.1.5.1", "F.6", "Difference values"),
    ("§F.1.5.2", "F.7", "AC coefficients"),
    ("§H.1.2.2", "H.2", "Difference values"),
    ("§J.1.4", "J.2", "AC coefficients"),
];

fn categories(text: &mut Reading, section: &str, title: &str) -> Result<Vec<String>> {
    let table = next(text, section)?;
    ensure!(table.rows[0].texts() == ["SSSS", title], "the titles are {:?}", table.rows[0].texts());
    let number = |own: &str| -> Result<i64> {
        let digits = own.trim().replace(' ', "").replace('–', "-");
        digits.parse().with_context(|| format!("`{own}` is no number"))
    };
    let mut found = Vec::new();
    for row in &table.rows[1..] {
        let [category, values] = row.texts()[..] else { bail!("a category with {} cells", row.cells.len()) };
        for part in values.split(',') {
            let (first, last) = part.split_once("..").unwrap_or((part, part));
            found.push(format!("({}, {}, {})", category.parse::<u32>()?, number(first)?, number(last)?));
        }
    }
    Ok(found)
}

fn category_module(text: &mut Reading) -> Result<Module> {
    let about = "The categories of numbers in T.81: how many bits it takes to say which one of a category it is. Each table has the categories that a process adds.";
    let mut out = Module::new("Jpeg.Categories", "ITU-T T.81", about, &[]);
    let mut all = Vec::new();
    for (section, table, title) in CATEGORIES {
        let own = categories(text, section, title).with_context(|| format!("table {table}"))?;
        all.push(format!("  -- Table {table} ({section})\n  {}", wrapped(&own.join(", "), 2)));
    }
    // A line that ends with a comma goes on, and the next one begins with a comment.
    out.define(
        "categories",
        "A category with the first and the last one of its numbers.",
        "Array (Nat × Int × Int)",
        &format!("#[\n{}]", all.join(",\n")),
    );
    Ok(out)
}

/// A number as the tables have it, `1 024`.
fn plain(text: &str) -> Result<i64> {
    let digits = text.trim().replace(' ', "").replace('–', "-");
    digits.parse().with_context(|| format!("`{text}` is no number"))
}

/// Tables that say of a name in words what it is for: the names, which have to be those of charts or markers, and the words by their number.
const LISTS: [(&str, &str, [&str; 2]); 3] = [
    ("§D.1", "D.1", ["Procedure", "Purpose"]),
    ("§D.2", "D.4", ["Procedure", "Purpose"]),
    ("§E.2.1", "E.1", ["Marker", "Purpose"]),
];

fn named(text: &mut Reading, said: &Said) -> Result<Vec<(String, Vec<String>)>> {
    let mut found = Vec::new();
    for (section, table, titles) in LISTS {
        let own = next(text, section)?;
        ensure!(own.rows[0].texts() == titles, "table {table} has the titles {:?}", own.rows[0].texts());
        let rows: Vec<Vec<&str>> = own.rows[1..].iter().map(Row::texts).collect();
        ensure!(rows.iter().all(|row| row.len() == 2), "table {table} has rows of another form");
        hold(said, table, &rows.concat().join(" "))?;
        found.push((table.to_string(), rows.iter().map(|row| row[0].to_string()).collect()));
    }
    Ok(found)
}

/// The tables with numbers for the coding of differences and runs, the predictors, and the processes of the hierarchical mode.
fn coding_module(
    text: &mut Reading,
    said: &Said,
    charts: &[String],
    between: &BTreeMap<&str, Table>,
) -> Result<Module> {
    let about = "Tables of T.81 about how numbers are coded: the bounds of magnitudes (table F.3), runs of blocks (table G.1), the predictors of the lossless process (table H.1) and its \
                 conditioning (figure H.2), and the processes of the hierarchical mode (table J.1).";
    let mut out = Module::new("Jpeg.Coding", "ITU-T T.81", about, &["Images.Gen.Jpeg.Marker"]);
    for (table, names) in named(text, said)? {
        if table == "E.1" {
            // `APP_n` is one of many.
            let own: Vec<String> = names
                .iter()
                .map(|name| match name.split_once('_') {
                    Some((name, _)) => format!(".{} _", name.to_lowercase()),
                    None => format!(".{}", name.to_lowercase()),
                })
                .collect();
            out.put(&format!(
                "/-- The markers that can stand before a header, whose segments are interpreted (table E.1). -/\ndef Marker.isInterpreted : Marker → Bool\n  | {} => true\n  | _ => false",
                own.join(" | ")
            ));
        } else {
            let unknown: Vec<&String> = names.iter().filter(|name| !charts.contains(name)).collect();
            ensure!(unknown.is_empty(), "table {table} has procedures without a chart: {unknown:?}");
        }
    }
    // Table F.3: up to which bound a magnitude is of a size, and how many bits there are below its highest one.
    let table = between.get("F.8").context("no table F.3")?;
    let [first, second, rows @ ..] = &table.rows[..] else { bail!("table F.3 has no rows") };
    hold(said, "F.3", &[first.texts(), second.texts()].concat().join(" "))?;
    let mut lines = Vec::new();
    for row in rows {
        let [bound, range, bits] = row.texts()[..] else { bail!("a row of table F.3") };
        let (least, most) = match range.split_once(",...,").or_else(|| range.split_once(',')) {
            Some((least, most)) => (plain(least)?, plain(most)?),
            None => (plain(range)?, plain(range)?),
        };
        lines.push(format!("({}, {least}, {most}, {})", plain(bound)?, plain(bits)?));
    }
    out.define(
        "magnitudes",
        "Table F.3: the bound M, the least and the largest Sz below it that is not below half of it, and how many bits follow the highest one.",
        "Array (Nat × Nat × Nat × Nat)",
        &format!("#[\\n  {}]", wrapped(&lines.join(", "), 2)).replace("\\n", "\n"),
    );
    let table = between.get("G.3").context("no table G.1")?;
    ensure!(
        table.rows[0].texts() == ["EOBn code", "Run length"],
        "table G.1 has the titles {:?}",
        table.rows[0].texts()
    );
    let mut lines = Vec::new();
    for row in &table.rows[1..] {
        let [code, runs] = row.texts()[..] else { bail!("a row of table G.1") };
        let n: u32 = code.strip_prefix("EOB").context("no code of a run")?.parse()?;
        let (least, most) = runs.split_once("..").or_else(|| runs.split_once(',')).unwrap_or((runs, runs));
        lines.push(format!("({n}, {}, {})", plain(least)?, plain(most)?));
    }
    out.define(
        "runs",
        "Table G.1: a code for runs of blocks that have no more coefficients, with the shortest and the longest run.",
        "Array (Nat × Nat × Nat)",
        &format!("#[\n  {}]", wrapped(&lines.join(", "), 2)),
    );
    out.put(&predictors(text, said)?);
    // Figure H.2: how large the differences above and to the left were, by the five classes of §H.1.2.3.1.
    let (first, second) =
        (text.next("§H.1.2.3.1", Form::Notation)?, text.next("§H.1.2.3.1", Form::Notation)?);
    let (table, around) = (Table::read(&second)?, first.lines);
    // The names of the rows and columns stand around it, in the order of the classes, line by line.
    hold(said, "H.2", &around.join(" | "))?;
    let numbers = table.rows()?;
    let is_right = numbers.len() == 5
        && numbers.iter().all(|row| row.len() == 5 && row.iter().all(|cell| cell.parse::<u32>().is_ok()));
    ensure!(is_right, "figure H.2 has the numbers {numbers:?}");
    let rows: Vec<String> = numbers.iter().map(|row| format!("#[{}]", row.join(", "))).collect();
    out.define(
        "losslessConditioning",
        "Figure H.2: the first context for the class of the difference to the left (the row) and that of the one above. The classes are 0, then small ones above and below 0, then large ones.",
        "Array (Array Nat)",
        &format!("#[\n  {}]", rows.join(",\n  ")),
    );
    // Table J.1.
    let table = next(text, "§J")?;
    ensure!(
        table.rows[0].texts() == ["Process", "Non-differential frame specification", ""],
        "table J.1 has the titles {:?}",
        table.rows[0].texts()
    );
    let mut lines = Vec::new();
    for (i, row) in table.rows[1..].iter().enumerate() {
        let [number, says, place] = row.texts()[..] else { bail!("a row of table J.1") };
        ensure!(number.parse() == Ok(i + 1), "table J.1 leaves a number out");
        let [kind, coding, bits] = says.split(", ").collect::<Vec<_>>()[..] else {
            bail!("`{says}` is no process")
        };
        let kind = match kind {
            "Extended sequential DCT" => ".sequential, none",
            "Spectral selection only" => ".progressive, some false",
            "Full progression" => ".progressive, some true",
            "Lossless" => ".lossless, none",
            _ => bail!("nobody knows the process `{kind}`"),
        };
        let is_arithmetic = match coding {
            "Huffman" => false,
            "arithmetic" => true,
            _ => bail!("nobody knows how `{coding}` codes"),
        };
        let bits = match bits {
            "8-bit" => "8, 8",
            "12-bit" => "12, 12",
            "2 through 16 bits" => "2, 16",
            _ => bail!("nobody knows how many `{bits}` are"),
        };
        let (annex, process) = place
            .strip_prefix("Annex ")
            .and_then(|rest| rest.split_once(", process "))
            .with_context(|| format!("`{place}` is no process"))?;
        let _: u32 = process.parse()?;
        lines.push(format!("({kind}, {is_arithmetic}, {bits}, \"{annex}.{process}\"),"));
    }
    out.define(
        "hierarchicalProcesses",
        "Table J.1: the processes of the hierarchical mode, by the frames that have no differences: the process, for a progressive one whether it has successive approximation, whether it is coded \
         arithmetically, the least and the most bits of a sample, and the number of the process in its annex.",
        "Array (Process × Option Bool × Bool × Nat × Nat × String)",
        &format!("#[\n  {}]", lines.join("\n  ").trim_end_matches(',')),
    );
    Ok(out)
}

/// The predictors of table H.1 as Lean. A quotient by 2 is a shift to the right (the note of the table), and that of a sum that is not below 0 is the same.
fn predictors(text: &mut Reading, said: &Said) -> Result<String> {
    text.leave_table(
        "§H.1.2.1",
        "x",
        "it is a picture of where the neighbors of a sample are, and the sentence behind it says that",
    )?;
    let table = next(text, "§H.1.2.1")?;
    let [titles, none, rows @ ..] = &table.rows[..] else { bail!("table H.1 has no rows") };
    let mut words = [titles.texts(), none.texts()].concat();
    let mut arms = String::new();
    for row in rows {
        let [value, prediction] = row.texts()[..] else {
            words.extend(row.texts());
            continue;
        };
        let formula =
            prediction.strip_prefix("Px = ").with_context(|| format!("`{prediction}` is no prediction"))?;
        let formula = formula.strip_suffix("^{a)}").unwrap_or(formula);
        // `Ra + ((Rb – Rc)/2)`: what stands before `/2` is one term in parentheses.
        let lean = match formula.split_once(")/2") {
            None => term(&Term::read(formula)?)?,
            Some((before, after)) => {
                let (left, inside) = before.rsplit_once('(').context("a quotient of nothing")?;
                let half = format!("({}) / 2", term(&Term::read(inside)?)?);
                match (left, after) {
                    ("", "") => half,
                    (left, ")") => {
                        let left = left
                            .strip_suffix(" + (")
                            .with_context(|| format!("`{formula}` has something else before its quotient"))?;
                        format!("{} + ({half})", term(&Term::read(left)?)?)
                    }
                    _ => bail!("`{formula}` is no prediction that anybody knows"),
                }
            }
        };
        arms += &format!("\n  | {value} => some ({lean})");
    }
    hold(said, "H.1", &format!("{} {}", words.join(" "), table.rows.len()))?;
    Ok(format!(
        "/-- Table H.1: the prediction by the samples to the left (Ra), above (Rb), and above to the left (Rc), for each value of the selection but 0, which has none. -/\n\
         def prediction (selection : Nat) (Ra Rb Rc : Int) : Option Int := match selection with{arms}\n  | _ => none"
    ))
}

/// A sum of names.
fn term(own: &Term) -> Result<String> {
    Ok(match own {
        Term::Name(name) => name.clone(),
        Term::Two(a, Sign::Plus, b) => format!("{} + {}", term(a)?, term(b)?),
        Term::Two(a, Sign::Minus, b) => format!("{} - {}", term(a)?, term(b)?),
        other => bail!("nobody knows what `{other}` is in a prediction"),
    })
}

pub fn modules(
    text: &mut Reading,
    said: &Said,
    charts: &[String],
    between: &BTreeMap<&str, Table>,
) -> Result<Vec<Module>> {
    Ok(vec![
        marker_module(text, said)?,
        data_module(text, said)?,
        context_module(text)?,
        category_module(text)?,
        coding_module(text, said, charts, between)?,
        typical_module(text)?,
        sequence_module(text, said)?,
    ])
}

#[cfg(test)]
mod tests {
    use rfc_text::pages::Paragraph;

    use super::*;

    /// A text that has these rows as a table, each with its cells and the columns of the last one.
    fn reading(section: &str, rows: &[(&[&str], usize)]) -> Reading {
        let row = |(cells, last): &(&[&str], usize)| {
            let mut row = Row::of(false, cells);
            row.cells.last_mut().unwrap().columns = *last;
            row
        };
        let lines = Table { rows: rows.iter().map(row).collect() }.print();
        let text = rfc_text::Rfc {
            sections: vec![rfc_text::Section {
                name: section.trim_start_matches('§').to_string(),
                number: None,
                title: String::new(),
                line: 1,
                paragraphs: vec![Paragraph { lines, form: Some(Form::Notation) }],
                has_sections: false,
            }],
            missing: Vec::new(),
            renamed: Vec::new(),
            front: Vec::new(),
        };
        Reading::of_sections(text, &[]).unwrap()
    }

    const TITLES: &[&str] = &["Context-index", "Value", "Coding decision"];

    fn contexts_of(rows: &[&[&str]]) -> Result<Contexts> {
        let all: Vec<(&[&str], usize)> = [TITLES].iter().chain(rows).map(|cells| (*cells, 1)).collect();
        contexts(&mut reading("§A", &all), "§A")
    }

    /// spec 066 FR3, FR18: a context is what the table says of it, with the names in it put in. Those that dots stand for go on as the others do.
    #[test]
    fn contexts_are_those_of_the_table() {
        let rows: &[&[&str]] = &[
            &["S0", "Of(K,L)", "V = 0"],
            &["SN,SP", "S0 + 1", "Sz < 1"],
            &["SS", "Fixed estimate", "Sign of V"],
            &["X1", "2 × (K – 1)", "Sz < 2"],
            &["X2", "X1 + 1", "Sz < 4"],
            &[".", ".", "."],
            &["X5", "X1 + 4", "Sz < 2^{5}"],
            &["M2", "X2 + 14", "Magnitude bits if Sz < 4"],
        ];
        let all = contexts_of(rows).unwrap();
        let shown = |name: &str| {
            let mut given = Vec::new();
            let term = all[name].as_ref().map(|term| expanded(term, &all, &mut given).unwrap());
            (term, given.join(" "))
        };
        assert_eq!(shown("SP"), (Some("(Of K L) + 1".to_string()), "K L (Of : Int → Int → Int)".to_string()));
        assert_eq!(shown("X2"), (Some("(2 * (K - 1)) + 1".to_string()), "K".to_string()));
        assert_eq!(shown("SS"), (None, String::new()));
        for (place, row, why) in [
            (0, ["S0", "Of(K,L)", "V = 1"], "`S0` is for `V = 1`"),
            (1, ["S0", "S0 + 1", "V = 0"], "`S0` stands there twice"),
            (4, ["X2", "X1 + 2", "Sz < 4"], "`X2` is 2 behind `X1`"),
            (4, ["X2", "X1 + 1", "Sz < 8"], "`X2` is for `Sz < 8`"),
            (5, [".", ".", "V"], "dots that stand for something"),
            (7, ["M2", "X2 + 13", "Magnitude bits if Sz < 4"], "`M2` is 13 behind `X2`"),
        ] {
            let mut others = rows.to_vec();
            others[place] = &row;
            assert_eq!(format!("{:#}", contexts_of(&others).unwrap_err()), why);
        }
    }

    /// spec 066 FR3, FR18: the codes from 01 to FE are markers, all of them, with what the titles above them say of frames.
    #[test]
    fn markers_are_all_codes() {
        let said = Said::read(&format!("remark B.1 {:08x}", number("Frames Others Begins it"))).unwrap();
        let rows: Vec<(&[&str], usize)> = vec![
            (&["Code Assignment", "Symbol", "Description"], 1),
            (&["Frames, non-differential, Huffman coding"], 3),
            (&["X’FFC0’", "SOF_0", "Baseline DCT"], 1),
            (&["Others"], 3),
            (&["X’FF01’ through X’FFBF’", "RST_m*", "Begins"], 1),
            (&["X’FFC1’ through X’FFFE’", "APP_n", "it"], 1),
        ];
        let read = |rows: &[(&[&str], usize)]| markers(&mut reading("§B.1.1.3", rows), &said);
        let found = read(&rows).unwrap();
        let first = &found[0];
        assert_eq!(
            (first.first, &first.symbol[..], first.is_alone, first.frame),
            (0xC0, "SOF_0", false, Some(("baseline", false, false)))
        );
        assert_eq!((found[1].first, found[1].last, found[1].is_alone), (1, 0xBF, true));
        for (place, row, why) in [
            (4, ["X’FF01’ through X’FFBE’", "RST_m*", "Begins"], "the markers leave a code out"),
            (4, ["X’FF02’ through X’FFBF’", "RST_m*", "Begins"], "the markers do not go from 01 to FE"),
            (4, ["X’FE01’ through X’FFBF’", "RST_m*", "Begins"], "FE01 is no marker"),
            (4, ["X’FF01’ through X’FFBF’", "RST_m*", "Ends"], "the words of B.1 are others"),
            (2, ["X’FFC0’", "SOF_0", "Differential sequential DCT"], "`SOF_0` stands below another title"),
        ] {
            let mut others = rows.clone();
            others[place] = (&row, 1);
            let told = format!("{:#}", read(&others).err().unwrap());
            assert!(told.contains(why), "{told}");
        }
    }

    /// spec 066 FR3, FR18: a row of a table of codes has as many bits as it says, and its symbol is a byte of a run and a category.
    #[test]
    fn codes_have_their_length() {
        let rows = |cells: [&str; 3]| vec![Row::of(false, &cells)];
        assert_eq!(code_words(rows(["A/3", "4", "0110"]), true).unwrap(), ["(163, 4, 0b0110)"]);
        assert_eq!(code_words(rows(["0/0 (EOB)", "2", "00"]), true).unwrap(), ["(0, 2, 0b00)"]);
        assert_eq!(code_words(rows(["11", "2", "10"]), false).unwrap(), ["(11, 2, 0b10)"]);
        for (cells, has_runs) in [
            (["A/3", "5", "0110"], true),
            (["A3", "4", "0110"], true),
            (["A/3", "4", "0110"], false),
            (["1", "2", "12"], false),
        ] {
            assert!(code_words(rows(cells), has_runs).is_err(), "{cells:?}");
        }
        assert_eq!(written("F6 FFD9").unwrap(), "[0xF6, 0xFF, 0xD9]");
        assert!(written("F").is_err() && written("GG").is_err());
        assert_eq!(hexadecimal("X’5A1D’").unwrap(), 0x5A1D);
        assert!(hexadecimal("5A1D").is_err() && hexadecimal("X’’").is_err());
    }
}
