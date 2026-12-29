//! RFC 1951, for what it says formally (spec 062 FR1, FR8): the header of a block (§3.2.3), the lengths and distances (§3.2.5), the
//! fixed codes (§3.2.6), what describes dynamic ones (§3.2.7), and the two steps in C that give the codes from their lengths
//! (§3.2.2). Its examples are for the tests.

use anyhow::{Context as _, Result, ensure};
use rfc_text::c::Source;
use rfc_text::pages::Paragraph;
use rfc_text::phrases::{number, numbers};
use rfc_text::reading::Reading;
use rfc_text::tables::Columns;

use crate::lean::{Module, bits, field, list, tuples};
use crate::ranges::{conventions, ranges, rows_with_codes};

/// The names of the block types here, and what the text says of each.
const BLOCK_TYPES: [(&str, &str); 4] = [
    ("stored", "no compression"),
    ("fixed", "compressed with fixed Huffman codes"),
    ("dynamic", "compressed with dynamic Huffman codes"),
    ("reserved", "reserved (error)"),
];

/// The Lean files, by their names in the directory.
pub fn files(text: &str) -> Result<Vec<(String, String)>> {
    let mut rfc = Reading::new(text);
    let about =
        "The header of a block, the tables, and the fixed codes of DEFLATE (RFC 1951 §3.2.3 to §3.2.7).";
    let mut tables = Module::new("Deflate", "Tables", "1951", about).import("Compression.Fields");
    block_header(&mut rfc, &mut tables)?;
    lengths_and_distances(&mut rfc, &mut tables)?;
    dynamic_codes(&mut rfc, &mut tables)?;
    let mut codes =
        Module::new("Deflate", "Codes", "1951", "The codes from their lengths (RFC 1951 §3.2.2).");
    codes.put(&steps(&mut rfc, "3.2.2")?.lean(&[], |name| {
        Some(match name {
            "step2" => "Step 2: \"Find the numerical value of the smallest code for each code length\".".to_string(),
            _ => "Step 3: \"Assign numerical values to all codes, using consecutive values for all codes of the same length with \
                  the base values determined at step 2.\""
                .to_string(),
        })
    })?);
    let mut examples =
        Module::new("Deflate", "Examples", "1951", "The examples of RFC 1951 (§3.1, §3.2.1, §3.2.2).");
    examples = examples.within("Examples");
    let stored = conventions(&mut rfc, "3.1", true)?;
    examples.define(
        "stored",
        "Two bytes, and the number that they are stored for (§3.1).",
        "List UInt8 × Nat",
        stored,
    );
    examples_of_codes(&mut rfc, "3.2.1", "3.2.2")?.put(&mut examples, "3.2.1", "3.2.2");
    repeated_lengths(&mut rfc, "3.2.7", " + {n})")?.put(&mut examples, "3.2.7");
    // Erratum 7764, reported, has "bits 0111".
    let values = rfc.says("3.2.5", "most-significant bit first, e.g., bits {w} represent the value {n}.")?;
    examples.define(
        "extraBits",
        "\"bits 1110 represent the value 14\" (§3.2.5): the first bit is the most-significant one here, and by erratum 7764 it is the \
         least-significant one, so that they are 7.",
        "List Nat × Nat",
        format!("({}, {})", bits(&values[0])?, number(&values[1])?),
    );
    rfc.leave(
        "4",
        "While it is the intent",
        "how a compressor may work: \"not part of the definition of the specification per se\"",
    )?;
    rfc.end()?;
    Ok(vec![tables.file(), codes.file(), examples.file()])
}

fn block_header(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let [count] = rfc.numbers::<1>("3.2.3", "begins with {n} header bits containing the following data:")?;
    // The bits as they come: "first bit BFINAL", "next 2 bits BTYPE".
    rfc.says("3.2.3", "first bit BFINAL")?;
    let [types] = rfc.numbers::<1>("3.2.3", "next {n} bits BTYPE")?;
    rfc.paragraph("3.2.3", "first bit       BFINAL")?;
    ensure!(count == 1 + types, "{count} bits are not 1 and {types}");
    out.define("headerBits", "How many bits the header of a block has (§3.2.3).", "Nat", count);
    out.define(
        "BFINAL",
        "\"BFINAL is set if and only if this is the last block of the data set\" (§3.2.3).",
        "Field",
        field(0, 0),
    );
    out.define(
        "BTYPE",
        "\"BTYPE specifies how the data are compressed\" (§3.2.3).",
        "Field",
        field(1, types),
    );
    let mut names = Vec::new();
    for (i, (name, says)) in BLOCK_TYPES.iter().enumerate() {
        let value = &rfc.says("3.2.3", &format!("{{w}} - {says}"))?[0];
        ensure!(*value == format!("{i:02b}"), "`{says}` is {value}");
        names.push(((*name).to_string(), format!("\"{value} - {says}\"")));
    }
    out.enumerate("BlockType", "What BTYPE says (§3.2.3).", &names);
    let bytes = rfc.bytes("3.2.4", &["LEN", "NLEN", "... LEN bytes of literal data..."])?;
    ensure!(
        bytes.place("LEN")? == (0, 2) && bytes.place("NLEN")? == (2, 2),
        "LEN and NLEN have not two bytes each"
    );
    out.define(
        "LEN",
        "\"LEN is the number of data bytes in the block\", after the header (§3.2.4).",
        "Field",
        field(0, 15),
    );
    out.define("NLEN", "\"NLEN is the one's complement of LEN\" (§3.2.4).", "Field", field(16, 31));
    Ok(())
}

fn lengths_and_distances(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let of = |last: [&'static str; 3]| {
        last.into_iter().flat_map(|last| ["Code", "Extra Bits", last]).collect::<Vec<_>>()
    };
    // The row of code 284 ends at 257, though five extra bits reach to 258, which code 285 stands for too.
    let lengths = rfc.columns_with_gaps("3.2.5", &of(["Length(s)", "Lengths", "Length(s)"]))?;
    let [first, last] = rfc.numbers::<2>("3.2.5", "values {n}..{n} represent length codes")?;
    let lengths = ranges(&lengths, first, 3, Some(284)).context("the lengths")?;
    ensure!(first + lengths.len() as u64 == last + 1, "the last length code is not {last}");
    let [end] = rfc.numbers::<1>("3.2.5", "the value {n} indicates end-of-block")?;
    let distances = ranges(&rfc.columns_with_gaps("3.2.5", &of(["Dist", "Dist", "Distance"]))?, 0, 1, None)
        .context("the distances")?;
    out.define("endOfBlock", "The literal/length value that ends a block (§3.2.5).", "Nat", end);
    out.define("firstLength", "The first literal/length value that is a length code (§3.2.5).", "Nat", first);
    let about = "The first length and the number of extra bits of each length code (§3.2.5).";
    out.define("lengths", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&lengths), 12)));
    let about = "The first distance and the number of extra bits of each distance code (§3.2.5).";
    out.define("distances", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&distances), 12)));

    let fixed = rows_with_codes(&rfc.columns_with_gaps("3.2.6", &["Lit Value", "Bits", "Codes"])?)
        .context("the fixed code")?;
    let sentence = "Distance codes {n}-{n} are represented by (fixed-length) {n}-bit codes";
    let [first, last, bits] = rfc.numbers::<3>("3.2.6", sentence)?;
    ensure!(first == 0, "the first distance code is {first}");
    let about = "The fixed code of literals and lengths, by its rows: how many values have a code of how many bits (§3.2.6).";
    out.define("fixedLiterals", about, "List (Nat × Nat)", list(&tuples(&fixed), 12));
    out.define(
        "fixedDistances",
        "That of distances (§3.2.6).",
        "List (Nat × Nat)",
        list(&tuples(&[[last + 1, bits]]), 12),
    );
    Ok(())
}

fn dynamic_codes(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let mut low = 0;
    for (name, what) in
        [("HLIT", "Literal/Length codes"), ("HDIST", "Distance codes"), ("HCLEN", "Code Length codes")]
    {
        let sentence = format!("{{n}} Bits: {name}, # of {what} - {{n}} ({{n}} - {{n}})");
        let [bits, less, least, most] = rfc.numbers::<4>("3.2.7", &sentence)?;
        ensure!(less == least && most < least + (1 << bits), "{name} is not from {least} to {most}");
        let about = format!("{name}: the number of {what} (§3.2.7).");
        let count = format!("⟨{}, {least}, {most}⟩", field(low, low + bits - 1));
        out.define(name, &about, "Count", count);
        low += bits;
    }
    out.define("countBits", "How many bits these have (§3.2.7).", "Nat", low);
    let [bits] =
        rfc.numbers::<1>("3.2.7", "(HCLEN + 4) x {n} bits: code lengths for the code length alphabet")?;
    out.define(
        "codeLengthBits",
        "How many bits the length of a code of the code length code has (§3.2.7).",
        "Nat",
        bits,
    );
    let order = numbers(&rfc.says("3.2.7", "alphabet given just above, in the order: {ns} These")?[0])?;
    // The paragraph with all of this has nothing else.
    rfc.paragraph("3.2.7", "5 Bits: HLIT")?;
    let mut sorted = order.clone();
    sorted.sort_unstable();
    ensure!(sorted == (0..=18).collect::<Vec<u64>>(), "the order has not each of the 19 code lengths once");
    out.define(
        "order",
        "The order in which the lengths of the code length code come (§3.2.7).",
        "List Nat",
        list(&order, 19),
    );

    let [first, last, a, b] = rfc.numbers::<4>("3.2.7", "{n} - {n}: Represent code lengths of {n} - {n}")?;
    ensure!((first, last) == (0, 15) && (a, b) == (first, last), "the code lengths are not 0 to 15");
    let copies =
        "{n}: Copy the previous code length {n} - {n} times. The next {n} bits indicate repeat length";
    let [copy, least, most, bits] = rfc.numbers::<4>("3.2.7", copies)?;
    let mut repeats = vec![[copy, least, bits, most]];
    for sentence in [
        "{n}: Repeat a code length of 0 for {n} - {n} times. ({n} bits of length)",
        "{n}: Repeat a code length of 0 for {n} - {n} times ({n} bits of length)",
    ] {
        let [code, least, most, bits] = rfc.numbers::<4>("3.2.7", sentence)?;
        repeats.push([code, least, bits, most]);
    }
    for (i, [code, least, bits, most]) in repeats.iter().enumerate() {
        ensure!(
            *code == last + 1 + i as u64 && *most == least + (1 << bits) - 1,
            "the code {code} is another one"
        );
    }
    out.define(
        "mostCodeLength",
        "The longest code of literals, lengths and distances (§3.2.7).",
        "Nat",
        last,
    );
    let repeats: Vec<[u64; 2]> = repeats.iter().map(|[_, least, bits, _]| [*least, *bits]).collect();
    let about = "The symbols of the code length code after those of the lengths, which repeat one: how often at least, and how many \
                 bits say how much more often (§3.2.7).";
    out.define("repeats", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&repeats), 12)));
    Ok(())
}

/// Steps 2 and 3 of RFC 1951 §3.2.2, which RFC 7932 §3.2 has too, as functions. What they take is said in words before them: "The
/// code lengths are initially in tree[I].Len; the codes are produced in tree[I].Code", and "Let bl_count[N] be the number of codes
/// of length N".
pub fn steps(rfc: &mut Reading, section: &str) -> Result<Source> {
    let second = rfc.paragraph(section, "code = 0;")?.text();
    // RFC 1951 has an empty line before the last brace.
    let third = rfc.paragraph(section, "for (n = 0;")?.text();
    let is_open = third.matches('{').count() > third.matches('}').count();
    let third = if is_open { third + &rfc.paragraph(section, "}")?.text() } else { third };
    let code = format!(
        "void step2(const int* bl_count, int* next_code, int MAX_BITS) {{ int code; int bits; {second} }}
         void step3(const int* tree_Len, int* tree_Code, int* next_code, int max_code) {{ int n; int len; {third} }}"
    );
    Source::read(&code)
}

/// The example of repeated code lengths: "Codes 8, 16 (+2 bits 11), 16 (+2 bits 10) will expand to 12 code lengths of 8 (1 + 6 + 5)".
pub struct Repeated {
    /// The symbols, each with the number in its extra bits.
    symbols: Vec<[u64; 2]>,
    /// How many code lengths they are, and which.
    count: u64,
    length: u64,
}

/// Reads it from a section. `sum` is how the text writes the number of lengths after the first one, `1`.
pub fn repeated_lengths(rfc: &mut Reading, section: &str, sum: &str) -> Result<Repeated> {
    let sentence = format!(
        "Codes {{n}}, {{n}} (+2 bits {{w}} {{n}} (+2 bits {{w}} will expand to {{n}} code lengths of {{n}} ({{n}} + {{n}}{sum}"
    );
    let values = rfc.says(section, &sentence)?;
    // `11),` and `10)` are numbers in two bits, the most-significant one first.
    let extra = |text: &str| u64::from_str_radix(text.trim_end_matches([')', ',']), 2);
    let own: Vec<u64> = [0, 1, 3, 5, 6, 7].iter().map(|i| number(&values[*i])).collect::<Result<_>>()?;
    let [first, a, b, count, length, one] = own[..] else { unreachable!("six numbers") };
    ensure!(first == length && one == 1 && a == b, "the example is another one");
    Ok(Repeated {
        symbols: vec![[first, 0], [a, extra(&values[2])?], [b, extra(&values[4])?]],
        count,
        length,
    })
}

impl Repeated {
    pub fn put(&self, out: &mut Module, section: &str) {
        let about = format!(
            "The symbols of the example, each with the number in its extra bits, and the code lengths that they \"will expand to\": how \
             many, and which (§{section})."
        );
        let value = format!("({}, {}, {})", list(&tuples(&self.symbols), 4), self.count, self.length);
        out.define("repeated", &about, "List (Nat × Nat) × Nat × Nat", value);
    }
}

/// The examples about codes that RFC 1951 and RFC 7932 have.
#[derive(Debug, PartialEq, Eq)]
pub struct Examples {
    /// The codes of A, B, C and D in the tree that is drawn, and in the one by the two rules, with the lengths of that.
    tree: Vec<String>,
    by_rules: Vec<String>,
    lengths_by_rules: Vec<u64>,
    /// The alphabet ABCDEFGH: its lengths, `bl_count` and `next_code` by length, and the codes.
    lengths: Vec<u64>,
    counts: Vec<[u64; 2]>,
    next: Vec<[u64; 2]>,
    codes: Vec<String>,
}

/// Reads them from the sections about prefix codes and about their rules.
pub fn examples_of_codes(rfc: &mut Reading, drawing: &str, rules: &str) -> Result<Examples> {
    let letters = |rows: &[Vec<String>]| -> Result<()> {
        let is_in_order = |(row, letter): (&Vec<String>, char)| row[0] == letter.to_string();
        ensure!(rows.iter().zip('A'..).all(is_in_order), "the symbols are not A, B, C and so on");
        Ok(())
    };
    let last = |table: &Columns| table.rows.iter().map(|row| row[row.len() - 1].clone()).collect::<Vec<_>>();
    let pairs = |table: &Columns| -> Result<Vec<[u64; 2]>> {
        table.rows.iter().map(|row| Ok([number(&row[0])?, number(&row[1])?])).collect()
    };
    // The drawing has the tree on the left, and next to it the codes that it gives.
    let picture = rfc.paragraph(drawing, "/\\ ")?;
    let at = picture.lines[0].find("Symbol").context("no codes next to the tree")?;
    let side = picture.lines.iter().filter_map(|line| Some(line.get(at..)?.to_string()));
    let side = Paragraph { lines: side.filter(|line| !line.trim().is_empty()).collect() };
    let tree = Columns::read(&side).context("the codes next to the tree")?;
    letters(&tree.rows)?;
    let by_rules = rfc.columns(rules, &["Symbol", "Code"])?;
    letters(&by_rules.rows)?;
    let lengths_by_rules = numbers(&rfc.says(rules, "defined by the sequence of bit lengths ({ns})")?[0])?;
    let lengths = numbers(&rfc.says(rules, "Consider the alphabet ABCDEFGH, with bit lengths ({ns})")?[0])?;
    let counts = pairs(&rfc.columns(rules, &["N", "bl_count[N]"])?)?;
    let next = pairs(&rfc.columns(rules, &["N", "next_code[N]"])?)?;
    let codes = rfc.columns(rules, &["Symbol", "Length", "Code"])?;
    letters(&codes.rows)?;
    let own: Vec<u64> = codes.rows.iter().map(|row| number(&row[1])).collect::<Result<_>>()?;
    ensure!(own == lengths, "the lengths of the table are {own:?}, and those of the sentence {lengths:?}");
    // The word stands between the tables alone.
    rfc.leave(rules, "Example:", "a heading")?;
    let (tree, by_rules, codes) = (last(&tree), last(&by_rules), last(&codes));
    Ok(Examples { tree, by_rules, lengths_by_rules, lengths, counts, next, codes })
}

impl Examples {
    /// Writes them. `drawing` and `rules` are the sections that they are from.
    pub fn put(&self, out: &mut Module, drawing: &str, rules: &str) {
        let codes = |codes: &[String]| {
            let shown: Vec<String> = codes.iter().map(|code| bits(code).unwrap_or_default()).collect();
            list(&shown, 8)
        };
        let (digits, pairs) = ("List (List Nat)", "List (Nat × Nat)");
        let own = [
            (
                "treeCodes",
                "The codes of A, B, C and D in the tree that is drawn",
                drawing,
                digits,
                codes(&self.tree),
            ),
            (
                "lengthsByRules",
                "The lengths of the codes of A, B, C and D, by \"the sequence of bit lengths\"",
                rules,
                "List Nat",
                list(&self.lengths_by_rules, 8),
            ),
            ("codesByRules", "Their codes by the two rules", rules, digits, codes(&self.by_rules)),
            ("lengths", "The lengths of the codes of A to H", rules, "List Nat", list(&self.lengths, 8)),
            (
                "counts",
                "bl_count after step 1, for the lengths that there are",
                rules,
                pairs,
                list(&tuples(&self.counts), 8),
            ),
            (
                "nextCodes",
                "next_code after step 2, for each length",
                rules,
                pairs,
                list(&tuples(&self.next), 8),
            ),
            ("codes", "The codes of A to H after step 3", rules, digits, codes(&self.codes)),
        ];
        for (name, about, section, of, value) in own {
            out.define(name, &format!("{about} (§{section})."), of, value);
        }
    }
}
