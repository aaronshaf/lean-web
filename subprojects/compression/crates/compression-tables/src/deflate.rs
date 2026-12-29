//! RFC 1951, for what it says formally (spec 062 FR1, FR8): the header of a block (§3.2.3), the lengths and distances (§3.2.5), the
//! fixed codes (§3.2.6), what describes dynamic ones (§3.2.7), and the two steps in C that give the codes from their lengths
//! (§3.2.2). Its examples are for the tests.

use anyhow::{Context as _, Result, ensure};
use rfc_text::c::Source;
use rfc_text::pages::Paragraph;
use rfc_text::phrases::{number, numbers};
use rfc_text::reading::Reading;
use rfc_text::tables::Columns;

use crate::drawn::leaves;
use crate::lean::{Module, bits, field, list, tuples};
use crate::ranges::{conventions, ranges, rows_with_codes};
use crate::reasons::*;

/// The names of the block types here, and what the text says of each.
const BLOCK_TYPES: [(&str, &str); 4] = [
    ("stored", "no compression"),
    ("fixed", "compressed with fixed Huffman codes"),
    ("dynamic", "compressed with dynamic Huffman codes"),
    ("reserved", "reserved (error)"),
];

/// The Lean files, by their names in the directory. Each section is read from top to bottom.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let module = |name, about| Module::new("Deflate", name, "1951", about);
    let mut examples =
        module("Examples", "The examples of RFC 1951 (§3.1, §3.2.1, §3.2.2).").within("Examples");
    let stored = conventions(rfc, "§3.1", true)?;
    let about = "Two bytes, and the number that they are stored for (§3.1).";
    examples.define("stored", about, "List UInt8 × Nat", stored);
    let (steps, of_codes) = codes_from_lengths(rfc, "§3.2.1", "§3.2.2")?;
    let mut codes = module("Codes", "The codes from their lengths (RFC 1951 §3.2.2).");
    codes.put(&steps.lean(&[], |name| {
        Some(match name {
            "step2" => "Step 2: \"Find the numerical value of the smallest code for each code length\".".to_string(),
            _ => "Step 3: \"Assign numerical values to all codes, using consecutive values for all codes of the same length with \
                  the base values determined at step 2.\""
                .to_string(),
        })
    })?);
    of_codes.put(&mut examples, "§3.2.1", "§3.2.2");
    let about =
        "The header of a block, the tables, and the fixed codes of DEFLATE (RFC 1951 §3.2.3 to §3.2.7).";
    let mut tables = module("Tables", about).import("Compression.Fields");
    block_header(rfc, &mut tables)?;
    lengths_and_distances(rfc, &mut tables, &mut examples)?;
    dynamic_codes(rfc, &mut tables, &mut examples)?;
    left_out(rfc)?;
    Ok(vec![tables.file(), codes.file(), examples.file()])
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    rfc.skip(
        "§1.1",
        PURPOSE,
        &[
            "* Compresses data with efficiency",
            "* Can be implemented readily",
            "The data format defined by this",
            "* Allow random access",
            "* Compress specialized data",
            "English text usually compresses",
        ],
    )?;
    rfc.skip("§1.1", COMPRESSOR, &["A simple counting argument", "For the format defined here"])?;
    rfc.skip_section("§1.2", AUDIENCE)?;
    rfc.skip_words(
        "§1.4",
        COMPRESSOR,
        "a compliant compressor must produce data sets that conform to all the specifications presented here.",
    )?;
    rfc.skip("§1.5", REFERS, &["See below"])?;
    rfc.skip_section("§1.6", HISTORY)?;
    rfc.skip("§3.2.1", INTRODUCES, &["For example:"])?;
    rfc.skip("§3.2.1", NAMES, &["Given an alphabet with known symbol frequencies", "Such a code is called"])?;
    rfc.skip("§3.2.1", REFERS, &["(See reference [1]", "Again, see Chapter 5"])?;
    rfc.skip("§3.2.1", COMPRESSOR, &["This constraint complicates"])?;
    let tables = ["After step 1, we have:", "Step 2 computes the following", "Step 3 produces the following"];
    rfc.skip("§3.2.2", INTRODUCES, &tables)?;
    rfc.skip("§3.2.3", INTRODUCES, &["We now specify each compression method in turn."])?;
    rfc.skip("§3.2.4", INTRODUCES, &["The rest of the block consists"])?;
    rfc.skip("§3.2.6", INTRODUCES, &["The Huffman code lengths for the literal/length alphabet are:"])?;
    rfc.skip("§3.2.7", INTRODUCES, &["The alphabet for code lengths", "We can now define the format"])?;
    rfc.skip("§3.3", COMPRESSOR, &["A compressor may limit further", "Similarly, a compressor may limit"])?;
    rfc.skip_section(
        "§4",
        "how a compressor may work: \"not part of the definition of the specification per se\"",
    )?;
    rfc.skip(
        "§6",
        REASONS,
        &["Any data compression method", "Consequently, any corruption", "Uncompressed text"],
    )?;
    rfc.skip("§6", REFERS, &["See reference [3]"])?;
    rfc.skip_section("§7", REFERS)
}

fn block_header(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let sentence = "Each block of compressed data begins with {n} header bits containing the following data:";
    let [count] = rfc.numbers::<1>("§3.2.3", sentence)?;
    // The bits as they come.
    let [types] = rfc.numbers::<1>("§3.2.3", "first bit BFINAL next {n} bits BTYPE")?;
    ensure!(count == 1 + types, "{count} bits are not 1 and {types}");
    let specifies = rfc.quote("§3.2.3", &["BTYPE specifies how the data are compressed"])?;
    out.define("headerBits", "How many bits the header of a block has (§3.2.3).", "Nat", count);
    out.define(
        "BFINAL",
        "\"BFINAL is set if and only if this is the last block of the data set\" (§3.2.3).",
        "Field",
        field(0, 0),
    );
    out.define("BTYPE", &format!("{specifies}."), "Field", field(1, types));
    let mut names = Vec::new();
    for (i, (name, says)) in BLOCK_TYPES.iter().enumerate() {
        let value = &rfc.says("§3.2.3", &format!("{{w}} - {says}"))?[0];
        ensure!(*value == format!("{i:02b}"), "`{says}` is {value}");
        names.push(((*name).to_string(), format!("\"{value} - {says}\"")));
    }
    out.enumerate("BlockType", "What BTYPE says (§3.2.3).", &names);
    let bytes = rfc.bytes("§3.2.4", &["LEN", "NLEN", "... LEN bytes of literal data..."])?;
    for (name, about) in [
        ("LEN", "\"LEN is the number of data bytes in the block\", after the header (§3.2.4)."),
        ("NLEN", "\"NLEN is the one's complement of LEN\" (§3.2.4)."),
    ] {
        let (start, count) = bytes.place(name)?;
        out.define(name, about, "Field", field(8 * start as u64, 8 * (start + count) as u64 - 1));
    }
    ensure!(bytes.has_numbers() && !bytes.has_more(), "the drawing of a stored block has other signs");
    let fixed: usize = bytes.parts.iter().filter_map(|(_, count)| *count).sum();
    out.define("lengthBytes", "How many bytes both have (§3.2.4).", "Nat", fixed);
    Ok(())
}

fn lengths_and_distances(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let of = |last: [&'static str; 3]| {
        last.into_iter().flat_map(|last| ["Code", "Extra Bits", last]).collect::<Vec<_>>()
    };
    let drawn = "As noted above, encoded data blocks in the \"deflate\" format consist of sequences of symbols drawn from three \
                 conceptually distinct alphabets: either literal bytes, from the alphabet of byte values ({n}..{n}), or <length, backward \
                 distance> pairs, where the length is drawn from ({n}..{n}) and the distance is drawn from ({n}..{n}).";
    let drawn = rfc.numbers::<6>("§3.2.5", drawn)?;
    let merged = "In fact, the literal and length alphabets are merged into a single alphabet ({n}..{n}), where values {n}..{n} represent \
                  literal bytes, the value {n} indicates end-of-block, and values {n}..{n} represent length codes (possibly in conjunction \
                  with extra bits following the symbol code) as follows:";
    let merged = rfc.numbers::<7>("§3.2.5", merged)?;
    let [end, first, last] = [merged[4], merged[5], merged[6]];
    ensure!(
        merged == [0, last, 0, 255, 256, 257, last] && drawn.starts_with(&merged[2..4]),
        "the alphabets are {drawn:?} and {merged:?}"
    );
    // The row of code 284 ends at 257, though five extra bits reach to 258, which code 285 stands for too.
    let lengths = rfc.columns_with_gaps("§3.2.5", &of(["Length(s)", "Lengths", "Length(s)"]))?;
    let lengths = ranges(&lengths, first, drawn[2], Some(284)).context("the lengths")?;
    ensure!(first + lengths.len() as u64 == last + 1, "the last length code is not {last}");
    let values = rfc.says(
        "§3.2.5",
        "The extra bits should be interpreted as a machine integer stored with the {w} bit first, e.g., bits {w} represent the value {n}.",
    )?;
    ensure!(values[0] == "least-significant", "the first bit is the {} one", values[0]);
    let (shown, value) = (&values[1], number(&values[2])?);
    let highest_first: String = shown.chars().rev().collect();
    ensure!(u64::from_str_radix(&highest_first, 2)? == value, "the bits {shown} are not {value}");
    examples.define(
        "extraBits",
        "Some extra bits and their value (§3.2.5, with its correction): the first one is the least-significant one.",
        "List Nat × Nat",
        format!("({}, {value})", bits(shown)?),
    );
    let distances =
        ranges(&rfc.columns_with_gaps("§3.2.5", &of(["Dist", "Dist", "Distance"]))?, 0, drawn[4], None)
            .context("the distances")?;
    let most = |rows: &[[u64; 2]]| rows.last().map(|[first, bits]| first + (1 << bits) - 1);
    ensure!(
        (most(&lengths), most(&distances)) == (Some(drawn[3]), Some(drawn[5])),
        "the largest length and distance are not {} and {}",
        drawn[3],
        drawn[5]
    );
    out.define("endOfBlock", "The literal/length value that ends a block (§3.2.5).", "Nat", end);
    out.define("firstLength", "The first literal/length value that is a length code (§3.2.5).", "Nat", first);
    let about = "The first length and the number of extra bits of each length code (§3.2.5).";
    out.define("lengths", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&lengths), 12)));
    let about = "The first distance and the number of extra bits of each distance code (§3.2.5).";
    out.define("distances", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&distances), 12)));

    let fixed = rows_with_codes(&rfc.columns_with_gaps("§3.2.6", &["Lit Value", "Bits", "Codes"])?)
        .context("the fixed code")?;
    let unused = "Literal/length values {n}-{n} will never actually occur in the compressed data, but participate in the code \
                  construction.";
    let [from, to] = rfc.numbers::<2>("§3.2.6", unused)?;
    let count: u64 = fixed.iter().map(|[count, _]| count).sum();
    ensure!((from, to + 1) == (last + 1, count), "{from} to {to} are not the values without a meaning");
    let sentence = "Distance codes {n}-{n} are represented by (fixed-length) {n}-bit codes, with possible additional bits as shown in \
                    the table shown in Paragraph 3.2.5, above.";
    let [first, last, bits] = rfc.numbers::<3>("§3.2.6", sentence)?;
    let unused = "Note that distance codes {n}-{n} will never actually occur in the compressed data.";
    let [from, to] = rfc.numbers::<2>("§3.2.6", unused)?;
    ensure!(
        first == 0 && (from, to) == (distances.len() as u64, last),
        "the distance codes are {first} to {last}, and {from} to {to} have no meaning"
    );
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

fn dynamic_codes(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let [first, last, a, b] = rfc.numbers::<4>("§3.2.7", "{n} - {n}: Represent code lengths of {n} - {n}")?;
    ensure!((first, last) == (0, 15) && (a, b) == (first, last), "the code lengths are not 0 to 15");
    let copies = "{n}: Copy the previous code length {n} - {n} times. The next {n} bits indicate repeat length ({n} = {n}, ... , {n} = {n})";
    let [copy, least, most, bits, zero, of_zero, all, of_all] = rfc.numbers::<8>("§3.2.7", copies)?;
    ensure!(
        (zero, of_zero, all, of_all) == (0, least, (1 << bits) - 1, most),
        "{bits} bits say {of_zero} to {of_all}, and not {least} to {most}"
    );
    let mut repeats = vec![[copy, least, bits, most]];
    // `1 + 6 + 5`: the first one, and what each repeat adds.
    let example = repeated_lengths(rfc, "§3.2.7", " + {n})")?;
    let own = example.extra.map(|extra| least + extra);
    ensure!(example.sum == own && example.count == 1 + own[0] + own[1], "the example has {:?}", example.sum);
    example.put(examples, "§3.2.7");
    for sentence in [
        "{n}: Repeat a code length of 0 for {n} - {n} times. ({n} bits of length)",
        "{n}: Repeat a code length of 0 for {n} - {n} times ({n} bits of length)",
    ] {
        let [code, least, most, bits] = rfc.numbers::<4>("§3.2.7", sentence)?;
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
    let mut low = 0;
    let counts =
        [("HLIT", "Literal/Length codes"), ("HDIST", "Distance codes"), ("HCLEN", "Code Length codes")];
    let of_counts =
        counts.map(|(name, what)| format!("{{n}} Bits: {name}, # of {what} - {{n}} ({{n}} - {{n}})"));
    let format = format!(
        "{} (HCLEN + {{n}}) x {{n}} bits: code lengths for the code length alphabet given just above, in the order: {{ns}}",
        of_counts.join(" ")
    );
    let values = rfc.says("§3.2.7", &format)?;
    let own: Vec<u64> = values[..14].iter().map(|value| number(value)).collect::<Result<_>>()?;
    for ((name, what), own) in counts.iter().zip(own.chunks(4)) {
        let [bits, less, least, most] = own[..] else { unreachable!("four numbers") };
        ensure!(less == least && most < least + (1 << bits), "{name} is not from {least} to {most}");
        let about = format!("{name}: the number of {what} (§3.2.7).");
        let count = format!("⟨{}, {least}, {most}⟩", field(low, low + bits - 1));
        out.define(name, &about, "Count", count);
        low += bits;
    }
    out.define("countBits", "How many bits these have (§3.2.7).", "Nat", low);
    let (more, bits) = (own[12], own[13]);
    ensure!(more == own[9], "HCLEN is {} less in one place, and {more} in the other", own[9]);
    out.define(
        "codeLengthBits",
        "How many bits the length of a code of the code length code has (§3.2.7).",
        "Nat",
        bits,
    );
    let order = numbers(&values[14])?;
    let mut sorted = order.clone();
    sorted.sort_unstable();
    ensure!(sorted == (0..=18).collect::<Vec<u64>>(), "the order has not each of the 19 code lengths once");
    out.define(
        "order",
        "The order in which the lengths of the code length code come (§3.2.7).",
        "List Nat",
        list(&order, 19),
    );

    Ok(())
}

/// Steps 2 and 3 of RFC 1951 §3.2.2, which RFC 7932 §3.2 has too, as functions. What they take is said in words before them: "The
/// code lengths are initially in tree[I].Len; the codes are produced in tree[I].Code", and "Let bl_count[N] be the number of codes
/// of length N".
fn steps(rfc: &mut Reading, section: &str) -> Result<Source> {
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
    pub count: u64,
    length: u64,
    /// The numbers in the extra bits, and those that the text adds up after the first one, `1`.
    pub extra: [u64; 2],
    pub sum: Vec<u64>,
}

/// Reads it from a section. `sum` is how the text writes the number of lengths after the first one, `1`.
pub fn repeated_lengths(rfc: &mut Reading, section: &str, sum: &str) -> Result<Repeated> {
    let sentence = format!(
        "Example: Codes {{n}}, {{n}} (+2 bits {{w}} {{n}} (+2 bits {{w}} will expand to {{n}} code lengths of {{n}} ({{n}} + {{n}}{sum}"
    );
    let values = rfc.says(section, &sentence)?;
    // `11),` and `10)` are numbers in two bits, the most-significant one first.
    let extra = |text: &str| u64::from_str_radix(text.trim_end_matches([')', ',']), 2);
    let own: Vec<u64> = [0, 1, 3, 5, 6, 7].iter().map(|i| number(&values[*i])).collect::<Result<_>>()?;
    let [first, a, b, count, length, one] = own[..] else { unreachable!("six numbers") };
    ensure!(first == length && one == 1 && a == b, "the example is another one");
    let sum = values[8..].iter().map(|value| number(value)).collect::<Result<_>>()?;
    let extra = [extra(&values[2])?, extra(&values[4])?];
    Ok(Repeated { symbols: vec![[first, 0], [a, extra[0]], [b, extra[1]]], count, length, extra, sum })
}

impl Repeated {
    pub fn put(&self, out: &mut Module, section: &str) {
        let about = format!(
            "The symbols of the example, each with the number in its extra bits, and the code lengths that they \"will expand to\": how \
             many, and which ({section})."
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

/// Reads the sections about prefix codes and about their rules: how codes follow from their lengths, and the examples.
pub fn codes_from_lengths(rfc: &mut Reading, drawing: &str, rules: &str) -> Result<(Source, Examples)> {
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
    let (left, side): (Vec<&str>, Vec<&str>) =
        picture.lines.iter().map(|line| line.split_at(at.min(line.len()))).unzip();
    let side = side.into_iter().filter(|line| !line.trim().is_empty()).map(str::to_string).collect();
    let tree = Columns::read(&Paragraph { lines: side }).context("the codes next to the tree")?;
    ensure!(tree.head == ["Symbol", "Code"], "next to the tree are {:?}", tree.head);
    letters(&tree.rows)?;
    let left: Vec<String> = left.into_iter().map(|line| line.trim_end().to_string()).collect();
    let drawn: Vec<Vec<String>> =
        leaves(&left)?.into_iter().map(|(symbol, code)| vec![symbol.to_string(), code]).collect();
    ensure!(drawn == tree.rows, "the tree has {drawn:?}, and the codes next to it are {:?}", tree.rows);
    rfc.says(rules, "We could recode the example above to follow this rule as follows, assuming that the order of the alphabet is ABCD:")?;
    let by_rules = rfc.columns(rules, &["Symbol", "Code"])?;
    letters(&by_rules.rows)?;
    // RFC 1951 says the same as RFC 7932 in other words.
    let order =
        ["I.e., {w} precedes {w} which precedes 11x", "That is, {w} precedes {w}, which precedes 11x"];
    let order = order.map(|start| {
        rfc.says(rules, &format!("{start}, and {{w}} and {{w}} are lexicographically consecutive."))
    });
    let mut order =
        order.into_iter().find_map(Result::ok).context("the codes of the example are not in their order")?;
    order.sort_by_key(String::len);
    let mut own = last(&by_rules);
    own.sort_by_key(String::len);
    ensure!(
        order == own,
        "the codes in the order of the example are {order:?}, and those of the table {own:?}"
    );
    let lengths_by_rules =
        "In our example, the code is completely defined by the sequence of bit lengths ({ns}).";
    let lengths_by_rules = numbers(&rfc.says(rules, lengths_by_rules)?[0])?;
    let steps = steps(rfc, rules)?;
    // The word stands above the tables alone.
    rfc.leave(rules, "Example:", "a heading")?;
    let lengths = "Consider the alphabet ABCDEFGH, with bit lengths ({ns}).";
    let lengths = numbers(&rfc.says(rules, lengths)?[0])?;
    let counts = pairs(&rfc.columns(rules, &["N", "bl_count[N]"])?)?;
    let next = pairs(&rfc.columns(rules, &["N", "next_code[N]"])?)?;
    let codes = rfc.columns(rules, &["Symbol", "Length", "Code"])?;
    letters(&codes.rows)?;
    let own: Vec<u64> = codes.rows.iter().map(|row| number(&row[1])).collect::<Result<_>>()?;
    ensure!(own == lengths, "the lengths of the table are {own:?}, and those of the sentence {lengths:?}");
    let (tree, by_rules, codes) = (last(&tree), last(&by_rules), last(&codes));
    Ok((steps, Examples { tree, by_rules, lengths_by_rules, lengths, counts, next, codes }))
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
            out.define(name, &format!("{about} ({section})."), of, value);
        }
    }
}
