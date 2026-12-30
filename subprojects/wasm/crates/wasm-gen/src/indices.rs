//! The indices at the end of the document, held to the source row by row (spec 016 FR1): `index-instructions.py`, a program that makes the index of
//! instructions, and `index-rules.rst`. The index of types is in Lean (`Wasm.Index`). What an index has otherwise than the source is listed here and on a
//! page of `docs/spec-issues/`, and nothing else may differ.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const DOCUMENT: &str = "external/wasm/20261211/document/core";

/// The rows whose type is not the one of their rule: the instructions, what the index has, and what the rule has. Most are a shorter way to write the
/// same; the first six are slips (`docs/spec-issues/wasm-indices.md`).
const OTHER_TYPES: &[(&str, &str, &str)] = &[
    ("array.new_default", "i32 -> ref x", "t i32 -> ref x"),
    ("br_on_cast", "t_1 -> t_1\\setminus t_2", "t* rt_1 -> t* diffrt rt_1, rt_2"),
    ("br_on_cast_fail", "t_1 -> t_2", "t* rt_1 -> t* rt_2"),
    ("call_indirect", "t_1* i32 -> t_2*", "t_1* at -> t_2*"),
    ("return_call return_call_ref", "t_1* … -> t_2*", "t_3* t_1* … -> t_4*"),
    ("return_call_indirect", "t_1* i32 -> t_2*", "t_3* t_1* at -> t_4*"),
    ("any.convert_extern extern.convert_any", "ref null … -> ref null …", "ref null_1? … -> ref null_2? …"),
    ("array.copy", "ref null x i32 ref null y i32 i32 ->", "ref null x_1 i32 ref null x_2 i32 i32 ->"),
    ("local.set local.tee", "t -> …", "t ->_x …"),
    ("memory.copy table.copy", "at_1 at_2 at ->", "at_1 at_2 minat at_1, at_2 ->"),
    ("ref.cast", "ref … t' -> ref … t", "t' -> t"),
    ("select", "t t i32 -> t", "t* t* i32 -> t*"),
    ("ref.func", "-> ref ht", "-> ref dt"),
    ("ref.test", "ref … t' -> i32", "t' -> i32"),
    ("throw", "t_1* t_x* -> t_2*", "t_1* t* -> t_2*"),
];

/// The names that the index does not have as the text format does.
const OTHER_NAMES: &[(&str, &str)] = &[
    ("i32x4.relaxed_trunc_f64x2_s", "i32x4.relaxed_trunc_f64x2_s_zero"),
    ("i32x4.relaxed_trunc_f64x2_u", "i32x4.relaxed_trunc_f64x2_u_zero"),
];

/// The relations of the source that have no row in the index of rules. Two are slips: every other instance has its rows.
const WITHOUT_A_ROW: &[&str] = &[
    // Slips.
    "Exninst_ok",
    "Extend_exninst",
    // What other rules are put together from.
    "Context_ok",
    "Defaultable",
    "Eval_expr",
    "Expand",
    "Expand_use",
    "Expr_ok2",
    "Expr_ok_const",
    "Externidx_ok",
    "Globals_ok",
    "Idctxt_ok",
    "ImmutReachable",
    "Instr_ok2",
    "Instrs_ok2",
    "Localtype_ok",
    "Localval_ok",
    "Memarg_ok",
    "Nondefaultable",
    "NotImmutReachable",
    "Num_ok",
    "Rectype_ok2",
    "Ref_ok",
    "State_ok",
    "Step_pure",
    "Step_read",
    "Steps",
    "Subtype_ok2",
    "Type_ok",
    "Typeuse_ok",
    "Vec_ok",
];

/// The judgements that only the document has: `Wasm.Result_ok`, and the first premise of a configuration's rule.
const OF_THE_DOCUMENT: &[&str] = &["result", "thread"];

fn read(path: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
    fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn source(file: &str) -> String {
    read(&format!("external/wasm/20261211/{}/{file}.spectec", crate::source::FILES))
}

/// What the document's formulas mean by their names: `\ADD` is `add`.
struct Macros(BTreeMap<String, String>);

impl Macros {
    fn of_the_document() -> Macros {
        let text = read(&format!("{DOCUMENT}/util/macros.def"));
        let one = |line: &str| {
            let (name, body) = line.strip_prefix(".. |")?.split_once("| mathdef:: ")?;
            Some((name.split('#').next()?.to_string(), body.to_string()))
        };
        Macros(text.lines().filter_map(one).collect())
    }

    /// A formula in plain words, with one space between them.
    fn plain(&self, formula: &str) -> String {
        let mut out = String::new();
        self.write(formula, &mut out);
        let words: Vec<&str> = out.split_whitespace().collect();
        words.join(" ")
    }

    fn write(&self, formula: &str, out: &mut String) {
        let mut rest = formula;
        while let Some(c) = rest.chars().next() {
            rest = &rest[c.len_utf8()..];
            match c {
                '\\' => {
                    let end = rest.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(rest.len());
                    // The names of the document can have digits, and those of TeX have none: `\scriptstyle32`.
                    let is_own = self.0.contains_key(&rest[..end]);
                    let end = if is_own {
                        end
                    } else {
                        rest.find(|c: char| !c.is_ascii_alphabetic()).unwrap_or(rest.len())
                    };
                    let (name, behind) = rest.split_at(end);
                    rest = behind;
                    match name {
                        "" => {
                            let sign = rest.chars().next().unwrap_or(' ');
                            rest = &rest[sign.len_utf8()..];
                            out.push_str(if sign == '_' { "_" } else { "" });
                        }
                        "to" => out.push_str(" -> "),
                        "vdash" => out.push_str(" |- "),
                        "leq" => out.push_str(" <: "),
                        "preceq" | "succeq" => out.push_str(" `<= "),
                        "hookrightarrow" => out.push_str(" ~> "),
                        "ast" => out.push('*'),
                        "setminus" => out.push_str("\\setminus "),
                        "kern" => rest = rest.split_once("em").map_or("", |(_, behind)| behind),
                        // `\xref{page}{label}{what is shown}`
                        "xref" => {
                            for _ in 0..2 {
                                rest = rest.split_once('}').map_or("", |(_, behind)| behind);
                            }
                        }
                        name => {
                            if let Some(body) = self.0.get(name) {
                                self.write(body, out);
                            }
                        }
                    }
                }
                '{' | '}' | '(' | ')' | '[' | ']' => {}
                // `^\ast` is a star.
                '^' if rest.starts_with("\\ast") => {}
                '~' => out.push(' '),
                c => out.push(c),
            }
        }
    }
}

/// A row of the index of instructions.
struct Row {
    /// None for one that is reserved.
    name: Option<String>,
    /// The first byte, and the number behind it.
    opcode: (u32, Option<u32>),
    typ: String,
    links: Vec<String>,
}

fn rows(macros: &Macros) -> Vec<Row> {
    let text = read(&format!("{DOCUMENT}/appendix/index-instructions.py"));
    let mut out = Vec::new();
    for line in text.lines().filter_map(|line| line.trim().strip_prefix("Instruction(")) {
        // Behind the version are strings, `r'…'` or `r"…"`, or `None`.
        let mut all: Vec<Option<String>> = Vec::new();
        let mut rest = line.split_once(", ").expect("a version").1;
        while !rest.starts_with(')') && !rest.is_empty() {
            if let Some(behind) = rest.strip_prefix("None") {
                all.push(None);
                rest = behind;
            } else {
                let behind = rest.strip_prefix('r').expect("a string");
                let mark = behind.chars().next().expect("a quotation mark");
                let (own, behind) = behind[1..].split_once(mark).expect("the end of a string");
                all.push(Some(own.to_string()));
                rest = behind;
            }
            rest = rest.trim_start_matches([',', ' ']);
        }
        let numbers = all[1].as_deref().expect("an opcode").split("\\hex{").skip(1);
        let bytes: Vec<u32> =
            numbers.map(|n| u32::from_str_radix(&n[..2], 16).expect("a hexadecimal number")).collect();
        // The number behind the first byte is a `u32`: seven bits in each byte, the lowest first.
        let number = bytes[1..].iter().rev().fold(0, |sum, byte| sum << 7 | byte & 0x7F);
        let text = |i: usize| all.get(i).cloned().flatten().unwrap_or_default();
        out.push(Row {
            name: all[0].as_deref().map(|name| macros.plain(name)),
            opcode: (bytes[0], (bytes.len() > 1).then_some(number)),
            typ: macros.plain(&text(2)),
            links: all.iter().skip(3).flatten().cloned().collect(),
        });
    }
    out
}

/// The productions of parts of a grammar, as the source writes them: what is on the left of `=>` and what is on the right, without conditions.
fn productions(text: &str, is_part: impl Fn(&str) -> bool) -> Vec<(String, String)> {
    let (mut out, mut inside): (Vec<String>, bool) = (Vec::new(), false);
    for line in text.lines().map(|line| line.split(";;").next().unwrap_or_default()) {
        if !line.starts_with(' ') && !line.is_empty() {
            inside = line.strip_prefix("grammar ").is_some_and(&is_part);
        } else if inside {
            match (line.trim().strip_prefix("| "), out.last_mut()) {
                (Some(new), _) => out.push(new.to_string()),
                (None, Some(last)) => *last += &format!(" {}", line.trim()),
                _ => {}
            }
        }
    }
    let split = |all: &String| {
        let (left, right) = all.split_once(" => ")?;
        Some((left.to_string(), right.split("--").next().unwrap_or_default().trim().to_string()))
    };
    out.iter().filter_map(split).collect()
}

/// The parts of a value: words, and what is in brackets.
fn parts(value: &str) -> Vec<String> {
    let (mut out, mut depth) = (vec![String::new()], 0_i32);
    for c in value.chars() {
        depth += i32::from(c == '(') - i32::from(c == ')');
        match out.last_mut() {
            Some(last) if c != ' ' || depth > 0 => last.push(c),
            _ => out.push(String::new()),
        }
    }
    out.retain(|part| !part.is_empty());
    out
}

/// Whether a part can be anything: a variable, or a function of some.
fn is_open(part: &str) -> bool {
    let is_call = part.strip_prefix('$').is_some_and(|rest| !rest.starts_with('('));
    is_call || !part.contains('`') && !part.contains(|c: char| c.is_ascii_uppercase())
}

/// Whether the two grammars mean the same instruction, whatever they call its operands.
fn is_same(a: &str, b: &str) -> bool {
    let words = |value: &str| -> Vec<String> {
        let all = value.replace(['$', '(', ')'], " ");
        all.split_whitespace().map(|word| if is_open(word) { "?".into() } else { word.into() }).collect()
    };
    let (own, other) = (parts(a), parts(b));
    let fit = |(a, b): (&String, &String)| is_open(a) || is_open(b) || words(a) == words(b);
    words(a) == words(b)
        // `SELECT` has the types that it has not in one of the two.
        || own[0] == other[0] && own.len().max(other.len()) - own.len().min(other.len()) <= usize::from(own[0] == "SELECT")
            && own.iter().zip(&other).all(fit)
}

/// The type of an instruction by its rule, with the operands of a production in the place of the rule's, in the words of the index.
fn typ_of(rule: &(String, String), value: &str, name: &str) -> String {
    let own: BTreeMap<String, String> = parts(&rule.0).into_iter().zip(parts(value)).skip(1).collect();
    let is_packed = name.ends_with("_s") || name.ends_with("_u");
    let word = |part: &String| match part.as_str() {
        "eps" => String::new(),
        "$unpack(zt)" => if is_packed { "i32" } else { "t" }.into(),
        "$unpack(zt)*" => "t*".into(),
        "$unpack(zt)^n" => "t^n".into(),
        "$unpackshape(sh)" => {
            let shape = own.get("sh").map(String::as_str).unwrap_or_default();
            let lane = shape.trim_start_matches('(').split(' ').next().unwrap_or_default();
            if ["I8", "I16"].contains(&lane) { "i32".into() } else { lane.to_lowercase() }
        }
        // A reference type is not written out where the production has its parts.
        "rt" | "rt'" => part.replace("rt", "t"),
        "rt_1" | "rt_2" => part.clone(),
        "->_(x)" => "->_x".into(),
        part => own.get(part).cloned().unwrap_or_else(|| part.to_string()),
    };
    let all: Vec<String> = parts(&rule.1).iter().map(word).collect();
    let all = all.join(" ").replace(['(', ')', '$'], " ").replace("_IDX", " ").to_lowercase();
    let words: Vec<&str> = all.split_whitespace().collect();
    words.join(" ")
}

/// The rules for the type of an instruction, by their names: the instruction and its type.
fn rules() -> BTreeMap<String, (String, String)> {
    let text = source("2.3-validation.instructions");
    let mut out = BTreeMap::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let Some(name) = line.strip_prefix("rule Instr_ok/") else { continue };
        let says =
            lines.next().and_then(|line| line.trim().strip_prefix("C |- ")).expect("what the rule says");
        let (instr, typ) = says.split_once(" : ").expect("a type");
        out.insert(
            name.trim_end_matches(':').to_string(),
            (instr.trim().to_string(), typ.trim().to_string()),
        );
    }
    out
}

/// Whether a text is what a pattern has, where `…` is any.
fn fits(pattern: &str, text: &str) -> bool {
    let mut rest = text;
    let all: Vec<&str> = pattern.split('…').map(str::trim).collect();
    all.iter().enumerate().all(|(i, part)| {
        let found = if i == 0 { rest.starts_with(part).then_some(0) } else { rest.find(part) };
        found.map(|at| rest = &rest[at + part.len()..]).is_some()
    }) && (all.last().is_some_and(|last| last.is_empty()) || rest.is_empty())
}

/// spec 016 FR1, spec 010 FR12: every row of the index of instructions is a production of the binary format with the name of the text format, a type and
/// rules, every reserved opcode is none, and no instruction is without its row. What differs is what the lists above have, and all of it does.
#[test]
fn the_indices_of_the_document_are_covered() {
    let rows = rows(&Macros::of_the_document());
    let mut binary: BTreeMap<(u32, Option<u32>), Vec<String>> = BTreeMap::new();
    let mut inside = String::new();
    for (left, value) in productions(&source("5.3-binary.instructions"), |name| name.starts_with("Binstr/")) {
        let mut words = left.split_whitespace();
        let first = words.next().and_then(|word| word.strip_prefix("0x")).expect("a first byte");
        let first = u32::from_str_radix(first, 16).expect("a byte");
        let number = words.next().filter(|_| (0xFB..=0xFD).contains(&first));
        let number = number.map(|word| word.trim_end_matches(":Bu32").parse().expect("a number"));
        binary.entry((first, number)).or_default().push(value);
        inside += &left;
    }
    let is_instr = |name: &str| name.starts_with("Tplaininstr_") || name.starts_with("Tblockinstr_");
    let text = productions(&source("6.3-text.instructions"), is_instr);
    let rules = rules();
    let steps = source("4.3-execution.instructions");
    let (mut others, mut names) = (BTreeSet::new(), BTreeSet::new());
    let mut seen = BTreeSet::new();
    for row in &rows {
        let Some(name) = row.name.as_deref().map(|name| name.split(' ').next().unwrap_or(name)) else {
            // The last one is a range.
            assert!(!binary.contains_key(&row.opcode), "{:X?} is reserved", row.opcode);
            continue;
        };
        if ["else", "end"].contains(&name) {
            assert!(inside.contains(&format!("0x{:02X}", row.opcode.0)), "{name} is in the blocks");
            continue;
        }
        assert!(seen.insert(row.opcode), "{:X?} has two rows", row.opcode);
        let values =
            binary.get(&row.opcode).unwrap_or_else(|| panic!("{name}: no production has {:X?}", row.opcode));
        // The name, as the text format has it.
        let keyword = |left: &str| {
            left.strip_prefix('"').and_then(|rest| rest.split_once('"')).map(|(word, _)| word.to_string())
        };
        let there: BTreeSet<String> = text
            .iter()
            .filter(|(_, value)| is_same(value, &values[0]))
            .filter_map(|(left, _)| keyword(left))
            .collect();
        assert_eq!(there.len(), 1, "{name}: {} is {there:?}", values[0]);
        if !there.contains(name) {
            names.insert((name.to_string(), there.into_iter().next().unwrap_or_default()));
        }
        // The rules that it links to, and the type of the one for validation.
        let [validation, execution, ..] = &row.links[..] else { panic!("{name} has no rules") };
        let link = validation.strip_prefix("valid-").expect("a rule of validation");
        let rule = rules.get(link).or_else(|| {
            let is_it = |own: &&String| own.strip_prefix(link).is_some_and(|rest| rest.starts_with('-'));
            let own: Vec<&String> = rules.keys().filter(is_it).collect();
            // `select-expl` and `select-impl` have the same type.
            own.first().and_then(|name| rules.get(*name))
        });
        let typ = typ_of(rule.unwrap_or_else(|| panic!("{name}: no rule {link}")), &values[0], name);
        let shown = row
            .typ
            .replace("eqref", "ref null eq")
            .replace("exnref", "ref null exn")
            .replace("i31ref", "ref null i31");
        if shown.to_lowercase() != typ {
            let is_it = |(all, own, by_rule): &&(&str, &str, &str)| {
                all.split(' ').any(|one| one == name)
                    && fits(own, &shown.to_lowercase())
                    && fits(by_rule, &typ)
            };
            let known = OTHER_TYPES.iter().find(is_it);
            others.insert(
                known.unwrap_or_else(|| panic!("{name}: the index has `{shown}`, and its rule `{typ}`")).0,
            );
        }
        let step = execution.strip_prefix("exec-").expect("a rule of execution");
        let has_step = ["Step/", "Step_pure/", "Step_read/"].iter().any(|kind| {
            steps.contains(&format!("rule {kind}{step}:")) || steps.contains(&format!("rule {kind}{step}-"))
        });
        // A constant is a value, and takes no step.
        assert!(has_step || ["const", "vconst"].contains(&step), "{name}: no step {step}");
    }
    let missing: Vec<_> = binary.keys().filter(|opcode| !seen.contains(*opcode)).collect();
    assert!(missing.is_empty(), "instructions without a row: {missing:X?}");
    assert!(rows.len() > 500 && seen.len() > 490, "{} rows of {}", seen.len(), rows.len());
    assert_eq!(others, OTHER_TYPES.iter().map(|(names, ..)| *names).collect(), "the types that differ");
    assert_eq!(
        names,
        OTHER_NAMES.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect(),
        "the names that differ"
    );
}

/// spec 016 FR1, spec 010 FR12: every row of the index of rules has its relation, and no relation is without a row but those that are listed.
#[test]
fn every_judgement_of_the_index_is_a_relation() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../external/wasm/20261211")
        .join(crate::source::FILES);
    let mut relations = BTreeSet::new();
    for file in fs::read_dir(folder).expect("the source").map(|entry| entry.expect("a file").path()) {
        // The files that show the notation define nothing.
        if file.extension().is_some_and(|e| e == "spectec")
            && !file.file_name().is_some_and(|name| name.to_string_lossy().starts_with('X'))
        {
            let text = fs::read_to_string(&file).expect("a file of the source");
            relations.extend(
                text.lines()
                    .filter_map(|line| Some(line.strip_prefix("relation ")?.split(':').next()?.to_string())),
            );
        }
    }
    let page = read(&format!("{DOCUMENT}/appendix/index-rules.rst"));
    let mut left = relations.clone();
    let mut count = 0;
    for row in page.lines().filter(|line| line.starts_with(":ref:")) {
        count += 1;
        let judgement = row.split("\\vdash").nth(1).and_then(|rest| rest.split([' ', '\\']).next());
        let (name, kind) = match judgement {
            None => ("Step".to_string(), "a step"),
            Some(own) if OF_THE_DOCUMENT.contains(&own) => continue,
            Some(own) => {
                let capital = |x: &str| x[..1].to_uppercase() + &x[1..];
                let special = own.strip_suffix("match").map(|x| capital(x) + "_sub");
                let special = special.or_else(|| Some(format!("Extend_{}", own.strip_suffix("extends")?)));
                let special = special.or_else(|| Some(capital(own.strip_suffix("const")?) + "_const"));
                (special.unwrap_or_else(|| capital(own) + "_ok"), "a judgement")
            }
        };
        assert!(relations.contains(&name), "{kind} without a relation {name}: {row}");
        left.remove(&name);
    }
    assert!(count > 80, "{count} rows");
    assert_eq!(left, WITHOUT_A_ROW.iter().map(ToString::to_string).collect(), "the relations without a row");
}
