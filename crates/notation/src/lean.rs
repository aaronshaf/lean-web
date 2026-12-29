//! Generated Lean: the values of `Ecma.Notation` that the notation's terms stand for
//! (spec 010 FR4).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context, Result, bail, ensure};

use crate::alternatives::{Alternatives, alternative_id};
use crate::code::{Code, apply, atom, boolean, code_points, name, quoted};
use crate::grammar::{self, Lookahead, Production, Symbol};
use crate::term::{Line, SEVERAL, Term, UNTRANSCRIBED, untranscribed};

// Grammars

/// What the abbreviations of code points stand for in a grammar, by their names: a terminal or a class of code points.
pub type Named = BTreeMap<String, Code>;

/// What an abbreviation stands for, from the first column of its table: a code point, or a general category of Unicode.
pub fn code_points_of(term: &Term) -> Result<Code> {
    Ok(match term {
        Term::Node("codepoint", parts) => {
            let digits = parts[0].text().strip_prefix("U+").unwrap_or_default();
            let cp = code_point(digits).with_context(|| format!("not a code point: {term:?}"))?;
            apply(".terminal", vec![Code::List(vec![atom(format!("0x{cp:X}"))])])
        }
        Term::Node("enum", parts) if parts[0].text() == "Space_Separator" => {
            apply(".descriptive", vec![atom(".spaceSeparator")])
        }
        _ => bail!("not a code point: {term:?}"),
    })
}

fn guard_mode(mode: char) -> Result<Code> {
    match mode {
        '+' => Ok(boolean(true)),
        '~' => Ok(boolean(false)),
        _ => bail!("a guard is +P or ~P"),
    }
}

fn symbol(symbol: &Symbol, named: &Named) -> Result<Code> {
    Ok(match symbol {
        Symbol::Terminal(text) => apply(".terminal", vec![code_points(text)]),
        Symbol::Nonterminal(nt, arguments) => {
            let argument = |a: &grammar::Argument| {
                let mode = match a.mode {
                    '+' => ".set",
                    '~' => ".unset",
                    _ => ".same",
                };
                atom(format!("⟨{}, {mode}⟩", name(&a.param).flat(false)))
            };
            apply(".nonterminal", vec![name(nt), Code::List(arguments.iter().map(argument).collect())])
        }
        Symbol::Named(abbreviation) => match abbreviation.strip_prefix("U+").and_then(code_point) {
            Some(cp) => apply(".terminal", vec![Code::List(vec![atom(format!("0x{cp:X}"))])]),
            None => {
                let known = named.get(abbreviation).cloned();
                known.with_context(|| format!("no code point is called <{abbreviation}>"))?
            }
        },
        Symbol::Interval(low, high) => {
            let end = |digits: &String| -> Result<Code> {
                let cp = code_point(digits).with_context(|| format!("no code point is U+{digits}"))?;
                Ok(atom(format!("0x{cp:X}")))
            };
            apply(".descriptive", vec![apply(".interval", vec![end(low)?, end(high)?])])
        }
        Symbol::Optional(inner) => apply(".opt", vec![self::symbol(inner, named)?]),
        Symbol::ButNot(inner, excluded, _) => {
            apply(".butNot", vec![self::symbol(inner, named)?, symbols(excluded, named)?])
        }
        Symbol::Prose(text) => apply(".descriptive", vec![descriptive(text)?]),
        Symbol::NoLineTerminator => atom(".noLineTerminator"),
        Symbol::Lookahead(relation, compared) => {
            let must = boolean(grammar::must_match(relation)?);
            match compared {
                Lookahead::Sequence(sequence) => {
                    apply(".lookahead", vec![must, Code::List(vec![symbols(sequence, named)?])])
                }
                Lookahead::Set(set) => {
                    let set = set.iter().map(|s| symbols(s, named)).collect::<Result<Vec<_>>>()?;
                    apply(".lookahead", vec![must, Code::List(set)])
                }
                Lookahead::Nonterminal(nt) => apply(".lookaheadNonterminal", vec![must, name(nt)]),
            }
        }
        Symbol::OnlyIf(text) => apply(".onlyIf", vec![only_if(text)?]),
        Symbol::Empty => bail!("[empty] beside other symbols"),
    })
}

/// The code point that hexadecimal digits write.
fn code_point(digits: &str) -> Option<u32> {
    u32::from_str_radix(digits, 16).ok().filter(|cp| *cp <= 0x10_FFFF)
}

fn symbols(list: &[Symbol], named: &Named) -> Result<Code> {
    Ok(Code::List(list.iter().map(|one| symbol(one, named)).collect::<Result<_>>()?))
}

/// A descriptive phrase (§5.1.5.10).
fn descriptive(text: &str) -> Result<Code> {
    let code_point = |t: &str| t.strip_prefix("U+").map(|hex| atom(format!("0x{hex}")));
    match text {
        "any Unicode code point" => return Ok(atom(".anyCodePoint")),
        "any Unicode code point with the Unicode property “ID_Start”" => return Ok(atom(".idStart")),
        "any Unicode code point with the Unicode property “ID_Continue”" => {
            return Ok(atom(".idContinue"));
        }
        _ => {}
    }
    if let Some(range) = text.strip_prefix("any Unicode code point in the inclusive interval from ")
        && let Some((low, high)) = range.split_once(" to ")
        && let (Some(low), Some(high)) = (code_point(low), code_point(high))
    {
        return Ok(apply(".interval", vec![low, high]));
    }
    bail!("no such descriptive phrase: {text}")
}

/// A condition on a right-hand side.
fn only_if(text: &str) -> Result<Code> {
    if let Some(rest) = text.strip_prefix("the MV of |")
        && let Some((nt, condition)) = rest.split_once("| ")
    {
        let interval = |t: &str| t.split_once(" to ").map(|(a, b)| (atom(a), atom(b)));
        if let Some(n) = condition.strip_prefix("≤ ") {
            return Ok(apply(".valueAtMost", vec![name(nt), atom(n)]));
        }
        if let Some(n) = condition.strip_prefix("> ") {
            return Ok(apply(".valueAbove", vec![name(nt), atom(n)]));
        }
        for (words, head) in [
            ("is in the inclusive interval from ", ".valueIn"),
            ("is not in the inclusive interval from ", ".valueNotIn"),
        ] {
            if let Some((low, high)) = condition.strip_prefix(words).and_then(interval) {
                return Ok(apply(head, vec![name(nt), low, high]));
            }
        }
    }
    if let Some(rest) = text.strip_prefix("the CapturingGroupNumber of |")
        && let Some((nt, _)) = rest.split_once('|')
        && text.contains("≤ CountLeftCapturingParensWithin(the |Pattern| containing ")
    {
        return Ok(apply(".groupExists", vec![name(nt)]));
    }
    bail!("no such condition on a right-hand side: {text}")
}

pub fn production(production: &Production, named: &Named) -> Result<Code> {
    let kind = match production.colons.as_str() {
        ":" => ".syntactic",
        "::" => ".lexical",
        _ => ".numericString",
    };
    let alternatives = production
        .each()
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let guards = a
                .guards
                .iter()
                .map(|g| {
                    Ok(atom(format!("({}, {})", guard_mode(g.mode)?.flat(false), name(&g.param).flat(false))))
                })
                .collect::<Result<Vec<_>>>()?;
            let shown: &[Symbol] = if a.symbols == [Symbol::Empty] { &[] } else { &a.symbols };
            Ok(Code::Fields(vec![
                ("id", name(&alternative_id(&production.name, i))),
                ("guards", Code::List(guards)),
                ("symbols", symbols(shown, named)?),
            ]))
        })
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("in the production of {}", production.name))?;
    Ok(Code::Fields(vec![
        ("nt", name(&production.name)),
        ("kind", atom(kind)),
        ("params", Code::List(production.params.iter().map(|p| name(p)).collect())),
        ("alternatives", Code::List(alternatives)),
    ]))
}

// Terms

/// The number a text of the notation writes: its numerator and denominator.
fn rational(text: &str) -> Result<(String, u64)> {
    let (sign, digits) = match text.strip_prefix('-') {
        Some(digits) => ("-", digits),
        None => ("", text.strip_prefix('+').unwrap_or(text)),
    };
    let (whole, fraction) = digits.split_once('.').unwrap_or((digits, ""));
    let denominator = 10u64.checked_pow(u32::try_from(fraction.len())?).context("too many decimals")?;
    let numerator = format!("{whole}{fraction}");
    let numerator = if numerator.starts_with("0x") {
        numerator
    } else {
        let trimmed = numerator.trim_start_matches('0');
        if trimmed.is_empty() { "0".to_string() } else { trimmed.to_string() }
    };
    Ok((format!("{sign}{numerator}"), denominator))
}

fn integer(text: &str) -> Code {
    if text.starts_with('-') { atom(format!("({text})")) } else { atom(text) }
}

/// The name of a field. Those of a realm's [[Intrinsics]] have the names of the intrinsics,
/// `[[%Array%]]`, which are without percent signs everywhere else.
fn field_name(text: &str) -> Code {
    name(text.strip_prefix('%').and_then(|t| t.strip_suffix('%')).unwrap_or(text))
}

/// The primitives that take a grammar symbol.
const ON_SYMBOLS: &[&str] = &[
    "charactersOf",
    "nodesIn",
    "childOf",
    "closest",
    "codePointCountExcluding",
    "covered",
    "emptyNode",
    "enclosing",
    "itemsIn",
    "longestPrefix",
    "parse",
];

/// A value written out, when the term is one.
pub fn literal(term: &Term) -> Result<Option<Code>> {
    let Term::Node(head, parts) = term else { return Ok(None) };
    let text = parts.first().map_or("", Term::text);
    Ok(Some(match *head {
        "undefined" | "null" => atom(format!(".{head}")),
        "true" | "false" => apply(".bool", vec![atom(*head)]),
        "string" => apply(".string", vec![atom(format!("u%{}", quoted(text)))]),
        "enum" => apply(".enum", vec![name(text)]),
        "intrinsic" if text.starts_with("Symbol.") && text != "Symbol.prototype" => {
            apply(".symbol", vec![name(text)])
        }
        "intrinsic" => apply(".intrinsic", vec![name(text)]),
        "text" => apply(".text", vec![code_points(text)]),
        "terminal" => apply(".terminal", vec![code_points(text)]),
        "fieldname" => apply(".field", vec![name(text)]),
        "symbol" => apply(".nonterminal", vec![name(text)]),
        "algorithm" => apply(".algorithm", vec![name(text)]),
        "codeunit" => apply(".codeUnit", vec![atom(text)]),
        "codepoint" => apply(".codePoint", vec![atom(text.replace("U+", "0x"))]),
        "bigint" => apply(".bigint", vec![integer(text)]),
        "math" => match text {
            "+∞" => apply(".infinity", vec![boolean(false)]),
            "-∞" => apply(".infinity", vec![boolean(true)]),
            _ => {
                let (numerator, denominator) = rational(text)?;
                apply(".math", vec![integer(&numerator), atom(denominator.to_string())])
            }
        },
        "number" => {
            let number = match text {
                "NaN" => atom(".nan"),
                "+∞" => apply(".infinity", vec![boolean(false)]),
                "-∞" => apply(".infinity", vec![boolean(true)]),
                "-0" => atom(".negativeZero"),
                _ => {
                    let (numerator, denominator) = rational(text)?;
                    apply(".rational", vec![integer(&numerator), atom(denominator.to_string())])
                }
            };
            apply(".number", vec![number])
        }
        _ => return Ok(None),
    }))
}

/// The types that have a constructor of their own, and the kinds, by their names in the notation.
const TYPES: &[(&str, &str)] = &[
    ("Boolean", ".boolean"),
    ("String", ".string"),
    ("Symbol", ".symbol"),
    ("Number", ".number"),
    ("BigInt", ".bigint"),
    ("Object", ".object"),
    ("language value", ".kind .languageValue"),
    ("property key", ".kind .propertyKey"),
    ("array index", ".kind .arrayIndex"),
    ("Private Name", ".kind .privateName"),
    ("mathematical value", ".kind .mathematicalValue"),
    ("integer", ".kind .integer"),
    ("nonnegative integer", ".kind .nonNegativeInteger"),
    ("positive integer", ".kind .positiveInteger"),
    ("integral Number", ".kind .integralNumber"),
    ("nonnegative integral Number", ".kind .nonNegativeIntegralNumber"),
    ("nonnegative finite Number", ".kind .nonNegativeFiniteNumber"),
    ("Abstract Closure", ".kind .closure"),
    ("Job Abstract Closure", ".kind .jobClosure"),
    ("execution context", ".kind .executionContext"),
    ("ECMAScript code execution context", ".kind .executionContext"),
    (
        "nonnegative extended mathematical value",
        ".interval (.either [.kind .mathematicalValue, .lit (.infinity false)]) (.math 0 1) (.infinity false)",
    ),
    ("Synchronize event", ".record n%\"Synchronize\""),
    (
        "Shared Data Block event",
        ".either [.record n%\"ReadSharedMemory\", .record n%\"WriteSharedMemory\", .record n%\"ReadModifyWriteSharedMemory\"]",
    ),
    (
        "Memory event",
        ".either [.record n%\"ReadSharedMemory\", .record n%\"WriteSharedMemory\", .record n%\"ReadModifyWriteSharedMemory\", \
         .record n%\"Synchronize\", .record n%\"host-specific event\"]",
    ),
    ("Data Block", ".kind .dataBlock"),
    ("Shared Data Block", ".kind .sharedDataBlock"),
    ("byte value", ".kind .byte"),
    ("List", ".kind .list"),
    ("Record", ".kind .record"),
    ("Parse Node", ".kind .parseNode"),
    ("nonterminal instance", ".kind .nonterminalInstance"),
    ("grammar symbol", ".kind .grammarSymbol"),
    ("nonterminal", ".kind .nonterminal"),
    ("code unit", ".kind .codeUnit"),
    ("leading surrogate", ".kind .leadingSurrogate"),
    ("trailing surrogate", ".kind .trailingSurrogate"),
    ("code point", ".kind .codePoint"),
    ("source text", ".kind .sourceText"),
    ("algorithm steps", ".kind .algorithmSteps"),
    ("agent signifier", ".kind .agentSignifier"),
    ("internal slot name", ".kind .fieldName"),
    ("function object", ".kind .functionObject"),
    ("constructor", ".kind .constructor"),
    ("ECMAScript function object", ".kind .ecmaScriptFunction"),
    ("builtin function object", ".kind .builtinFunction"),
    ("bound function exotic object", ".kind .boundFunction"),
    ("ordinary object", ".kind .ordinaryObject"),
    ("extensible object", ".kind .extensibleObject"),
    ("ordinary extensible object", ".kind .ordinaryExtensibleObject"),
    ("Array", ".kind .array"),
    ("Array exotic object", ".kind .array"),
    ("String exotic object", ".kind .stringExotic"),
    ("arguments exotic object", ".kind .argumentsExotic"),
    ("TypedArray", ".kind .typedArray"),
    ("module namespace exotic object", ".kind .moduleNamespace"),
    ("Module Namespace Object", ".kind .moduleNamespace"),
    ("Proxy exotic object", ".kind .proxy"),
    ("immutable prototype exotic object", ".kind .immutablePrototype"),
    ("Promise", ".kind .promise"),
    ("Generator", ".kind .generator"),
    ("AsyncGenerator", ".kind .asyncGenerator"),
    ("IteratorResult", ".kind .iteratorResult"),
    ("FinalizationRegistry", ".kind .finalizationRegistry"),
    ("ForIn Iterator", ".withSlot n%\"RemainingKeys\""),
    ("property name", ".string"),
    ("finite time value", ".kind .integralNumber"),
    ("time value", ".either [.kind .integralNumber, .lit (.number .nan)]"),
    ("DataView", ".withSlot n%\"DataView\""),
    ("iterator object", ".object"),
    ("CharSet", ".kind .charSet"),
    ("character", ".kind .codePoint"),
    ("Record of intrinsics", ".kind .record"),
    ("Matcher", ".kind .closure"),
    ("MatcherContinuation", ".kind .closure"),
    ("RegExp instance", ".withSlot n%\"RegExpMatcher\""),
    ("WeakRef", ".withSlot n%\"WeakRefTarget\""),
    ("modification function", ".kind .closure"),
    ("Uint8Array", ".withSlot n%\"TypedArrayName\""),
    ("ArrayBuffer", ".withSlot n%\"ArrayBufferData\""),
    ("SharedArrayBuffer", ".withSlot n%\"ArrayBufferData\""),
    // The values of the column “Element Type” (§23.2, Table 67).
    (
        "TypedArray element type",
        ".either [.lit (.enum n%\"int8\"), .lit (.enum n%\"uint8\"), .lit (.enum n%\"uint8clamped\"), \
         .lit (.enum n%\"int16\"), .lit (.enum n%\"uint16\"), .lit (.enum n%\"int32\"), \
         .lit (.enum n%\"uint32\"), .lit (.enum n%\"bigint64\"), .lit (.enum n%\"biguint64\"), \
         .lit (.enum n%\"float16\"), .lit (.enum n%\"float32\"), .lit (.enum n%\"float64\")]",
    ),
];

/// Schemas whose names do not end in “Record”.
const SCHEMAS: &[&str] =
    &["Property Descriptor", "PrivateElement", "MatchState", "CaptureRange", "AsyncGeneratorRequest"];

/// The id of the lookup in a table by named columns: the one that is looked up, and that of the value, if
/// a step asks for one.
pub fn lookup(table: &str, from: &str, to: Option<&str>) -> String {
    match to {
        Some(to) => format!("{table}:{from}:{to}"),
        None => format!("{table}:{from}"),
    }
}

/// Shorthands by name: their parameters and steps.
pub type Shorthands<'a> = BTreeMap<&'a str, (Vec<&'a str>, &'a [Line])>;

/// Writes the notation's terms as Lean.
pub struct Writer<'a> {
    pub shorthands: Shorthands<'a>,
    pub alternatives: Alternatives,
    /// The early errors of the parts, by the alternative they are for.
    pub errors: BTreeMap<String, Vec<&'a Term>>,
    /// Names of types beside those of `TYPES`, with their Lean: a standard's own.
    pub types: &'a [(String, Term)],
    /// The operations that take a grammar symbol: `ParseText(_sourceText_, |Script|)`.
    pub on_symbols: BTreeSet<&'a str>,
}

/// Aliases replaced by expressions, to write a shorthand out.
fn replace(term: &Term, with: &BTreeMap<&str, &Term>) -> Term {
    match term {
        Term::Node("var", parts) => match with.get(parts[0].text()) {
            Some(value) => (*value).clone(),
            None => term.clone(),
        },
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|p| replace(p, with)).collect()),
        Term::List(parts) => Term::List(parts.iter().map(|p| replace(p, with)).collect()),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    }
}

fn replace_lines(lines: &[Line], with: &BTreeMap<&str, &Term>) -> Vec<Line> {
    lines
        .iter()
        .map(|l| Line { label: None, step: replace(&l.step, with), body: replace_lines(&l.body, with) })
        .collect()
}

/// A step's place, packed: 3.a.ii is `0x030102`.
fn path_of(path: &[usize]) -> Result<Code> {
    let mut out = String::from("0x");
    for digit in path {
        ensure!(*digit < 256, "more than 255 steps in a row");
        let _ = write!(out, "{digit:02X}");
    }
    Ok(atom(out))
}

/// The code of each part of a list.
fn each(list: &Term, code: impl Fn(&Term) -> Result<Code>) -> Result<Code> {
    Ok(Code::List(list.parts().iter().map(code).collect::<Result<_>>()?))
}

fn names(list: &Term) -> Code {
    Code::List(list.parts().iter().map(|n| name(n.text())).collect())
}

impl Writer<'_> {
    /// A goal symbol with grammatical parameters, `FormalParameters[+Yield, ~Await]`: a number has a
    /// bit for each parameter of the production.
    fn goal(&self, name_and_args: &str) -> Result<Code> {
        let (nt, args) = name_and_args.split_once('[').context("no parameters")?;
        let args = args.strip_suffix(']').context("no end of the parameters")?;
        let params = self.alternatives.params(nt)?;
        let mut bits = 0;
        let mut given = 0;
        for arg in args.split(", ") {
            let (sign, param) = arg.split_at(1);
            let at = params.iter().position(|p| p == param);
            let at = at.with_context(|| format!("`{nt}` has no parameter [{param}]"))?;
            match sign {
                "+" => bits |= 1 << at,
                "~" => {}
                _ => bail!("not an argument of a goal symbol: {arg}"),
            }
            given += 1;
        }
        ensure!(given == params.len(), "`{nt}` has {} parameters: {name_and_args}", params.len());
        Ok(apply(".goal", vec![name(nt), atom(bits.to_string())]))
    }

    pub fn expr(&self, term: &Term) -> Result<Code> {
        if let Term::Node("symbol", parts) = term
            && parts[0].text().contains('[')
        {
            return Ok(apply(".lit", vec![self.goal(parts[0].text())?]));
        }
        if let Some(literal) = literal(term)? {
            return Ok(apply(".lit", vec![literal]));
        }
        let Term::Node(head, parts) = term else { bail!("not an expression: {term:?}") };
        let text = |i: usize| parts[i].text();
        let expr = |i: usize| self.expr(&parts[i]);
        let exprs = |i: usize| each(&parts[i], |t| self.expr(t));
        // The nodes of a nonterminal in a tree: its arguments are those that the tree has there.
        if let Term::Node("prim", _) = term
            && ON_SYMBOLS.contains(&text(0))
            && let [Term::Node("symbol", symbol), rest @ ..] = parts[1].parts()
        {
            let nt = symbol[0].text().split('[').next().unwrap_or_default();
            let rest = rest.iter().map(|term| self.expr(term)).collect::<Result<Vec<_>>>()?;
            let args = [apply(".lit", vec![apply(".nonterminal", vec![name(nt)])])].into_iter().chain(rest);
            return Ok(apply(".prim", vec![atom(format!(".{}", text(0))), Code::List(args.collect())]));
        }
        // A grammar symbol is no Parse Node: `|X|` there would be a part that was not found.
        let symbols = parts.iter().chain(parts.last().map_or(&[][..], |args| args.parts()));
        let takes_symbols = match *head {
            "sdo" => text(0) == "Contains",
            "call" => self.on_symbols.contains(text(0)),
            "prim" => ON_SYMBOLS.contains(&text(0)),
            "find" | "list" | "record" => true,
            _ => false,
        };
        if !takes_symbols && let Some(symbol) = symbols.into_iter().find(|t| t.is("symbol")) {
            bail!("|{}| is no part of the rule's production: {term:?}", symbol.parts()[0].text());
        }
        Ok(match *head {
            "var" => apply(".var", vec![name(text(0))]),
            "this" => atom(".thisValue"),
            "newtarget" => atom(".newTarget"),
            "node" | "thisnode" => atom(".thisNode"),
            "child" => {
                let occurrence: usize = if text(1).is_empty() { 1 } else { text(1).parse()? };
                apply(".child", vec![name(text(0)), atom((occurrence - 1).to_string())])
            }
            "list" => apply(".list", vec![exprs(0)?]),
            "record" => {
                let fields = parts[1].parts().iter().map(|f| name(f.parts()[0].text())).collect();
                let values = each(&parts[1], |f| self.expr(&f.parts()[1]))?;
                apply(".record", vec![name(text(0)), Code::List(fields), values])
            }
            "field" => apply(".field", vec![expr(0)?, field_name(text(1))]),
            "index" => apply(".index", vec![expr(0)?, expr(1)?]),
            "call" => apply(".call", vec![name(text(0)), exprs(1)?]),
            "method" => apply(".method", vec![expr(0)?, name(text(1)), exprs(2)?]),
            "internal" => apply(".internalMethod", vec![expr(0)?, name(text(1)), exprs(2)?]),
            "apply" => apply(".apply", vec![expr(0)?, exprs(1)?]),
            "sdo" => apply(".sdo", vec![name(text(0)), expr(1)?, exprs(2)?]),
            // “the _to_ in the row whose _from_ is _key_”: the lookup by those columns.
            "prim" if text(0) == "tableValue" && parts[1].parts().len() == 4 => {
                let [table, from, key, to] = parts[1].parts() else { unreachable!("four were counted") };
                let named = |t: &Term| t.parts()[0].text().to_string();
                let id = lookup(&named(table), &named(from), Some(&named(to)));
                let table = apply(".lit", vec![apply(".enum", vec![name(&id)])]);
                apply(".prim", vec![atom(".tableValue"), Code::List(vec![table, self.expr(key)?])])
            }
            "prim" => apply(".prim", vec![atom(format!(".{}", text(0))), exprs(1)?]),
            "try" => apply(".returnIfAbrupt", vec![expr(0)?]),
            "bang" => apply(".mustBeNormal", vec![expr(0)?]),
            "find" => apply(".find", vec![name(text(0)), expr(1)?, self.cond(&parts[2])?]),
            _ => bail!("no expression `{head}`"),
        })
    }

    pub fn cond(&self, term: &Term) -> Result<Code> {
        let Term::Node(head, parts) = term else { bail!("not a condition: {term:?}") };
        let text = |i: usize| parts[i].text();
        let expr = |i: usize| self.expr(&parts[i]);
        let exprs = |i: usize| each(&parts[i], |t| self.expr(t));
        let cond = |i: usize| self.cond(&parts[i]);
        let conds = |i: usize| each(&parts[i], |t| self.cond(t));
        // It would always be false: the text of the node is what can be a String.
        let is_node = |term: &Term| term.is("child") || term.is("thisnode");
        let others = parts
            .get(1)
            .map_or(&[][..], |other| if other.is("string") { &parts[1..2] } else { other.parts() });
        if matches!(*head, "is" | "isoneof")
            && is_node(&parts[0])
            && others.iter().any(|term| term.is("string"))
        {
            bail!("a Parse Node is compared with a String: {term:?}");
        }
        Ok(match *head {
            "is" => apply(".is", vec![expr(0)?, expr(1)?]),
            "isoneof" => apply(".isOneOf", vec![expr(0)?, exprs(1)?]),
            "isa" => apply(".isA", vec![expr(0)?, self.ty(&parts[1])?]),
            "compare" => apply(".compare", vec![atom(format!(".{}", text(0))), expr(1)?, expr(2)?]),
            "not" => apply(".not", vec![cond(0)?]),
            "and" => apply(".and", vec![conds(0)?]),
            "or" => apply(".or", vec![conds(0)?]),
            "implies" => apply(".implies", vec![cond(0)?, cond(1)?]),
            "present" => apply(".isPresent", vec![expr(0)?]),
            "pred" if text(0) == "hasParameter" && parts[1].parts().len() != 2 => {
                bail!("a parameter of a production outside its early errors")
            }
            "hasfield" => apply(".hasField", vec![expr(0)?, field_name(text(1))]),
            "hasslot" => apply(".hasSlot", vec![expr(0)?, name(text(1))]),
            "hasmethod" => apply(".hasInternalMethod", vec![expr(0)?, name(text(1))]),
            "contains" => apply(".contains", vec![expr(0)?, expr(1)?]),
            "some" => apply(".exists_", vec![name(text(0)), expr(1)?, cond(2)?]),
            "every" => apply(".forall_", vec![name(text(0)), expr(1)?, cond(2)?]),
            "one" => apply(".existsOne", vec![name(text(0)), expr(1)?, cond(2)?]),
            "pred" if text(0) == "isInTable" && parts[1].parts().len() == 3 => {
                let [table, from, key] = parts[1].parts() else { unreachable!("three were counted") };
                let id = lookup(table.parts()[0].text(), from.parts()[0].text(), None);
                let table = apply(".lit", vec![apply(".enum", vec![name(&id)])]);
                apply(".pred", vec![atom(".isInTable"), Code::List(vec![table, self.expr(key)?])])
            }
            // “the enclosing |X| has a [P] parameter”
            "pred" if text(0) == "hasParameter" && parts[1].parts()[0].is("symbol") => {
                let [around, param] = parts[1].parts() else { bail!("not a parameter: {term:?}") };
                let (nt, param) = (around.parts()[0].text(), param.parts()[0].text());
                let at = self.alternatives.params(nt)?.iter().position(|p| p == param);
                let at = at.with_context(|| format!("`{nt}` has no parameter [{param}]"))?;
                let around = apply(
                    ".prim",
                    vec![atom(".enclosing"), Code::List(vec![self.expr(around)?, atom(".thisNode")])],
                );
                let at = apply(".lit", vec![apply(".math", vec![atom(at.to_string()), atom("1")])]);
                apply(".pred", vec![atom(".hasParameter"), Code::List(vec![around, at])])
            }
            "pred" => apply(".pred", vec![atom(format!(".{}", text(0))), exprs(1)?]),
            "derives" => {
                let patterns = parts[1].parts().iter().map(|text| self.alternatives.patterns(text.text()));
                let patterns = patterns.collect::<Result<Vec<_>>>()?.concat();
                apply(".isInstanceOf", vec![expr(0)?, Code::List(patterns)])
            }
            _ => bail!("no condition `{head}`"),
        })
    }

    pub fn ty(&self, term: &Term) -> Result<Code> {
        let Term::Node(head, parts) = term else { bail!("not a type: {term:?}") };
        let text = |i: usize| parts[i].text();
        let ty = |i: usize| self.ty(&parts[i]);
        Ok(match *head {
            "tany" => atom(".any"),
            "tname" => {
                let words = text(0);
                let known = TYPES.iter().find(|(n, _)| *n == words);
                if let Some((_, meaning)) = self.types.iter().find(|(n, _)| n == words) {
                    self.ty(meaning)?
                } else if let Some((_, code)) = known {
                    match code.split_once(' ') {
                        Some((head, arg)) => apply(head, vec![atom(arg)]),
                        None => atom(*code),
                    }
                } else if let Some(error) = words.strip_suffix("Error object") {
                    apply(".errorObject", vec![name(&format!("{error}Error"))])
                } else if words.ends_with(" Record") || SCHEMAS.contains(&words) {
                    apply(".record", vec![name(words)])
                } else {
                    bail!("no type `{words}`")
                }
            }
            "tnode" => apply(".node", vec![name(text(0))]),
            "tvalue" => match parts[0] {
                Term::Node("undefined", _) => atom(".undefined"),
                Term::Node("null", _) => atom(".null"),
                _ => {
                    let value =
                        literal(&parts[0])?.with_context(|| format!("not a value: {:?}", parts[0]))?;
                    apply(".lit", vec![value])
                }
            },
            "tlist" => apply(".listOf", vec![ty(0)?]),
            "tnonempty" => apply(".nonEmptyListOf", vec![ty(0)?]),
            "tcompletion" => {
                let kind = match text(0) {
                    kind @ ("normal" | "abrupt") => format!(".{kind}"),
                    kind => format!(".{kind}_"),
                };
                apply(".completion", vec![atom(kind), ty(1)?])
            }
            "teither" => apply(".either", vec![each(&parts[0], |t| self.ty(t))?]),
            "trecord" => {
                let fields = parts[0].parts().iter().map(|f| name(f.parts()[0].text())).collect();
                let types = each(&parts[0], |f| self.ty(&f.parts()[1]))?;
                apply(".recordWith", vec![Code::List(fields), types])
            }
            // What it takes and returns is for the generator to compare (`closures.rs`).
            "tclosure" => apply(".kind", vec![atom(".closure")]),
            "tslot" => apply(".withSlot", vec![name(text(1))]),
            "texcept" => apply(".butNot", vec![ty(0)?, ty(1)?]),
            // The value that it has at first is said beside it.
            "tdefault" => ty(0)?,
            // An integer from the value of another field on: that field is said beside it, too.
            "tfrom" => ty(0)?,
            "tinterval" => {
                let bound = |t: &Term| literal(t)?.with_context(|| format!("not a bound: {t:?}"));
                apply(".interval", vec![ty(0)?, bound(&parts[1])?, bound(&parts[2])?])
            }
            // An integer below 86400000 is at most 86399999.
            "tbelow" => {
                let number = parts[2].parts().first().map(Term::text).unwrap_or_default();
                let below: i128 = number.parse().with_context(|| format!("not a bound: {:?}", parts[2]))?;
                let Term::Node(kind @ ("math" | "number"), _) = &parts[2] else { bail!("not a bound") };
                let last = Term::Node(kind, vec![Term::word((below - 1).to_string())]);
                self.ty(&Term::node("tinterval", vec![parts[0].clone(), parts[1].clone(), last]))?
            }
            _ => bail!("no type `{head}`"),
        })
    }

    pub fn param(&self, term: &Term) -> Result<Code> {
        let parts = term.parts();
        let mut fields = vec![("name", name(parts[1].text()))];
        if parts[0].text() != "required" {
            fields.push(("mode", atom(format!(".{}", parts[0].text()))));
        }
        if let Some(kind) = parts.get(2)
            && !kind.is("tany")
        {
            fields.push(("type", self.ty(kind)?));
        }
        Ok(Code::Fields(fields))
    }

    /// An early error rule. “The Early Error rules for A : B are applied” are those rules.
    pub fn early(&self, term: &Term) -> Result<Vec<Code>> {
        Ok(vec![match (term, term.parts()) {
            (Term::Node("error", _), [condition]) => apply(".syntaxErrorIf", vec![self.cond(condition)?]),
            (Term::Node("mustcover", _), [node, nt]) => {
                apply(".mustCover", vec![self.expr(node)?, name(nt.text())])
            }
            (Term::Node("rulesof", _), [alternative]) => {
                // They are the same for all alternatives that the text can mean.
                let cases = self.alternatives.cases(&grammar::productions(&[alternative.text()])?)?;
                let case = &cases.first().context("early errors of nothing")?.alternative;
                let rules = self.errors.get(case);
                let rules = rules.with_context(|| format!("no early errors for {case}"))?;
                return Ok(rules.iter().map(|r| self.early(r)).collect::<Result<Vec<_>>>()?.concat());
            }
            (Term::Node("when", _), [condition, rule]) => {
                let condition = self.cond(condition)?;
                let rules = self.early(rule)?.into_iter();
                return Ok(rules.map(|r| apply(".when", vec![condition.clone(), r])).collect());
            }
            (Term::Node(UNTRANSCRIBED, _), []) => atom(".untranscribed"),
            _ => bail!("not an early error: {term:?}"),
        }])
    }

    /// What an algorithm with these steps does.
    pub fn body(&self, lines: &[Line]) -> Result<Code> {
        Ok(match untranscribed(lines) {
            true => atom(".untranscribed"),
            false => apply(".steps", vec![self.lines(lines, &[])?]),
        })
    }

    /// The steps under the place `path`, in a row. An “else” belongs to the “if” before it.
    pub fn lines(&self, lines: &[Line], path: &[usize]) -> Result<Code> {
        self.numbered(lines, &|i| under(path, i))
    }

    /// Steps, with the place of each by its position among them, from 1.
    fn numbered(&self, lines: &[Line], place: &dyn Fn(usize) -> Vec<usize>) -> Result<Code> {
        let is_else =
            |line: &Line| matches!(line.step, Term::Node("elseif" | "elseifthen" | "else" | "elsedo", _));
        let mut out: Vec<Code> = Vec::new();
        let mut i = 0;
        while i < lines.len() {
            ensure!(!is_else(&lines[i]), "an “else” without “if”");
            let more = lines[i + 1..].iter().take_while(|line| is_else(line)).count();
            let end = i + 1 + more;
            match lines[i].step {
                Term::Node("if" | "ifthen", _) => out.push(self.branches(&lines[i..end], place, i + 1)?),
                _ => {
                    ensure!(more == 0, "an “else” after something that is no “if”");
                    out.extend(self.step(&lines[i].step, &lines[i].body, &place(i + 1))?);
                }
            }
            i = end;
        }
        Ok(Code::List(out))
    }

    /// An “if” with the “else”s after it, the first of them the step `at`.
    fn branches(&self, lines: &[Line], place_of: &dyn Fn(usize) -> Vec<usize>, at: usize) -> Result<Code> {
        let (first, rest) = lines.split_first().context("a branch")?;
        let place = place_of(at);
        let yes = |then: Option<&Term>| match then {
            Some(then) => self.inline(then, &place),
            None => self.lines(&first.body, &place),
        };
        let (condition, yes) = match (&first.step, first.step.parts()) {
            (Term::Node("if" | "elseif", _), [condition]) => (condition, yes(None)?),
            (Term::Node("ifthen" | "elseifthen", _), [condition, then]) => (condition, yes(Some(then))?),
            (Term::Node("else", _), _) => return yes(None),
            (Term::Node("elsedo", _), [then]) => return yes(Some(then)),
            _ => bail!("not a branch: {:?}", first.step),
        };
        let no = match rest.first().map(|line| &line.step) {
            None => Code::List(vec![]),
            Some(Term::Node("else" | "elsedo", _)) => {
                ensure!(rest.len() == 1, "something after “else”");
                self.branches(rest, place_of, at + 1)?
            }
            Some(_) => Code::List(vec![self.branches(rest, place_of, at + 1)?]),
        };
        Ok(apply(".if_", vec![path_of(&place)?, self.cond(condition)?, yes, no]))
    }

    /// The steps on the same line as a condition.
    fn inline(&self, step: &Term, path: &[usize]) -> Result<Code> {
        Ok(Code::List(self.step(step, &[], &under(path, 0))?))
    }

    /// A step at `path` with the steps under it. A shorthand can be several steps.
    fn step(&self, term: &Term, body: &[Line], path: &[usize]) -> Result<Vec<Code>> {
        let Term::Node(head, parts) = term else { bail!("not a step: {term:?}") };
        let expr = |i: usize| self.closure(&parts[i], body, path);
        let one = |head: &str, mut args: Vec<Code>| {
            args.insert(0, path_of(path)?);
            Ok::<_, anyhow::Error>(vec![apply(head, args)])
        };
        match *head {
            // “the operation associated with _opText_ in the following table”: one test for each row.
            "let" if parts[1].is("lookup") => {
                let (rows, key) = (&parts[1].parts()[0], self.expr(&parts[1].parts()[1])?);
                let mut steps = one(".assert", vec![apply(".or", vec![Code::List(vec![])])])?;
                for row in rows.parts().iter().rev() {
                    let is = apply(".is", vec![key.clone(), self.expr(&row.parts()[0])?]);
                    let value = one(".let_", vec![name(parts[0].text()), self.expr(&row.parts()[1])?])?;
                    steps = one(".if_", vec![is, Code::List(value), Code::List(steps)])?;
                }
                Ok(steps)
            }
            // “a List consisting of each _r_ of _xs_ such that …”: a new List with those appended.
            "let" if parts[1].is("filter") => {
                let [element, all, condition] = parts[1].parts() else {
                    bail!("not a choice: {:?}", parts[1])
                };
                let (list, element) = (name(parts[0].text()), name(element.text()));
                let var = |of: &Code| apply(".var", vec![of.clone()]);
                let add = Code::List(vec![var(&element), var(&list)]);
                let add = Code::List(one(".act", vec![atom(".append"), add])?);
                let test = one(".if_", vec![self.cond(condition)?, add, Code::List(vec![])])?;
                let mut steps = one(".let_", vec![list, apply(".list", vec![Code::List(vec![])])])?;
                steps.extend(one(".forEach", vec![element, self.expr(all)?, Code::List(test)])?);
                Ok(steps)
            }
            "let" => one(".let_", vec![name(parts[0].text()), expr(1)?]),
            "lets" => one(".lets", vec![names(&parts[0]), expr(1)?]),
            "set" => {
                // An internal method and a component of an execution context are set by an action.
                if let (Term::Node("field", target), Term::Node("algorithm", _)) = (&parts[0], &parts[1]) {
                    let field = apply(".lit", vec![apply(".field", vec![name(target[1].text())])]);
                    let args = Code::List(vec![self.expr(&target[0])?, field, expr(1)?]);
                    return one(".act", vec![atom(".setInternalMethod"), args]);
                }
                if let Term::Node("prim", target) = &parts[0]
                    && target[0].text() == "component"
                {
                    let [context, component] = target[1].parts() else { bail!("a component of a context") };
                    let args = Code::List(vec![self.expr(context)?, self.expr(component)?, expr(1)?]);
                    return one(".act", vec![atom(".setComponent"), args]);
                }
                one(".set", vec![expr(0)?, expr(1)?])
            }
            "return" => one(".return_", vec![expr(0)?]),
            "perform" => one(".perform", vec![expr(0)?]),
            "assert" => one(".assert", vec![self.cond(&parts[0])?]),
            "claim" => one(".claim", vec![]),
            "note" => one(".note", vec![]),
            "break" => one(".break_", vec![]),
            "continue" => one(".continue_", vec![]),
            "throw" => one(".throw_", vec![name(parts[0].text())]),
            "act" => {
                let args = each(&parts[1], |t| self.closure(t, body, path))?;
                one(".act", vec![atom(format!(".{}", parts[0].text())), args])
            }
            "steps" => {
                let mut out = Vec::new();
                for step in parts[0].parts() {
                    out.extend(self.step(step, &[], path)?);
                }
                Ok(out)
            }
            "expand" => {
                let shorthand = parts[0].text();
                let (params, steps) =
                    self.shorthands.get(shorthand).with_context(|| format!("no shorthand `{shorthand}`"))?;
                let args = parts[1].parts();
                ensure!(params.len() == args.len(), "`{shorthand}` takes {} arguments", params.len());
                let with = params.iter().copied().zip(args).collect();
                match self.lines(&replace_lines(steps, &with), path)? {
                    Code::List(out) => Ok(out),
                    _ => bail!("steps are a list"),
                }
            }
            "ifthenelse" => one(
                ".if_",
                vec![self.cond(&parts[0])?, self.inline(&parts[1], path)?, self.inline(&parts[2], path)?],
            ),
            "ifthen" => {
                one(".if_", vec![self.cond(&parts[0])?, self.inline(&parts[1], path)?, Code::List(vec![])])
            }
            "while" => one(".while_", vec![self.cond(&parts[0])?, self.lines(body, path)?]),
            "until" => one(".until_", vec![self.cond(&parts[0])?, self.lines(body, path)?]),
            "repeat" => one(".repeat_", vec![self.lines(body, path)?]),
            // “Perform the following substeps in an implementation-defined order”: in the order they
            // have in the text, which is one of them.
            "anyorder" => match self.lines(body, path)? {
                Code::List(out) => Ok(out),
                _ => bail!("steps are a list"),
            },
            SEVERAL => match self.numbered(body, &|_| path.to_vec())? {
                Code::List(out) => Ok(out),
                _ => bail!("steps are a list"),
            },
            "foreach" => {
                one(".forEach", vec![name(parts[0].text()), self.expr(&parts[1])?, self.lines(body, path)?])
            }
            // “the value that _x_ corresponds to in” a table with steps for each type: a test for each.
            "bytype" => {
                let mut tests = Vec::new();
                for (i, case) in body.iter().enumerate() {
                    let Term::Node("case", kind) = &case.step else { bail!("not a case: {:?}", case.step) };
                    let test = match kind[0].text() {
                        "Undefined" => ("is", Term::node("undefined", vec![])),
                        "Null" => ("is", Term::node("null", vec![])),
                        name => ("isa", Term::node("tname", vec![Term::word(name)])),
                    };
                    let test = self.cond(&Term::node(test.0, vec![parts[0].clone(), test.1]))?;
                    let place = under(path, i + 1);
                    let steps = self.lines(&case.body, &place)?;
                    tests.push(apply(".if_", vec![path_of(&place)?, test, steps, Code::List(vec![])]));
                }
                Ok(tests)
            }
            // “For each _x_ of _xs_, set …”, on one line.
            "foreachdo" => one(
                ".forEach",
                vec![name(parts[0].text()), self.expr(&parts[1])?, self.inline(&parts[2], path)?],
            ),
            // “For each _x_ of _xs_, whose …:” passes over the others.
            "foreachif" => {
                let others = apply(".not", vec![self.cond(&parts[2])?]);
                let go_on = Code::List(one(".continue_", vec![])?);
                let test = one(".if_", vec![others, go_on, Code::List(vec![])])?;
                let body = self.lines_after(test, body, path)?;
                one(".forEach", vec![name(parts[0].text()), self.expr(&parts[1])?, body])
            }
            // “For each _key_ → _value_ of _map_:” goes over the pairs.
            "foreachpair" => {
                let (key, value) = (name(parts[0].text()), name(parts[1].text()));
                let pair = apply(".var", vec![key.clone()]);
                let pairs = apply(".prim", vec![atom(".entries"), Code::List(vec![self.expr(&parts[2])?])]);
                let both = one(".lets", vec![Code::List(vec![key.clone(), value]), pair])?;
                one(".forEach", vec![key, pairs, self.lines_after(both, body, path)?])
            }
            // “… If this throws an exception _e_:”: _e_ is what was returned, then what it holds.
            "ifthrows" => {
                let e = name(parts[1].text());
                let var = apply(".var", vec![e.clone()]);
                let thrown = apply(".completion", vec![atom(".throw_"), atom(".any")]);
                let value = apply(".field", vec![var.clone(), name("Value")]);
                let take = one(".set", vec![var.clone(), value])?;
                let mut steps = one(".let_", vec![e, expr(0)?])?;
                let test = apply(".isA", vec![var, thrown]);
                let yes = self.lines_after(take, body, path)?;
                steps.extend(one(".if_", vec![test, yes, Code::List(vec![])])?);
                Ok(steps)
            }
            _ => bail!("no step `{head}`"),
        }
    }

    /// Some steps and the ones under a line after them.
    fn lines_after(&self, mut first: Vec<Code>, body: &[Line], path: &[usize]) -> Result<Code> {
        match self.lines(body, path)? {
            Code::List(more) => first.extend(more),
            _ => bail!("steps are a list"),
        }
        Ok(Code::List(first))
    }

    /// An expression of a step. The steps of a closure are the ones under the step.
    fn closure(&self, term: &Term, body: &[Line], path: &[usize]) -> Result<Code> {
        let within = |t: &Term| self.closure(t, body, path);
        let (head, parts) = match term {
            Term::Node(head @ ("closure" | "jobclosure"), parts) => (head, parts),
            // A closure given to an operation: “… add the following steps to it:”
            Term::Node("call", parts) => {
                return Ok(apply(".call", vec![name(parts[0].text()), each(&parts[1], within)?]));
            }
            Term::Node("try", parts) => return Ok(apply(".returnIfAbrupt", vec![within(&parts[0])?])),
            Term::Node("bang", parts) => return Ok(apply(".mustBeNormal", vec![within(&parts[0])?])),
            _ => return self.expr(term),
        };
        let params = each(&parts[0], |p| self.param(p))?;
        let steps = self.lines(body, path)?;
        Ok(apply(".closure", vec![boolean(*head == "jobclosure"), params, names(&parts[1]), steps]))
    }
}

/// The place of step `at` under a place.
fn under(path: &[usize], at: usize) -> Vec<usize> {
    path.iter().copied().chain([at]).collect()
}
