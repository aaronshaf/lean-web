//! What a script of the core suite expects of the values that a call gives, read without Lean: the numbers here are Rust's own, so that a mistake in
//! how Lean reads them shows (spec 016 FR8).

use anyhow::{Context as _, Result, bail, ensure};

use crate::script::Node;

/// What a value has to be.
#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    /// The type and the bits, as Lean writes them.
    Exactly(String),
    /// A NaN of a type, of any sign: the canonical one, or one whose first bit of the payload is set.
    Nan {
        bits: u32,
        canonical: bool,
    },
    /// Each lane of a vector, the first one lowest: so many bits, and what is in them.
    Lanes(u32, Vec<Lane>),
    /// A reference of a kind, whatever it refers to.
    Kind(&'static str),
    Either(Vec<Pattern>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lane {
    Bits(u64),
    Nan { canonical: bool },
}

/// The kinds of references that are written without what they refer to, and how Lean's answers for them begin.
const KINDS: &[(&str, &[&str])] = &[
    ("ref.func", &["ref.func"]),
    ("ref.extern", &["ref.extern"]),
    ("ref.exn", &["ref.exn"]),
    ("ref.i31", &["ref.i31"]),
    ("ref.struct", &["ref.struct"]),
    ("ref.array", &["ref.array"]),
    ("ref.eq", &["ref.i31", "ref.struct", "ref.array"]),
    ("ref.any", &["ref.i31", "ref.struct", "ref.array", "ref.host"]),
    ("ref.null", &["ref.null"]),
    ("ref", &["ref.func", "ref.extern", "ref.exn", "ref.i31", "ref.struct", "ref.array", "ref.host"]),
];

pub fn pattern(node: &Node) -> Result<Pattern> {
    let list = node.list().context("a pattern is in brackets")?;
    let (word, rest) = list.split_first().context("an empty pattern")?;
    let word = word.word().context("a pattern begins with a word")?;
    let words: Vec<&str> = rest.iter().filter_map(Node::word).collect();
    Ok(match word {
        "either" => Pattern::Either(rest.iter().map(pattern).collect::<Result<_>>()?),
        "i32.const" => Pattern::Exactly(format!("i32:{}", integer(one(&words)?, 32)?)),
        "i64.const" => Pattern::Exactly(format!("i64:{}", integer(one(&words)?, 64)?)),
        "f32.const" | "f64.const" => {
            let bits = if word.starts_with("f32") { 32 } else { 64 };
            match float(one(&words)?, bits)? {
                Lane::Bits(n) => Pattern::Exactly(format!("f{bits}:{n}")),
                Lane::Nan { canonical } => Pattern::Nan { bits, canonical },
            }
        }
        "v128.const" => {
            let (shape, lanes) = words.split_first().context("a vector without a shape")?;
            let (of, count) = shape.split_once('x').context("a shape")?;
            let bits: u32 = of[1..].parse()?;
            ensure!(lanes.len() == count.parse::<usize>()?, "{} lanes for {shape}", lanes.len());
            let lane = |text: &&str| match of.starts_with('f') {
                true => float(text, bits),
                false => Ok(Lane::Bits(integer(text, bits)?)),
            };
            Pattern::Lanes(bits, lanes.iter().map(lane).collect::<Result<_>>()?)
        }
        "ref.extern" | "ref.host" if words.len() == 1 => {
            Pattern::Exactly(format!("{word}:{}", integer(words[0], 32)?))
        }
        _ => {
            let kind = KINDS
                .iter()
                .find(|(kind, _)| *kind == word)
                .with_context(|| format!("the pattern {word}"))?;
            Pattern::Kind(kind.0)
        }
    })
}

impl Pattern {
    /// Whether the value that Lean wrote is one.
    pub fn is(&self, value: &str) -> bool {
        let number = |prefix: &str| value.strip_prefix(prefix).and_then(|n| n.parse::<u128>().ok());
        match self {
            Pattern::Exactly(expected) => value == expected,
            Pattern::Nan { bits, canonical } => number(&format!("f{bits}:"))
                .and_then(|n| u64::try_from(n).ok())
                .is_some_and(|n| is_nan(n, *bits, *canonical)),
            Pattern::Lanes(bits, lanes) => number("v128:").is_some_and(|n| {
                lanes.iter().enumerate().all(|(i, lane)| {
                    let mask = (1u128 << bits) - 1;
                    let here = (n >> (i as u32 * bits)) & mask;
                    match lane {
                        Lane::Bits(expected) => here == u128::from(*expected),
                        Lane::Nan { canonical } => {
                            u64::try_from(here).is_ok_and(|n| is_nan(n, *bits, *canonical))
                        }
                    }
                })
            }),
            Pattern::Kind(kind) => {
                let begins = KINDS.iter().filter(|(name, _)| name == kind).flat_map(|(_, begins)| *begins);
                begins.into_iter().any(|begin| value == *begin || value.starts_with(&format!("{begin}:")))
            }
            Pattern::Either(patterns) => patterns.iter().any(|pattern| pattern.is(value)),
        }
    }
}

fn one<'a>(words: &[&'a str]) -> Result<&'a str> {
    let [word] = words else { bail!("{} words for a number", words.len()) };
    Ok(word)
}

/// How many bits the significand has, without the one that is not written.
fn significand(bits: u32) -> u32 {
    if bits == 32 { 23 } else { 52 }
}

fn is_nan(n: u64, bits: u32, canonical: bool) -> bool {
    let m = significand(bits);
    let quiet = 1u64 << (m - 1);
    let payload = n & ((1u64 << m) - 1);
    let exponent = (n >> m) & ((1u64 << (bits - 1 - m)) - 1);
    let is_nan = exponent == (1u64 << (bits - 1 - m)) - 1;
    is_nan && if canonical { payload == quiet } else { payload & quiet != 0 }
}

/// The bits of an integer.
pub fn integer(text: &str, bits: u32) -> Result<u64> {
    let digits = text.replace('_', "");
    let (negative, digits) = match digits.strip_prefix(['-', '+']) {
        Some(rest) => (digits.starts_with('-'), rest.to_string()),
        None => (false, digits),
    };
    let n = match digits.strip_prefix("0x") {
        Some(hexadecimal) => u64::from_str_radix(hexadecimal, 16)?,
        None => digits.parse()?,
    };
    let mask = if bits == 64 { u64::MAX } else { (1 << bits) - 1 };
    ensure!(n <= mask, "{text} is no number of {bits} bits");
    Ok(if negative { n.wrapping_neg() & mask } else { n })
}

/// The bits of a floating-point number, or that it is some NaN.
pub fn float(text: &str, bits: u32) -> Result<Lane> {
    let plain = text.replace('_', "");
    let (negative, rest) = match plain.strip_prefix(['-', '+']) {
        Some(rest) => (plain.starts_with('-'), rest),
        None => (false, plain.as_str()),
    };
    let m = significand(bits);
    let exponents = ((1u64 << (bits - 1 - m)) - 1) << m;
    let magnitude = match rest {
        "nan:canonical" => return Ok(Lane::Nan { canonical: true }),
        "nan:arithmetic" => return Ok(Lane::Nan { canonical: false }),
        "inf" => exponents,
        "nan" => exponents | 1 << (m - 1),
        _ => match rest.strip_prefix("nan:0x") {
            Some(payload) => exponents | u64::from_str_radix(payload, 16)?,
            None => match rest.strip_prefix("0x") {
                Some(hexadecimal) => from_hexadecimal(hexadecimal, bits)?,
                None if bits == 32 => u64::from(rest.parse::<f32>()?.to_bits()),
                None => rest.parse::<f64>()?.to_bits(),
            },
        },
    };
    Ok(Lane::Bits(magnitude | if negative { 1 << (bits - 1) } else { 0 }))
}

/// The bits of a hexadecimal number, rounded to the nearest one, and to the even one of two that are as near.
fn from_hexadecimal(text: &str, bits: u32) -> Result<u64> {
    let (digits, exponent) = match text.split_once(['p', 'P']) {
        Some((digits, exponent)) => (digits, exponent.parse::<i64>()?),
        None => (text, 0),
    };
    let (whole, part) = digits.split_once('.').unwrap_or((digits, ""));
    let mut exponent = exponent - 4 * i64::try_from(part.len())?;
    let all = format!("{whole}{part}");
    let all = all.trim_start_matches('0');
    if all.is_empty() {
        return Ok(0);
    }
    // More digits than fit only say whether there is something behind.
    let (kept, behind) = all.split_at(all.len().min(28));
    exponent += 4 * i64::try_from(behind.len())?;
    let mut n = u128::from_str_radix(kept, 16)? << 1 | u128::from(behind.chars().any(|c| c != '0'));
    exponent -= 1;
    // The number is `n * 2 ^ exponent`. Its last bit has the place `last`.
    let m = i64::from(significand(bits));
    let bias = (1i64 << (i64::from(bits) - 2 - m)) - 1;
    let top = exponent + i64::from(127 - n.leading_zeros());
    let last = (top - m).max(1 - bias - m);
    let down = last - exponent;
    if down > 0 {
        // So far below the last bit that nothing of it is left.
        if down >= 128 {
            return Ok(0);
        }
        let half = 1u128 << (down - 1);
        let rest = n & ((1u128 << down) - 1);
        n >>= down;
        if rest > half || rest == half && n & 1 == 1 {
            n += 1;
        }
    } else {
        n <<= -down;
    }
    // Without the bit that is not written, a carry goes into the exponent by itself.
    let field = u64::try_from(last + m + bias - 1)?;
    Ok((field << m) + u64::try_from(n)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::script::read;

    fn of(text: &str) -> Pattern {
        pattern(&read(text.as_bytes()).unwrap()[0]).unwrap()
    }

    /// spec 016 FR8: numbers are read as Rust reads them, and those that Rust does not read are rounded once.
    #[test]
    fn numbers_are_read() {
        assert_eq!(integer("-1", 32).unwrap(), 0xFFFF_FFFF);
        assert_eq!(integer("0x8000_0000", 32).unwrap(), 0x8000_0000);
        assert_eq!(integer("-0x80", 8).unwrap(), 0x80);
        assert!(integer("256", 8).is_err());
        for (text, value) in [
            ("0x1p-149", f32::from_bits(1)),
            ("0x1.fffffep127", f32::MAX),
            ("0x1.8", 1.5),
            ("0x1.000001p0", 1.0),
            ("0x1.0000030p0", f32::from_bits(0x3F80_0002)),
            ("0x0.0p5", 0.0),
            ("0x1.0p-298", 0.0),
            ("0x1.0p-150", 0.0),
            ("0x1.8p-150", f32::from_bits(1)),
            ("-0x1p-126", -f32::MIN_POSITIVE),
        ] {
            assert_eq!(float(text, 32).unwrap(), Lane::Bits(u64::from(value.to_bits())), "{text}");
        }
        for (text, value) in
            [("0x1p-1074", f64::from_bits(1)), ("0x1.fffffffffffffp1023", f64::MAX), ("6.5e3", 6500.0)]
        {
            assert_eq!(float(text, 64).unwrap(), Lane::Bits(value.to_bits()), "{text}");
        }
        assert_eq!(float("-nan:0x200000", 32).unwrap(), Lane::Bits(0xFFA0_0000));
    }

    /// spec 016 FR3, FR8: a pattern says of each value whether it is one.
    #[test]
    fn patterns_match() {
        assert!(of("(i32.const -1)").is("i32:4294967295") && !of("(i32.const 1)").is("i64:1"));
        assert!(of("(f32.const nan:canonical)").is(&format!("f32:{}", 0xFFC0_0000_u32)));
        assert!(!of("(f32.const nan:canonical)").is(&format!("f32:{}", 0x7FC0_0001_u32)));
        assert!(of("(f32.const nan:arithmetic)").is(&format!("f32:{}", 0x7FC0_0001_u32)));
        assert!(!of("(f32.const nan:arithmetic)").is(&format!("f32:{}", 0x7FA0_0000_u32)));
        assert!(!of("(f32.const nan:arithmetic)").is("f32:0"));
        assert!(of("(v128.const i32x4 1 0 0 2)").is(&format!("v128:{}", (2u128 << 96) + 1)));
        assert!(!of("(v128.const i32x4 1 0 0 2)").is("v128:1"));
        assert!(of("(v128.const f64x2 nan:canonical 0)").is(&format!("v128:{}", 0x7FF8_0000_0000_0000_u64)));
        assert!(of("(ref.extern 3)").is("ref.extern:3") && !of("(ref.extern 3)").is("ref.extern:4"));
        assert!(
            of("(ref.extern)").is("ref.extern:4")
                && of("(ref)").is("ref.func")
                && !of("(ref)").is("ref.null")
        );
        assert!(of("(ref.eq)").is("ref.i31:5") && !of("(ref.eq)").is("ref.host:5"));
        assert!(of("(either (i32.const 1) (i32.const 2))").is("i32:2"));
        assert!(pattern(&read(b"(ref.nothing)").unwrap()[0]).is_err());
    }
}
