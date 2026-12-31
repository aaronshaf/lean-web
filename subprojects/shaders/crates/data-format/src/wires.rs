//! The notation of hardware in which a text writes what becomes of single bits, as Lean: `C = { T[7:5], T[1:0] }; t4 = t3 = 2`, with `if`, `else if` and `else` and what
//! depends on them further to the right. It is printed back and compared with the text.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

/// Some bits.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    /// `T[7:5]`, `T[7]`.
    Slice(String, usize, usize),
    /// `~Q[6:5]`.
    Not(Box<Value>),
    /// `Q[4]&~Q[0]`.
    And(Box<Value>, Box<Value>),
    /// `{ … }`, the highest first.
    Join(Vec<Value>),
    /// `2`, which is no bits.
    Number(usize),
}

impl Value {
    fn read(text: &str) -> Result<Value> {
        let text = text.trim();
        if let Some(inside) = text.strip_prefix('{').and_then(|rest| rest.strip_suffix('}')) {
            return Ok(Value::Join(inside.split(',').map(Value::read).collect::<Result<_>>()?));
        }
        if let Some((one, two)) = text.split_once('&') {
            return Ok(Value::And(Box::new(Value::read(one)?), Box::new(Value::read(two)?)));
        }
        if let Some(own) = text.strip_prefix('~') {
            return Ok(Value::Not(Box::new(Value::read(own)?)));
        }
        if let Some((name, places)) = text.strip_suffix(']').and_then(|own| own.split_once('[')) {
            let (high, low) = places.split_once(':').unwrap_or((places, places));
            return Ok(Value::Slice(name.to_string(), high.parse()?, low.parse()?));
        }
        Ok(Value::Number(text.parse().with_context(|| format!("`{text}` is no value"))?))
    }

    fn print(&self) -> String {
        match self {
            Value::Slice(name, high, low) if high == low => format!("{name}[{high}]"),
            Value::Slice(name, high, low) => format!("{name}[{high}:{low}]"),
            Value::Not(own) => format!("~{}", own.print()),
            Value::And(one, two) => format!("{}&{}", one.print(), two.print()),
            Value::Join(all) => {
                format!("{{ {} }}", all.iter().map(Value::print).collect::<Vec<_>>().join(", "))
            }
            Value::Number(own) => own.to_string(),
        }
    }

    fn width(&self) -> Result<usize> {
        Ok(match self {
            Value::Slice(_, high, low) => high + 1 - low,
            Value::Not(own) => own.width()?,
            Value::And(one, two) => {
                ensure!(one.width()? == two.width()?, "{} has two widths", self.print());
                one.width()?
            }
            Value::Join(all) => all.iter().map(Value::width).sum::<Result<usize>>()?,
            Value::Number(_) => bail!("a number has no width"),
        })
    }

    fn lean(&self) -> Result<String> {
        Ok(match self {
            Value::Slice(name, high, low) => format!("(slice {name} {high} {low})"),
            Value::Not(own) => format!("({} - {})", 2usize.pow(own.width()? as u32) - 1, own.lean()?),
            Value::And(one, two) => format!("({} &&& {})", one.lean()?, two.lean()?),
            Value::Join(all) => {
                let all = all.iter().map(|own| Ok(format!("({}, {})", own.lean()?, own.width()?)));
                format!("(join [{}])", all.collect::<Result<Vec<_>>>()?.join(", "))
            }
            Value::Number(own) => own.to_string(),
        })
    }
}

/// The Lean function of such a piece: what it takes, and the names that it gives as a list.
pub fn lean(name: &str, takes: &str, gives: &[&str], text: &str) -> Result<String> {
    let mut lines = Vec::new();
    let mut names = BTreeSet::new();
    for line in text.lines().filter(|line| !line.trim().is_empty()) {
        let depth = line.len() - line.trim_start().len();
        ensure!(depth.is_multiple_of(4), "a line that stands between two depths: {line}");
        let (own, pad) = (line.trim(), "  ".repeat(depth / 4 + 1));
        let conditional = own.strip_prefix("else if ").map(|rest| ("else if ", rest));
        if let Some((word, rest)) = conditional.or_else(|| Some(("if ", own.strip_prefix("if ")?))) {
            let mut printed = Vec::new();
            let mut parts = Vec::new();
            for part in rest.split(" and ") {
                let (value, bits) =
                    part.split_once(" = ").with_context(|| format!("the condition {part}"))?;
                let value = Value::read(value)?;
                ensure!(value.width()? == bits.len(), "{part} compares bits of different lengths");
                printed.push(format!("{} = {bits}", value.print()));
                parts.push(format!("{} == 0b{bits}", value.lean()?));
            }
            ensure!(format!("{word}{}", printed.join(" and ")) == own, "not printed back: {own}");
            lines.push(format!("{pad}{word}{} then", parts.join(" && ")));
        } else if own == "else" {
            lines.push(format!("{pad}else"));
        } else {
            let mut printed = Vec::new();
            for statement in own.split("; ") {
                let mut parts: Vec<&str> = statement.split(" = ").collect();
                let value = Value::read(parts.pop().context("a statement with a value")?)?;
                printed.push(format!("{} = {}", parts.join(" = "), value.print()));
                for target in parts {
                    names.insert(target.to_string());
                    lines.push(format!("{pad}{target} := {}", value.lean()?));
                }
            }
            ensure!(printed.join("; ") == own, "not printed back: {own}");
        }
    }
    let mut out = format!("def {name} ({takes} : Nat) : List Nat := Id.run do\n");
    for own in names {
        let _ = writeln!(out, "  let mut {own} := 0");
    }
    let _ = writeln!(out, "{}\n  return [{}]", lines.join("\n"), gives.join(", "));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: conditions compare bits of the same length, bits beside each other are joined, and one value goes to several names.
    #[test]
    fn wires_are_lean() -> Result<()> {
        let text = "if T[4:2] = 111 and T[0] = 0\n    C = { T[7:5], T[1]&~T[0] }; t1 = t0 = 2\nelse\n    C = ~T[4:3]";
        let lean = lean("f", "T", &["t0", "t1"], text)?;
        assert_eq!(
            lean,
            "def f (T : Nat) : List Nat := Id.run do\n  let mut C := 0\n  let mut t0 := 0\n  let mut t1 := 0\n  if (slice T 4 2) == 0b111 && (slice T 0 0) == 0b0 then\n    C := (join [((slice T 7 5), 3), (((slice T 1 1) &&& (1 - (slice T 0 0))), 1)])\n    t1 := 2\n    t0 := 2\n  else\n    C := (3 - (slice T 4 3))\n  return [t0, t1]\n"
        );
        assert!(super::lean("f", "T", &[], "if T[4:2] = 11\n    C = 1").is_err());
        Ok(())
    }
}
