//! The filters (PNG 3, §9.2 to §9.4): the formulas of table 11, and the function that one of them calls, from its pseudocode.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use super::table;
use crate::formula::{Term, tokens};
use crate::lean::{self, Module, Names};

/// The bytes that a filter looks at: "the byte being filtered", and three that are there already.
const BYTES: [&str; 4] = ["x", "a", "b", "c"];

/// A formula of table 11 as a term of Lean for a byte. `of` is what the bytes `a`, `b` and `c` are called, `Orig` or `Recon`, and `own` what
/// `x` is. Sums of bytes are bytes: "Unsigned arithmetic modulo 256 is used". What is halved is an exact number.
fn of_bytes(term: &Term, of: &str, own: &str) -> Result<String> {
    let name = |term: &Term| -> Result<String> {
        let Term::Call(called, inside) = term else { bail!("`{term}` is no byte") };
        let [Term::Name(byte)] = &inside[..] else { bail!("`{term}` is no byte") };
        let expected = if byte == BYTES[0] { own } else { of };
        ensure!(called == expected && BYTES.contains(&byte.as_str()), "`{term}` is no byte that is there");
        Ok(byte.clone())
    };
    Ok(match term {
        Term::Two(a, sign @ ('+' | '-'), b) => {
            format!("{} {sign} {}", of_bytes(a, of, own)?, of_bytes(b, of, own)?)
        }
        Term::Call(called, inside) if called == "floor" => {
            let [Term::Two(sum, '/', by)] = &inside[..] else { bail!("nobody knows what `{term}` is") };
            let (Term::Inside(sum), Term::Number(by)) = (&**sum, &**by) else {
                bail!("nobody knows what `{term}` is")
            };
            let Term::Two(a, '+', b) = &**sum else { bail!("nobody knows what `{term}` is") };
            ensure!(by == "2", "the mean of two bytes is no sum by {by}");
            format!("(({}.toNat + {}.toNat) / {by}).toUInt8", name(a)?, name(b)?)
        }
        Term::Call(called, inside) if called == "PaethPredictor" => {
            let bytes: Vec<String> = inside.iter().map(name).collect::<Result<_>>()?;
            ensure!(bytes == BYTES[1..], "the predictor gets {bytes:?}");
            format!("paethPredictor {}", bytes.join(" "))
        }
        _ => name(term)?,
    })
}

/// The module with the filters.
pub fn module(png: &mut Reading) -> Result<Module> {
    let about = "The filters of a scanline and how they are undone (PNG 3 §9.2 to §9.4).";
    let mut out = Module::new("Png.Filters", "PNG 3", about, &[]);
    let neighbors = table(png, "§9.2", Some("Table 10 Named filter bytes"))?;
    let mut says = Vec::new();
    for (row, byte) in neighbors.below(&["Name", "Definition"])?.iter().zip(BYTES) {
        ensure!(row[0] == byte, "the bytes are called {}, and not {byte}", row[0]);
        says.push(format!("`{byte}` is \"{}\"", row[1].trim_end_matches([';', '.'])));
    }
    ensure!(
        says.len() == BYTES.len() && neighbors.rows.len() == says.len() + 1,
        "{} bytes have names",
        neighbors.rows.len() - 1
    );
    let bytes = format!("{} (§9.2)", says.join(", "));
    let table = table(png, "§9.2", Some("Table 11 Filter types"))?;
    let rows = table.below(&["Type", "Name", "Filter Function", "Reconstruction Function"])?;
    let (mut numbers, mut values, mut filt, mut recon) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for row in &rows {
        let [number, name, filter, reconstruction] = row[..] else { bail!("{row:?} is no filter") };
        numbers.push(number.parse::<u64>()?);
        values.push((lean::camel(name), format!("{name}, {number}.")));
        // Both sides of each formula are read, and printed as they are.
        for (formula, side, of, own, terms) in [
            (filter, "Filt(x)", "Orig", "Orig", &mut filt),
            (reconstruction, "Recon(x)", "Recon", "Filt", &mut recon),
        ] {
            let right = formula.strip_prefix(side).and_then(|rest| rest.strip_prefix(" = "));
            let right = right.with_context(|| format!("`{formula}` does not say what {side} is"))?;
            terms.push((
                formula,
                of_bytes(&Term::read(right)?, of, own).with_context(|| formula.to_string())?,
            ));
        }
    }
    out.put(&predictor(png)?);
    let names = Names {
        name: "FilterType",
        about: "The filter types of filter method 0 (§9.2, table 11).".to_string(),
        values,
    };
    out.put(&names.lean());
    out.put(&names.numbers("number", "The byte that stands for it before a scanline (§9.2).", &numbers));
    let functions = [
        ("filt", format!("The filtered byte: `x` and the others are the original ones. {bytes}."), &filt),
        (
            "recon",
            "The byte as it was: `x` is the filtered one, and the others are there already (§9.2)."
                .to_string(),
            &recon,
        ),
    ];
    for (function, about, terms) in functions {
        let mut lean = format!(
            "{}\ndef FilterType.{function} : FilterType → (x a b c : UInt8) → UInt8",
            lean::comment(&about, 0)
        );
        for ((name, _), (formula, term)) in names.values.iter().zip(terms) {
            let is_used = |byte: &&str| tokens(&term.replace('.', " ")).iter().any(|token| token == byte);
            let given: Vec<&str> = BYTES.iter().map(|byte| if is_used(byte) { byte } else { "_" }).collect();
            let _ = write!(lean, "\n  -- {formula}\n  | .{name}, {} => {term}", given.join(", "));
        }
        out.put(&lean);
    }
    Ok(out)
}

/// The function PaethPredictor, whose code is in §9.4: assignments, a choice, and what it returns.
fn predictor(png: &mut Reading) -> Result<String> {
    let says = png.quote("§9.4", &["The PaethPredictor function is defined in the code below."])?;
    let code = png.next("§9.4", Form::Code)?;
    let exactly = png.quote(
        "§9.4",
        &["The calculations within the PaethPredictor function shall", "The order in which"],
    )?;
    let mut lines = code.lines.iter().map(|line| line.trim_end()).peekable();
    // What is known, each with whether it is a byte.
    let mut known: Vec<String> = Vec::new();
    let mut lean = format!(
        "{}\ndef paethPredictor (a b c : UInt8) : UInt8 :=\n",
        lean::comment(&format!("{says} {exactly}"), 0)
    );
    while let Some((name, right)) = lines
        .next_if(|line| !line.starts_with("if "))
        .map(|line| line.split_once(" = "))
        .transpose_or("no `=`")?
    {
        let term = exact(&Term::read(right)?, &known)?;
        ensure!(!known.contains(&name.to_string()) && !BYTES.contains(&name), "{name} is there already");
        let _ = writeln!(lean, "  let {name} : Int := {term}");
        known.push(name.to_string());
    }
    // `if … then Pr = a`, `else if … then Pr = b`, `else Pr = c`
    let mut result: Option<&str> = None;
    let mut choice = String::new();
    let mut is_done = false;
    for line in lines.by_ref() {
        let given = |rest: &str| -> Result<String> {
            let (_, byte) = rest.split_once(" = ").with_context(|| format!("`{rest}` gives nothing"))?;
            ensure!(BYTES[1..].contains(&byte), "`{byte}` is no byte");
            Ok(byte.to_string())
        };
        let start = if choice.is_empty() { "if " } else { "else if " };
        let (condition, rest) = match line.strip_prefix(start) {
            Some(rest) => {
                let (condition, rest) =
                    rest.split_once(" then ").with_context(|| format!("`{line}` has no `then`"))?;
                let parts = condition.split(" and ").map(|part| {
                    let (a, b) =
                        part.split_once(" <= ").with_context(|| format!("`{part}` compares nothing"))?;
                    Ok(format!("{} ≤ {}", exact(&Term::read(a)?, &known)?, exact(&Term::read(b)?, &known)?))
                });
                (Some(parts.collect::<Result<Vec<_>>>()?.join(" ∧ ")), rest)
            }
            None => (
                None,
                line.strip_prefix("else ").with_context(|| format!("`{line}` is no part of a choice"))?,
            ),
        };
        let name = rest.split(' ').next().unwrap_or_default();
        ensure!(*result.get_or_insert(name) == name, "`{line}` gives something to {name}");
        choice += &match &condition {
            Some(condition) => format!("if {condition} then {} else ", given(rest)?),
            None => given(rest)?,
        };
        if condition.is_none() {
            is_done = true;
            break;
        }
    }
    ensure!(is_done, "the choice has no last case");
    let returned = lines.next().and_then(|line| line.strip_prefix("return "));
    ensure!(returned == result && lines.next().is_none(), "the function does not return what it chose");
    Ok(lean + "  " + &choice)
}

/// A term of the code as an integer of Lean, exactly.
fn exact(term: &Term, known: &[String]) -> Result<String> {
    Ok(match term {
        Term::Name(name) if known.contains(name) => name.clone(),
        Term::Name(name) if BYTES[1..].contains(&name.as_str()) => format!("{name}.toNat"),
        Term::Two(a, sign @ ('+' | '-'), b) => format!("{} {sign} {}", exact(a, known)?, exact(b, known)?),
        Term::Call(called, inside) if called == "abs" && inside.len() == 1 => {
            format!("({}).natAbs", exact(&inside[0], known)?)
        }
        _ => bail!("nobody knows what `{term}` is"),
    })
}

/// `Option<Option<T>>` to `Result<Option<T>>`, where the inner `None` is an error.
trait TransposeOr<T> {
    fn transpose_or(self, what: &str) -> Result<Option<T>>;
}

impl<T> TransposeOr<T> for Option<Option<T>> {
    fn transpose_or(self, what: &str) -> Result<Option<T>> {
        match self {
            None => Ok(None),
            Some(inner) => inner.map(Some).with_context(|| what.to_string()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR1, FR18: a formula of a filter has the bytes that are there, and nothing else.
    #[test]
    fn formulas_are_about_bytes() {
        for (text, lean) in [
            ("Orig(x) - Orig(a)", "x - a"),
            ("Orig(x) - floor((Orig(a) + Orig(b)) / 2)", "x - ((a.toNat + b.toNat) / 2).toUInt8"),
            ("Orig(x) - PaethPredictor(Orig(a), Orig(b), Orig(c))", "x - paethPredictor a b c"),
        ] {
            assert_eq!(of_bytes(&Term::read(text).unwrap(), "Orig", "Orig").unwrap(), lean);
        }
        for text in [
            "Orig(x) - Orig(d)",
            "Orig(x) - Recon(a)",
            "Orig(x) * Orig(a)",
            "floor((Orig(a) + Orig(b)) / 3)",
            "floor(Orig(a) + Orig(b) / 2)",
            "floor((Orig(a) - Orig(b)) / 2)",
            "PaethPredictor(Orig(b), Orig(a), Orig(c))",
        ] {
            assert!(Term::read(text).and_then(|term| of_bytes(&term, "Orig", "Orig")).is_err(), "{text}");
        }
    }
}
