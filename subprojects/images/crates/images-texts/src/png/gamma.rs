//! The exponents of the way from an image sensor to a display (PNG 3, annex C): what each is, and the formulas for two of them.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use super::{decimal, table};
use crate::formula::Term;
use crate::lean::{self, Module};

/// A formula whose names are numbers, as a term of Lean about rational numbers.
fn rational(term: &Term) -> Result<String> {
    Ok(match term {
        Term::Name(name) => name.clone(),
        Term::Number(number) => {
            let (numerator, denominator) = decimal(number)?;
            if denominator == 1 { numerator.to_string() } else { format!("({numerator} / {denominator})") }
        }
        Term::Two(a, sign, b) => format!("{} {sign} {}", rational(a)?, rational(b)?),
        Term::Inside(term) => format!("({})", rational(term)?),
        Term::Call(name, _) => bail!("nobody knows what {name} is"),
    })
}

/// The module with the exponents.
pub fn module(png: &mut Reading) -> Result<Module> {
    let about = "The exponents of the power functions between an image sensor and a display (PNG 3 annex C, which is informative).";
    let mut out = Module::new("Png.Gamma", "PNG 3", about, &[]);
    // Each exponent with what the text says it is, and its formula if there is one.
    let mut found: Vec<(String, String, Option<String>)> = Vec::new();
    for _ in 0..2 {
        let table = table(png, "§C", None)?;
        for row in table.rows()? {
            let [name, says] = row[..] else { bail!("{row:?} is no exponent") };
            // A formula stands in a line of its own below the words.
            let (says, formula) =
                says.split_once('\n').map_or((says, None), |(says, formula)| (says, Some(formula)));
            let formula = formula.map(|formula| {
                let right = formula.strip_prefix(name).and_then(|rest| rest.strip_prefix(" = "));
                right.map(str::to_string).with_context(|| format!("`{formula}` is no formula for {name}"))
            });
            found.push((name.to_string(), says.trim_end_matches('.').to_string(), formula.transpose()?));
        }
    }
    let names: Vec<String> = found.iter().map(|(name, ..)| name.clone()).collect();
    let says = found.iter().filter(|(.., formula)| formula.is_none());
    let says = says.map(|(name, says, _)| lean::wrapped(&format!("- `{name}` is \"{says}\" (§C)."), 2));
    out.put(&format!("/-!\n{}\n-/", says.collect::<Vec<_>>().join("\n")));
    for (name, says, formula) in &found {
        let Some(formula) = formula else { continue };
        let term = Term::read(formula)?;
        let given = term.names();
        ensure!(
            given.iter().all(|given| names.contains(&(*given).to_string())),
            "`{formula}` has a name that nobody knows"
        );
        let about = format!("{name}, \"{says}\": \"{name} = {formula}\" (§C).");
        out.define(&format!("{name} ({} : Rat)", given.join(" ")), &about, "Rat", &rational(&term)?);
    }
    Ok(out)
}
