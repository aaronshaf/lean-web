//! The tables of S3TC (§18) and RGTC (§19): which mixture of two values the code of a texel stands for.

use anyhow::{Context as _, Result, bail, ensure};

use crate::lean::{Module, Text, plain};

pub fn write(text: &Text, out: &mut Module) -> Result<()> {
    let tables = [
        ("BC1blocks", "colorMixtures", "of two colors"),
        ("BC4blocks", "channelMixtures", "of two values of a channel"),
    ];
    for (id, name, about) in tables {
        let (section, table) = text.table(id)?;
        let mut rows = Vec::new();
        for row in &table.rows[1..] {
            let own = (plain(&row[0]), plain(&row[1]));
            rows.push(format!("({}, {})", condition(&own.1)?, mixture(&own.0)?));
        }
        let about = format!(
            "§{section}, {id}: by whether the first one is greater, and by the code of a texel, the mixture {about}."
        );
        out.list(&about, name, "(Bool × Nat) × Mixture", &rows);
    }
    alpha_of_bc3(text)
}

/// `color_0 > color_1 and code(x, y) = 2`, `red_0 ≤ red_1, code(x, y) = 2`.
fn condition(text: &str) -> Result<String> {
    let (order, code) = text.split_once("code(x, y) = ").with_context(|| format!("the condition {text}"))?;
    let is_greater = match (order.contains('>'), order.contains('≤')) {
        (true, false) => true,
        (false, true) => false,
        _ => bail!("the condition {text}"),
    };
    Ok(format!("({is_greater}, {})", code.parse::<usize>()?))
}

/// `(2\times \mathit{RGB}_0 + \mathit{RGB}_1)\over 3`, `RGB_0`, `BLACK`.
fn mixture(text: &str) -> Result<String> {
    let own = text.replace("\\mathit", "").replace(['{', '}', '(', ')', ' ', '_'], "");
    match own.as_str() {
        "BLACK" | "REDmin" | "0.0" => return Ok(".least".to_string()),
        "REDmax" | "1.0" => return Ok(".greatest".to_string()),
        _ => {}
    }
    let (sum, divisor) = own.split_once("\\over").unwrap_or((&own, "1"));
    let mut parts = [0usize; 2];
    for term in sum.split('+') {
        let (count, name) = term.split_once("\\times").unwrap_or(("1", term));
        let i = ["0", "1"].iter().position(|own| name.ends_with(own));
        parts[i.with_context(|| format!("`{name}` in {text}"))?] = count.parse()?;
    }
    let divisor: usize = divisor.parse()?;
    ensure!(parts[0] + parts[1] == divisor, "{text} is no mean");
    Ok(format!(".between {} {}", parts[0], parts[1]))
}

/// The alpha of BC3 is that of BC4, which its table says in fewer rows: the first two are for both orders.
fn alpha_of_bc3(text: &Text) -> Result<()> {
    let of = |id: &str| -> Result<Vec<(String, String)>> {
        let mut out = Vec::new();
        for row in &text.table(id)?.1.rows[1..] {
            let (own, when) = (mixture(&plain(&row[0]))?, plain(&row[1]));
            let orders = if when.starts_with("code") { &["0 > 1 and ", "0 ≤ 1 and "][..] } else { &[""] };
            for order in orders {
                out.push((condition(&format!("{order}{when}"))?, own.clone()));
            }
        }
        out.sort();
        Ok(out)
    };
    ensure!(of("BC3alpha")? == of("BC4blocks")?, "the alpha of BC3 is not made as the red of BC4");
    Ok(())
}
