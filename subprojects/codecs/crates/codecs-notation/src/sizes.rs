//! Whether every table has as many rows, columns and values as its head says.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use crate::parse;
use crate::tree::Expr;

/// What an expression of constants is.
pub fn value(own: &Expr, constants: &BTreeMap<&str, &Expr>) -> Result<i128> {
    let of = |one: &Expr| value(one, constants);
    Ok(match own {
        Expr::Number(sign) => {
            i128::try_from(parse::value(sign).with_context(|| format!("`{sign}` is no whole number"))?)?
        }
        Expr::Name(name) => {
            of(constants.get(&**name).with_context(|| format!("no constant is called {name}"))?)?
        }
        Expr::Paren(inside) => of(inside)?,
        Expr::Before(mark, one) if mark == "-" => -of(one)?,
        Expr::Between(mark, left, right) => {
            let (left, right) = (of(left)?, of(right)?);
            let own = match &**mark {
                "+" => left.checked_add(right),
                "-" => left.checked_sub(right),
                "*" => left.checked_mul(right),
                "/" => left.checked_div(right),
                "<<" => u32::try_from(right).ok().and_then(|right| left.checked_shl(right)),
                _ => bail!("`{mark}` between constants"),
            };
            own.context("a number that is too large")?
        }
        _ => bail!("a constant is no such expression"),
    })
}

/// Refuse a table that has another number of values than its sizes say. In one that `is_short` a row can end behind the last value that it needs.
pub fn check(
    name: &str,
    sizes: &[Expr],
    own: &Expr,
    constants: &BTreeMap<&str, &Expr>,
    is_short: bool,
) -> Result<()> {
    let Some((size, sizes)) = sizes.split_first() else {
        ensure!(!matches!(own, Expr::List(..)), "{name} is deeper than its sizes");
        return Ok(());
    };
    let Expr::List(all, _) = own else { bail!("{name} has not as many levels as sizes") };
    let count = value(size, constants).with_context(|| format!("a size of {name}"))?;
    let own = i128::try_from(all.len())?;
    ensure!(
        own == count || is_short && own < count,
        "{name} has {} values where its size is {count}",
        all.len()
    );
    all.iter().try_for_each(|one| check(name, sizes, one, constants, is_short))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form, Piece};
    use crate::tree::Item;

    /// spec 068 FR21: a table has as many values as it says.
    #[test]
    fn tables_have_their_sizes() {
        let checked = |source: &str, is_short: bool| {
            let one = Expr::Number("1".into());
            let constants = BTreeMap::from([("ONE", &one)]);
            let items = parse::items(&Piece::cut(source, Form::Code, 1).unwrap().signs).unwrap();
            let [Item::Table(name, sizes, own)] = &items[..] else { panic!("{source}") };
            check(name, sizes, own, &constants, is_short)
        };
        let own = |source: &str| checked(source, false);
        own("Aa[ ( ONE << 1 ) * 2 - 2 ][ ONE + 2 ] = { { 1, 2, 3 }, { 4, 5, B } }").unwrap();
        for wrong in [
            "Aa[ 2 ] = { 1, 2, 3 }",
            "Aa[ 2 ][ 2 ] = { { 1, 2 }, { 3 } }",
            "Aa[ 2 ] = { { 1, 2 }, { 3, 4 } }",
            "Aa[ 2 ][ 2 ] = { 1, 2 }",
            "Aa[ TWO ] = { 1, 2 }",
        ] {
            assert!(own(wrong).is_err(), "{wrong}");
        }
        // One whose rows end behind the last value that they need.
        checked("Aa[ 2 ][ 2 ] = { { 1, 2 }, { 3 } }", true).unwrap();
        assert!(checked("Aa[ 2 ][ 2 ] = { { 1, 2, 3 }, { 3 } }", true).is_err());
    }
}
