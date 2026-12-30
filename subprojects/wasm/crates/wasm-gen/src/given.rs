//! Calls that are examples whatever the search for others finds (`lean/examples.rs`): those of `given.spectec`.

use std::rc::Rc;

use anyhow::{Context, Result, anyhow, ensure};
use spectec::il::*;

use crate::lean;
use crate::source::Source;

const NAME: &str = "given.spectec";
const TEXT: &str = include_str!("given.spectec");

/// A call of a function: its name and its arguments, which are values.
pub type Call = (Name, Vec<Arg>);

/// The calls of `given.spectec`, which is read after `texts`, the files of the source.
pub fn calls(texts: &[(String, String)]) -> Result<Vec<Call>> {
    let mut texts = texts.to_vec();
    texts.push((NAME.to_string(), TEXT.to_string()));
    let source = Source::of(&texts)?;
    let last = u16::try_from(texts.len()).context("too many files")?;
    // Some types have cases with a condition that defines a variable.
    let mut env = source.env.clone();
    let typ = |t| Rc::new(lean::defining_type(&source.env, &Map::new(), t));
    env.typs = Rc::new(env.typs.iter().map(|(x, t)| (x.clone(), typ(t))).collect());
    let mut out = Vec::new();
    for d in &source.defs {
        let DecD(x, _, _, clauses) = &d.it else { continue };
        let [clause] = clauses.as_slice() else { continue };
        let CallE(f, args) = &clause.exp.it else { continue };
        if d.at.left.file != last {
            continue;
        }
        let value = |a: &Arg| {
            let ExpA(e) = &a.it else { return Ok(a.clone()) };
            let (e, defined) = env.reduce_exp(false, e).map_err(|e| anyhow!(source.files.describe(&e)))?;
            ensure!(
                defined && spectec::eval::is_value(&e),
                "${}: {} is no value",
                x.it,
                spectec::print::exp(&e)
            );
            Ok(ph(ExpA(e), a.at))
        };
        out.push((f.it.clone(), args.iter().map(value).collect::<Result<_>>()?));
    }
    ensure!(!out.is_empty(), "no call in {NAME}");
    Ok(out)
}
