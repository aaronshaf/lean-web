//! The grammar of JSON (spec 015 FR9), as ECMA-404 has it. Its source writes productions as that of ECMA-262 does, so `gen` takes
//! them from there as they are: there is no transcription that could say something else.

use std::path::Path;

use anyhow::{Context, Result, ensure};
use notation::grammar::{self, Production};
use versions::Versions;

use crate::code::{self, Definitions, Module};
use crate::lean;

/// Where its generated Lean is, and the namespace.
const LEAN: &str = "lean/Ecma/Gen/Ecma404/Productions.lean";
const NAMESPACE: &str = "Ecma.Gen.Ecma404";

/// What encloses the productions that a standard defines. Others are examples.
const OPEN: &str = "<emu-grammar type=\"definition\">";
const CLOSE: &str = "</emu-grammar>";

/// The productions of a standard's source, in order.
fn productions(source: &str) -> Result<Vec<Production>> {
    let mut out: Vec<Production> = Vec::new();
    for block in source.split(OPEN).skip(1) {
        let (block, _) = block.split_once(CLOSE).context("a grammar without an end")?;
        let text = grammar::from_html(block);
        let lines: Vec<&str> =
            text.lines().map(|line| line.strip_prefix("    ").unwrap_or(line.trim())).collect();
        for production in grammar::productions(&lines)? {
            ensure!(
                out.iter().all(|p| p.name != production.name),
                "`{}` has two productions",
                production.name
            );
            out.push(production);
        }
    }
    ensure!(!out.is_empty(), "the source has no productions");
    Ok(out)
}

/// The module with a definition for each production, and a table of all.
fn module(version: &str, productions: &[Production]) -> Result<String> {
    let mut definitions = Definitions::new();
    for production in productions {
        code::define(
            &code::definition(&production.name),
            "Production",
            "",
            &lean::production(production, &lean::Named::new())?,
            &mut definitions,
        );
    }
    let entry = |p: &Production| (p.name.clone(), code::atom(code::definition(&p.name)));
    let table = code::table(productions.iter().map(entry).collect());
    code::define(
        "productions",
        "NameMap Production",
        "Every production by its left-hand side.",
        &table,
        &mut definitions,
    );
    let imports = ["Ecma.Notation.Grammar", "Ecma.Notation.NameMap"].map(str::to_string).to_vec();
    let doc = format!("The productions of ECMA-404 ({version}): the syntax of JSON.");
    let text = code::module(&Module { imports, doc, definitions, ..Module::default() }, NAMESPACE);
    Ok(text.replacen("from spec-data/", "from the source of ECMA-404", 1))
}

/// Write the Lean of the edition that the default version set has; with `check`, say whether it is there as it should be.
pub fn generate(versions: &Versions, check: bool) -> Result<bool> {
    let set = versions.set(versions::DEFAULT_SET)?;
    let source = set.directory("ecma404")?.join("spec.html");
    let text = std::fs::read_to_string(&source).with_context(|| format!("reading {}", source.display()))?;
    let productions = productions(&text).with_context(|| format!("in {}", source.display()))?;
    let module = module(set.version("ecma404")?, &productions)?;
    println!("ecma404: {} productions", productions.len());
    let lean = Path::new(LEAN);
    if std::fs::read_to_string(lean).is_ok_and(|there| there == module) {
        return Ok(true);
    }
    if check {
        println!("{LEAN} is not what the standard's productions give");
        return Ok(false);
    }
    std::fs::create_dir_all(lean.parent().context("a file is in a directory")?)?;
    std::fs::write(lean, module).with_context(|| format!("writing {LEAN}"))?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "\
<p>For example <emu-grammar>A: `{` `}`</emu-grammar>.</p>
  <emu-grammar type=\"definition\">
    Space :
      &lt;U+0009>
      &lt;U+000D&gt; Space?
  </emu-grammar>
  <emu-grammar type=\"definition\">
    Text :
      Any but not one of `\"` or `\\` or U+0000 through U+001F

    Any :
      &gt; any Unicode code point

    Sign : one of
      `+` `-`
  </emu-grammar>
";

    /// spec 015 FR1, FR9: the productions are those that the source defines, with code points by number, and examples are
    /// none.
    #[test]
    fn json_productions_are_read() {
        let found = productions(SOURCE).unwrap();
        let shown = grammar::show_productions(&found);
        let expected = [
            "Space :",
            "  <U+0009>",
            "  <U+000D> Space?",
            "",
            "Text :",
            "  Any but not one of `\"` or `\\` or U+0000 through U+001F",
            "",
            "Any :",
            "  > any Unicode code point",
            "",
            "Sign : one of",
            "  `+` `-`",
        ];
        assert_eq!(shown, expected);
        let lean = module("edition-3", &found).unwrap();
        for part in [
            "{ id := n%\"Space.1\", guards := [], symbols := [.terminal [0x9]] }",
            "[.terminal [0x22], .terminal [0x5C], .descriptive (.interval 0x0 0x1F)]",
            "def productions : NameMap Production :=",
        ] {
            assert!(lean.contains(part), "{part} in {lean}");
        }
        assert!(productions("<p>nothing</p>").is_err());
        // ECMA-404 has no table that says what an abbreviation stands for.
        let named = productions(&SOURCE.replace("U+000D", "CR")).unwrap();
        assert!(module("edition-3", &named).is_err());
        let beyond = productions(&SOURCE.replace("U+001F", "U+FFFFFF")).unwrap();
        assert!(module("edition-3", &beyond).is_err());
        assert!(productions(&format!("{SOURCE}{SOURCE}")).is_err());
    }
}
