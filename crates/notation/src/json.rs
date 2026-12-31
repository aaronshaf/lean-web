//! The Lean of ECMA-404, the syntax of JSON (spec 015 FR9). Its source is written as that of ECMA-262 is, so it is read by the same reader (`texts.rs`), and each time from the standard
//! itself: there is no transcription that could say something else. Its phrasebook has the tables whose cells the Lean has, and its marks say what makes its sentences true.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::Production;

use crate::code::{self, Code, Definitions, Module, atom};
use crate::file::{Item, Table};
use crate::lean;
use crate::term::Term;
use crate::texts::Read;

/// Where its generated Lean is.
const LEAN: &str = "Ecma404/Productions.lean";

/// The module with a definition for each production and for each table, and a table of all of both.
pub fn module(read: &Read) -> Result<(String, String)> {
    let mut definitions = Definitions::new();
    let (mut productions, mut tables): (BTreeMap<&str, &Production>, Vec<&Table>) = Default::default();
    for clause in read.transcribed.iter().flat_map(|part| &part.clauses) {
        for item in &clause.items {
            match item {
                Item::Grammar(own) => {
                    for production in own {
                        let is_new = productions.insert(&production.name, production).is_none();
                        ensure!(is_new, "`{}` has two productions", production.name);
                        let code = lean::production(production, &lean::Named::new())?;
                        code::define(
                            &code::definition(&production.name),
                            "Production",
                            "",
                            &code,
                            &mut definitions,
                        );
                    }
                }
                Item::Table(table) => {
                    code::define(&code::definition(&table.id), TABLE, "", &rows(table)?, &mut definitions);
                    tables.push(table);
                }
                other => bail!("{} has something else than productions and tables: {other:?}", clause.id),
            }
        }
    }
    ensure!(!productions.is_empty(), "the text has no productions");
    let entry = |name: &str| (name.to_string(), atom(code::definition(name)));
    let all = code::table(productions.keys().copied().map(entry).collect());
    let doc = "Every production by its left-hand side.";
    code::define("productions", "NameMap Production", doc, &all, &mut definitions);
    let imports = ["Ecma.Notation.Grammar", "Ecma.Notation.NameMap", "Ecma.Notation.Program"];
    let doc = format!("The productions and the tables of {}.", read.edition.title);
    let imports = imports.map(str::to_string).to_vec();
    let text =
        code::module(&Module { imports, doc, definitions, ..Module::default() }, &read.edition.namespace);
    println!("{}: {} productions, {} tables", read.edition.input, productions.len(), tables.len());
    Ok((LEAN.to_string(), text.replacen("from spec-data/", "from the source of ECMA-404", 1)))
}

/// The type of a table.
const TABLE: &str = "List (Lit × Lit)";

/// The rows of a table with two columns that are there.
fn rows(table: &Table) -> Result<Code> {
    let cell = |cell: &Term| {
        Ok::<_, anyhow::Error>(
            lean::literal(cell)?.with_context(|| format!("not a value: {cell:?}"))?.flat(false),
        )
    };
    let row = |row: &Term| match row.parts() {
        [key, value] => Ok(atom(format!("({}, {})", cell(key)?, cell(value)?))),
        _ => bail!("{} has a row with other than two cells", table.id),
    };
    Ok(Code::List(table.rows.iter().map(row).collect::<Result<_>>()?))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::check;
    use crate::edition::Edition;
    use crate::phrase::Phrasebook;
    use crate::spec::Spec;

    const SOURCE: &str = "\
<emu-intro id=\"sec-intro\">
  <h1>Introduction</h1>
  <p>For example <emu-grammar>A: `{` `}`</emu-grammar>.</p>
</emu-intro>
<emu-clause id=\"sec-space\">
  <h1>Space</h1>
  <emu-grammar type=\"definition\">
    Space :
      &lt;U+0009>
      &lt;U+000D> Space?
  </emu-grammar>
  <emu-table id=\"table-names\" caption=\"Names\">
    <table>
      <thead>
        <tr>
          <th>Token</th>
          <th>Meaning</th>
          <th>Code Points</th>
        </tr>
      </thead>
      <tbody>
        <tr>
          <td>`no`</td>
          <td>two letters</td>
          <td>U+006E U+006F</td>
        </tr>
        <tr>
          <td><code>\\\\</code></td>
          <td>reverse solidus</td>
          <td>U+005C</td>
        </tr>
        <tr>
          <td>`\\b`</td>
          <td>backspace</td>
          <td>U+0008</td>
        </tr>
      </tbody>
    </table>
  </emu-table>
</emu-clause>
<emu-clause id=\"sec-text\">
  <h1>Text</h1>
  <p>There can be anything.</p>
  <emu-grammar type=\"definition\">
    Text :
      Any but not one of `\"` or `\\` or U+0000 through U+001F

    Any :
      &gt; any Unicode code point

    Sign : one of
      `+` `-`
  </emu-grammar>
</emu-clause>
";
    const BOOK: &str = "[tables]\ntable-names: 1 3\n";

    fn read(source: &str) -> Result<Read> {
        let edition = Edition {
            title: "A test".to_string(),
            namespace: "Test".to_string(),
            ..Edition::new("test", std::path::Path::new("."))
        };
        let book = Phrasebook::parse(BOOK)?;
        let transcribed = crate::texts::of_the_text(&edition, &book, &Spec::parse(source)?, "")?;
        Ok(Read { edition, book, transcribed, named: BTreeSet::new() })
    }

    /// spec 015 FR1, FR9, spec 010 FR3: the productions are those that the source defines, with code points by number, and examples are none; the tables have their columns; and all of it is printed
    /// back as it stands.
    #[test]
    fn json_productions_are_read() {
        let found = read(SOURCE).unwrap();
        let spec = Spec::parse(SOURCE).unwrap();
        let names = found.edition.names(&spec, &found.book).unwrap();
        assert_eq!(check::check(&found.book, &names, &spec, &found.transcribed), Vec::<String>::new());
        let (_, lean) = module(&found).unwrap();
        for part in [
            "{ id := n%\"Space.1\", guards := [], symbols := [.terminal [0x9]] }",
            "[.terminal [0x22], .terminal [0x5C], .descriptive (.interval 0x0 0x1F)]",
            "def productions : NameMap Production :=",
            "(.text [0x6E, 0x6F], .text [0x6E, 0x6F])",
            "(.terminal [0x5C, 0x5C], .codePoint 0x005C)",
            "(.terminal [0x5C, 0x62], .codePoint 0x0008)",
        ] {
            assert!(lean.contains(part), "{part} in {lean}");
        }
        assert!(!lean.contains("n%\"A.1\""), "{lean}");
        // Without a production, with one that is there twice, and with what has no Lean.
        let clause = |text: &str| format!("<emu-clause id=\"sec-a\">\n  <h1>A</h1>\n{text}</emu-clause>\n");
        assert!(module(&read(&clause("  <p>Nothing.</p>\n")).unwrap()).is_err());
        let grammar =
            |text: &str| format!("  <emu-grammar type=\"definition\">\n    {text}\n  </emu-grammar>\n");
        assert!(
            module(&read(&clause(&(grammar("A :\n      `a`") + &grammar("A :\n      `b`")))).unwrap())
                .is_err()
        );
        for (from, to) in [("U+000D", "CR"), ("U+001F", "U+FFFFFF")] {
            assert!(read(&SOURCE.replace(from, to)).and_then(|read| module(&read)).is_err(), "{to}");
        }
        // Every line has to be read.
        assert!(read(&SOURCE.replace("U+006E U+006F", "U+006E and more")).is_err());
    }
}
