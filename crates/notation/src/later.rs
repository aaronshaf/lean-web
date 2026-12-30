//! Later texts: what a proposal, or the standard's draft after an edition, adds to the edition and puts in the place of something in it
//! (spec 010 FR10). The edition with Annex B and these texts is a program of its own, `AnnexB.Later`, which every profile but `strict-spec`
//! runs. The programs without them are the same whether the texts are there or not.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use notation::grammar;

use crate::corrections::Correction;
use crate::edition::Transcribed;
use crate::file::{Clause, Item, Kind};
use crate::instances;
use crate::places;
use crate::print;
use crate::program::alg_id;
use crate::term::{Line, Term};

/// A later text as the program takes it.
pub struct Later {
    /// The name of its directory in `spec-data/`: `temporal`.
    pub name: String,
    pub parts: Vec<Transcribed>,
    pub instead: Vec<Instead>,
}

/// A production that a text has in the place of the edition's, where only its words say so.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instead {
    pub name: String,
    /// The clause of the edition that has the old one.
    pub clause: String,
    /// Made of the old one, so that somebody looks at it again when the edition has another.
    pub number: String,
}

/// The names of everything that the parts define and that has to be there once.
fn defined(parts: &[Transcribed]) -> Result<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        match item {
            Item::Grammar(productions) => {
                out.extend(productions.iter().map(|production| format!("|{}|", production.name)));
            }
            Item::Algorithm(header, _) => {
                out.insert(alg_id(header)?);
            }
            Item::Property(path, ..) => {
                out.insert(format!("the property {path}"));
            }
            _ => {}
        }
        out.extend(item.table().map(|table| table.id.clone()));
    }
    Ok(out)
}

/// Put later texts into the parts of a program, whose phrasebook declares these operations too. The result says for each part from
/// which text it is, if from one of these.
pub fn merge(
    parts: &mut Vec<Transcribed>,
    texts: &[Later],
    declared: &BTreeSet<String>,
) -> Result<Vec<Option<String>>> {
    let mut of: Vec<Option<String>> = parts.iter().map(|_| None).collect();
    let known = defined(parts)?;
    // What of the edition is another one by now, and the text that says so: no two can change the same.
    let mut changed: BTreeMap<String, String> = BTreeMap::new();
    for text in texts {
        let own = put_in(parts, text, &mut changed).with_context(|| format!("in the text {}", text.name))?;
        of.extend(own.iter().map(|_| Some(text.name.clone())));
        parts.extend(own);
    }
    if !texts.is_empty() {
        all_called_are_there(parts, declared)?;
        let now = defined(parts)?;
        let gone = |name: &str| known.contains(&format!("|{name}|")) && !now.contains(&format!("|{name}|"));
        for (name, by) in instances::uses(parts) {
            ensure!(!gone(&name), "|{}| still has |{name}|, and nothing defines it any more", by[0].0);
        }
    }
    Ok(of)
}

/// Change the parts of the edition as a text says, and give what is new in it.
fn put_in(
    parts: &mut [Transcribed],
    text: &Later,
    changed: &mut BTreeMap<String, String>,
) -> Result<Vec<Transcribed>> {
    let mut change = |what: &str| match changed.insert(what.to_string(), text.name.clone()) {
        Some(other) => bail!("it changes {what} of the edition, and {other} does too"),
        None => Ok(()),
    };
    for Instead { name, clause, number } in &text.instead {
        change(&format!("|{name}|"))?;
        let old =
            clause_of(parts, clause).with_context(|| format!("the edition's {clause} defines nothing"))?;
        let mut gone = Vec::new();
        for item in &mut old.items {
            if let Item::Grammar(productions) = item {
                gone.extend(productions.extract_if(.., |production| production.name == *name));
            }
        }
        ensure!(!gone.is_empty(), "the edition's {clause} has no production {name}");
        let there = places::number_of(&grammar::show_productions(&gone).join("\n"));
        ensure!(
            there == *number,
            "the edition's production of {name} has the number {there}, and not {number}"
        );
    }
    let mut own = Vec::new();
    for part in &text.parts {
        let mut new = Vec::new();
        for clause in &part.clauses {
            // What the edition only has in words is nothing that something could take the place of.
            let old = clause.of.as_ref().and_then(|of| Some((of, clause_of(parts, &of.clause)?)));
            let Some((of, old)) = old else {
                new.push(Clause { of: None, ..clause.clone() });
                continue;
            };
            change(&of.clause)?;
            match of.adds {
                true => clause.items.iter().try_for_each(|item| add(old, item))?,
                false => *old = Clause { of: None, ..clause.clone() },
            }
        }
        own.push(Transcribed { clauses: new, ..part.clone() });
    }
    own.retain(|part| !part.clauses.is_empty());
    let known = defined(parts)?;
    if let Some(twice) = defined(&own)?.intersection(&known).next() {
        bail!("it defines {twice}, which the edition has, and does not say what it takes the place of");
    }
    Ok(own)
}

/// Fail when a clause or a production takes the place of one that is corrected: the edition's correction is gone with it. The text can have
/// one with that name itself.
pub fn keeps_corrections(
    parts: &[Transcribed],
    instead: &[Instead],
    edition: &[Correction],
    own: &[Correction],
) -> Result<()> {
    let is_kept = |lost: &Correction| own.iter().any(|correction| correction.name == lost.name);
    for Instead { name, clause, .. } in instead {
        let of_it =
            |correction: &&Correction| correction.clause == *clause && correction.production() == Some(name);
        if let Some(lost) = edition.iter().filter(of_it).find(|lost| !is_kept(lost)) {
            bail!("it takes the place of |{name}|, which the correction {} is about", lost.name);
        }
    }
    for of in parts.iter().flat_map(|part| &part.clauses).filter_map(|clause| clause.of.as_ref()) {
        let mut lost = edition.iter().filter(|correction| !of.adds && correction.clause == of.clause);
        let lost = lost.find(|lost| !is_kept(lost));
        if let Some(lost) = lost {
            bail!("it takes the place of {}, which the correction {} is about", of.clause, lost.name);
        }
    }
    Ok(())
}

fn clause_of<'a>(parts: &'a mut [Transcribed], id: &str) -> Option<&'a mut Clause> {
    parts.iter_mut().flat_map(|part| &mut part.clauses).find(|clause| clause.id == id)
}

/// Add an item to a clause of the edition: the rows of a table that it has to those, and anything else after the others.
fn add(old: &mut Clause, item: &Item) -> Result<()> {
    let Item::Table(more) = item else {
        old.items.push(item.clone());
        return Ok(());
    };
    let known = old.items.iter_mut().find_map(|old| match old {
        Item::Table(table) if table.id == more.id => Some(table),
        _ => None,
    });
    let known = known.with_context(|| format!("the edition's {} has no {}", old.id, more.id))?;
    let width = |rows: &[Term]| rows.first().map(|row| row.parts().len());
    ensure!(width(&known.rows) == width(&more.rows), "rows of another width for {}", more.id);
    let key = |row: &Term| row.parts()[0].clone();
    if let Some(twice) = more.rows.iter().map(key).find(|new| known.rows.iter().any(|row| key(row) == *new)) {
        bail!("{} has a row for {} already", more.id, print::expr(&twice));
    }
    known.rows.extend(more.rows.iter().cloned());
    Ok(())
}

/// Fail when a step calls an operation that nothing defines: one that a text has under another name now.
fn all_called_are_there(parts: &[Transcribed], declared: &BTreeSet<String>) -> Result<()> {
    let items = || parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    let mut known: BTreeSet<&str> = declared.iter().map(String::as_str).collect();
    for item in items() {
        if let Item::Algorithm(header, _) = item
            && header.receiver.is_none()
            && header.kind != Kind::Function
        {
            known.insert(header.name.as_str());
        }
    }
    let mut called = BTreeSet::new();
    for item in items() {
        match item {
            Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => {
                calls_of(steps, &mut called);
            }
            Item::Errors(_, errors) => errors.iter().for_each(|error| calls_in(error, &mut called)),
            _ => {}
        }
    }
    match called.difference(&known).next() {
        Some(gone) => bail!("a step calls {gone}, and nothing defines it any more"),
        None => Ok(()),
    }
}

fn calls_of<'a>(steps: &'a [Line], out: &mut BTreeSet<&'a str>) {
    for line in steps {
        calls_in(&line.step, out);
        calls_of(&line.body, out);
    }
}

fn calls_in<'a>(term: &'a Term, out: &mut BTreeSet<&'a str>) {
    if let Term::Node("call", parts) = term {
        out.insert(parts[0].text());
    }
    term.parts().iter().for_each(|part| calls_in(part, out));
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::*;
    use crate::clauses::Units;
    use crate::edition::{self, Edition};
    use crate::known::Known;
    use crate::program::Files;
    use crate::{Read, lean_of, places};
    use versions::Versions;

    // An edition of a small language, and a proposal for it. Both are invented, and written the way the standard's are.

    const EDITION: &str = r##"<emu-clause id="sec-boxes">
  <h1>Boxes</h1>
  <emu-clause id="sec-boxof" type="abstract operation">
    <h1>BoxOf ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return _n_ - 1.
    </emu-alg>
  </emu-clause>
  <emu-clause id="sec-open" type="abstract operation">
    <h1>Open ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return BoxOf(_n_).
    </emu-alg>
  </emu-clause>
  <emu-clause id="sec-sizes">
    <h1>Sizes</h1>
    <emu-table id="table-sizes" caption="Sizes">
      <table>
        <tr>
          <th>Size</th>
          <th>Length</th>
        </tr>
        <tr>
          <td>~small~</td>
          <td>1</td>
        </tr>
      </table>
    </emu-table>
  </emu-clause>
  <emu-clause id="sec-letters">
    <h1>Letters</h1>
    <emu-grammar type="definition">
      Letter :::
        `a`
        `b`
      Word :::
        Letter
        Word Letter
    </emu-grammar>
  </emu-clause>
  <emu-clause id="sec-old" type="abstract operation">
    <h1>Old ( ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return 1.
    </emu-alg>
  </emu-clause>
</emu-clause>
<emu-annex id="sec-additional-ecmascript-features-for-web-browsers" normative>
  <h1>More</h1>
  <emu-annex id="sec-more" type="abstract operation">
    <h1>More ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return Open(_n_).
    </emu-alg>
  </emu-annex>
</emu-annex>
"##;

    const PROPOSAL: &str = r##"<emu-clause id="sec-lids">
  <h1>Lids</h1>
  <emu-import href="lids.html"></emu-import>
</emu-clause>
<emu-clause id="sec-amendments">
  <h1>Amendments</h1>
  <emu-clause id="sec-boxof" type="abstract operation">
    <h1>BoxOf ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return _n_ - <del>1</del><ins>Lid(_n_)</ins>.
    </emu-alg>
  </emu-clause>
  <emu-clause id="sec-more-sizes">
    <h1><a href="https://example.com/#sec-sizes">Sizes</a></h1>
    <p>[...]</p>
    <emu-table id="table-sizes" caption="Sizes">
      <table>
        <ins class="block">
        <tr>
          <td>~large~</td>
          <td>2</td>
        </tr>
        </ins>
      </table>
    </emu-table>
  </emu-clause>
</emu-clause>
<emu-clause id="sec-elsewhere">
  <h1>Another standard</h1>
  <emu-clause id="sec-elsewhere-more" type="abstract operation">
    <h1>Elsewhere ( ): an integer</h1>
    <emu-alg>
      1. Whatever stands here is not read.
    </emu-alg>
  </emu-clause>
</emu-clause>
"##;

    const LIDS: &str = r##"<emu-clause id="sec-lid" type="abstract operation">
  <h1>Lid ( _n_: an integer ): an integer</h1>
  <dl class="header">
  </dl>
  <emu-alg>
    1. Let _lid_ be the lid that sits on _n_.
    1. Return _lid_.
  </emu-alg>
</emu-clause>
<emu-clause id="sec-letters-with-lids">
  <h1>Letters with a lid</h1>
  <emu-grammar type="definition">
    Letter :::
      `a`
      `b`
      `c`
  </emu-grammar>
</emu-clause>
"##;

    /// The words that both use.
    const BOOK: &str = r##"[tables]
table-sizes: 1 2

[typenames]
integer

[param]
@param(required, $x, $t)
  _$x_: $t

[atom]
@var($x)
  _$x_
@math($n)
  $n:number
$f($xs...)
  $f($xs{,})

[sum]
$a - $b
  $a:sum - $b:product

[line]
let $x = $e
  Let _$x_ be $e.
return $e
  Return $e.
"##;

    /// The words that only the proposal uses, by their place.
    const OWN: &str = r##"[single]
$n - 2
  the lid that sits on $n
"##;

    const ABOUT: &str = "instead: Letter of sec-letters #91c2fca49b667914\n";

    /// The two texts in a directory of their own, with the words of the proposal by their place.
    struct Texts {
        root: PathBuf,
        edition: Edition,
        proposal: Edition,
    }

    impl Drop for Texts {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    impl Texts {
        fn new(name: &str) -> Texts {
            let root = std::env::temp_dir().join(format!("lean-web-later-{name}-{}", std::process::id()));
            let of = |name: &str| Edition {
                data: root.join("data").join(name),
                namespace: "Test.Gen".to_string(),
                ..Edition::new(name, &root.join("text").join(name))
            };
            let edition = of("small");
            let without = vec!["sec-elsewhere".to_string()];
            let proposal = Edition { of: Some(Box::new(edition.clone())), without, ..of("lids") };
            let texts = Texts { root, edition, proposal };
            for (edition, file, text) in [
                (&texts.edition, "spec.html", EDITION),
                (&texts.proposal, "spec.html", PROPOSAL),
                (&texts.proposal, "lids.html", LIDS),
            ] {
                texts.write(&edition.source.join(file), text);
            }
            texts.write(&texts.edition.data.join("phrasebook.txt"), BOOK);
            texts.write(&texts.proposal.data.join("about.txt"), ABOUT);
            texts.words(OWN);
            texts
        }

        fn write(&self, path: &Path, text: &str) {
            edition::write(path, text).expect("it is written");
        }

        /// Give the proposal a phrasebook with these words, which it has by their place.
        fn words(&self, words: &str) {
            let spec = self.proposal.text().expect("the text reads");
            let by_place = places::places(words, &spec).expect("the text has the words");
            self.write(&self.proposal.data.join("phrasebook.txt"), &by_place);
        }

        /// Put something in the place of something in a text of the proposal.
        fn change(&self, file: &str, old: &str, new: &str) -> &Texts {
            let path = self.proposal.source.join(file);
            let text = edition::read(&path).expect("it reads");
            assert_eq!(text.matches(old).count(), 1, "{old}");
            self.write(&path, &text.replace(old, new));
            self
        }

        fn made(&self) -> Result<Files> {
            lean_of(&Read::new(&self.edition)?, &[Read::new(&self.proposal)?])
        }

        fn error(&self) -> String {
            format!("{:#}", self.made().expect_err("it is refused"))
        }
    }

    fn lean(files: &Files, file: &str) -> String {
        let text = files.get(file).unwrap_or_else(|| panic!("no {file} among {:?}", files.keys()));
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// spec 010 FR10, spec 003 FR14: the edition with its later texts is a program of its own. The edition's program and the one with its annex
    /// are the same as without these texts, and no module of theirs has something of one: a release can have the ones and not the others.
    #[test]
    fn later_texts_have_a_program_of_their_own() {
        let texts = Texts::new("program");
        let made = texts.made().expect("both read");
        let without = lean_of(&Read::new(&texts.edition).expect("it reads"), &[]).expect("it generates");
        let (new, old): (Files, Files) =
            made.clone().into_iter().partition(|(file, _)| file.starts_with("AnnexB/Later/"));
        assert_eq!(old, without);
        let lid = lean(&new, "AnnexB/Later/Lids/Lid.lean");
        assert!(lid.contains("namespace Test.Gen.AnnexB.Later") && lid.contains("def «Lid» "), "{lid}");
        let program = lean(&new, "AnnexB/Later/Program.lean");
        for import in ["AnnexB.Program", "AnnexB.Later.Lids.Lid", "AnnexB.Later.Productions"] {
            assert!(program.contains(&format!("import Test.Gen.{import}")), "{program}");
        }
        assert!(!old.values().any(|text| text.contains("AnnexB.Later") || text.contains("Lid")), "{old:?}");
    }

    /// spec 010 FR10, spec 003 FR14, spec 007 FR12: whoever writes everything can do without a text that is not fetched, and is told so.
    /// Whoever checks what is there, or asks for the text, cannot.
    #[test]
    fn a_text_that_is_not_fetched_is_left_out_aloud() {
        let texts = Texts::new("fetched");
        let pin = |input: &str, version: &str| {
            format!(
                "[{input}]\ntitle = \"{input}\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"a test\" }}\n\n[{input}.versions.{version}]\nfiles = {{ \"spec.html\" = \"https://example.org\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n\n",
                "0".repeat(64)
            )
        };
        let external = pin("ecma262", "small") + &pin("lids", "one");
        let versions =
            Versions::parse(&texts.root, &external, "[latest]\necma262 = \"small\"\nlids = \"one\"\n");
        let versions = versions.expect("they read");
        let there = |input: &str, version: &str| {
            let path = texts.root.join("external").join(input);
            texts.write(&path.join(version).join("spec.html"), "");
            texts.write(&path.join(format!("{version}.sha256")), &format!("sha256:{}\n", "0".repeat(64)));
        };
        let about = "title: Lids\ninput: lids\nfile: spec.html\nedition: small\n";
        texts.write(&texts.proposal.data.join("about.txt"), about);
        let names = |can_do_without| -> Result<Vec<String>> {
            Ok(crate::later_of(&texts.edition, &versions, can_do_without)?
                .into_iter()
                .map(|text| text.name)
                .collect())
        };
        // The edition is transcribed here, so what is made of it alone needs its text as little.
        assert_eq!(names(true).expect("nothing is asked for"), Vec::<String>::new());
        there("ecma262", "small");
        assert_eq!(names(true).expect("the rest is there"), Vec::<String>::new());
        let error = names(false).expect_err("it is not there").to_string();
        assert_eq!(error, "Lids is not fetched; run `cargo xtask fetch lids`");
        there("lids", "one");
        assert_eq!(
            (names(true).expect("it is there"), names(false).expect("it is there")),
            (vec!["lids".into()], vec!["lids".into()])
        );
    }

    /// spec 010 FR10: a clause with the id of one of the edition takes its place, one that leaves out what stays adds to it, and a production
    /// takes the place of the one that `about.txt` names. What the text does not speak of stays as it is.
    #[test]
    fn a_clause_takes_the_place_of_one_or_adds_to_it() {
        let made = Texts::new("clauses").made().expect("both read");
        let clauses = lean(&made, "AnnexB/Later/Clauses.lean");
        assert!(clauses.contains("def «BoxOf» ") && clauses.contains(".call n%\"Lid\""), "{clauses}");
        assert!(!clauses.contains("def «Open» ") && !clauses.contains("def «Old» "), "{clauses}");
        let rows = "[(.enum n%\"small\", .math 1 1), (.enum n%\"large\", .math 2 1)]";
        assert!(clauses.contains(rows), "{clauses}");
        assert!(lean(&made, "Clauses/Sizes.lean").contains("[(.enum n%\"small\", .math 1 1)]"));
        let grammar = lean(&made, "AnnexB/Later/Grammar.lean");
        assert!(grammar.contains("def «Letter» ") && grammar.contains("n%\"Letter.3\""), "{grammar}");
        assert!(!grammar.contains("def «Word» "), "{grammar}");
        // The clauses about another standard are not read.
        assert!(!made.values().any(|text| text.contains("Elsewhere")));
    }

    /// spec 010 FR10: where nothing is committed of what a text says, every line of it has to be read each time, and the error says where
    /// one is that is not.
    #[test]
    fn every_line_of_a_later_text_is_read() {
        let texts = Texts::new("lines");
        let error = texts.change("lids.html", "Return _lid_.", "Give _lid_ back.").error();
        assert!(error.contains("1 lines are not read") && error.contains("lids.html:7: "), "{error}");
        assert!(texts.change("lids.html", "Give _lid_ back.", "Return _lid_.").made().is_ok());
        let error = texts.change("spec.html", "<del>1</del>", "<del>one</del> not").error();
        assert!(error.contains("12: no reading as line"), "{error}");
    }

    /// spec 010 FR3: what is read of a later text prints it, with the changes made that it says.
    #[test]
    fn a_later_text_goes_around() {
        let texts = Texts::new("around");
        let spec = texts.proposal.text().expect("it reads");
        assert!(Read::new(&texts.proposal).expect("it reads").check(&spec).expect("it is compared"));
    }

    /// spec 010 FR10: what a text takes the place of is there, and it says so where it defines something again.
    #[test]
    fn what_a_later_text_changes_is_there() {
        let about = |texts: &Texts, text: &str| texts.write(&texts.proposal.data.join("about.txt"), text);
        let texts = Texts::new("there");
        about(&texts, "");
        assert!(texts.error().contains("it defines |Letter|, which the edition has"), "{}", texts.error());
        about(&texts, "instead: Letter of sec-old #0\n");
        assert!(
            texts.error().contains("the edition's sec-old has no production Letter"),
            "{}",
            texts.error()
        );
        about(&texts, "instead: Letter of sec-new #0\n");
        assert!(texts.error().contains("the edition's sec-new defines nothing"), "{}", texts.error());
        about(&texts, ABOUT);
        texts.change("lids.html", "Lid ( _n_: an integer )", "Old ( _n_: an integer )");
        texts.change("spec.html", "Lid(_n_)", "Old(_n_)");
        assert!(texts.error().contains("it defines Old, which the edition has"), "{}", texts.error());
        texts.change("lids.html", "Old ( _n_: an integer )", "Lid ( _n_: an integer )");
        texts.change("spec.html", "Old(_n_)", "Lid(_n_)");
        assert!(texts.made().is_ok());
        // The rows of a table that the edition does not have, and rows of another width.
        texts.change("spec.html", "#sec-sizes", "#sec-letters");
        assert!(texts.error().contains("the edition's sec-letters has no table-sizes"), "{}", texts.error());
        texts.change("spec.html", "#sec-letters", "#sec-sizes");
        texts.change("spec.html", "#sec-sizes", "#sec-width");
        assert!(
            texts.error().contains("the heading leads to sec-width, which the edition does not have"),
            "{}",
            texts.error()
        );
        texts.change("spec.html", "#sec-width", "#sec-sizes");
        // A row for something that has one.
        texts.change("spec.html", "<td>~large~</td>", "<td>~small~</td>");
        assert!(texts.error().contains("table-sizes has a row for ~small~ already"), "{}", texts.error());
        texts.change("spec.html", "<td>~small~</td>", "<td>~large~</td>");
        // One clause can not be in the place of two.
        texts.change("spec.html", "id=\"sec-boxof\"", "id=\"sec-boxof\" oldids=\"sec-old\"");
        assert!(
            texts.error().contains("a clause in the place of several: sec-boxof, sec-old"),
            "{}",
            texts.error()
        );
    }

    /// spec 010 FR10: an operation that a text has under another name now is called by its new one, and so is a nonterminal.
    #[test]
    fn an_operation_that_is_gone_is_not_called() {
        let texts = Texts::new("gone");
        texts.change("spec.html", "<h1>BoxOf (", "<h1>BoxFor (");
        assert!(
            texts.error().contains("a step calls BoxOf, and nothing defines it any more"),
            "{}",
            texts.error()
        );
        texts.change("spec.html", "<h1>BoxFor (", "<h1>BoxOf (").change(
            "lids.html",
            "Letter :::",
            "Lidded :::",
        );
        let expected = "|Word| still has |Letter|, and nothing defines it any more";
        assert!(texts.error().contains(expected), "{}", texts.error());
    }

    /// spec 010 FR10: two texts that change the same clause do not fit together, and neither do two that define the same.
    #[test]
    fn two_later_texts_change_different_things() {
        let texts = Texts::new("two");
        let read = || Read::new(&texts.proposal).expect("it reads");
        let other =
            Read { edition: Edition { name: "caps".to_string(), ..texts.proposal.clone() }, ..read() };
        let error = lean_of(&Read::new(&texts.edition).expect("it reads"), &[read(), other]);
        let error = format!("{:#}", error.expect_err("they change the same"));
        let expected = "in the text caps: it changes |Letter| of the edition, and lids does too";
        assert!(error.contains(expected), "{error}");
    }

    /// spec 010 FR7, FR10: a later text has corrections of its own. An alternative of a grammar is named by its number and by that of what
    /// stands there.
    #[test]
    fn a_later_text_is_corrected() {
        let texts = Texts::new("corrected");
        let with = |number: &str| {
            let text = format!(
                "correction x\n  in sec-letters-with-lids\n  production Letter, alternative 3 #{number}\n  becomes\n    `d`\n"
            );
            texts.write(&texts.proposal.data.join("corrections.txt"), &text);
        };
        with(&places::number_of("`c`"));
        let grammar = lean(&texts.made().expect("it fits"), "AnnexB/Later/Grammar.lean");
        assert!(grammar.contains("0x64") && !grammar.contains("0x63"), "{grammar}");
        with(&places::number_of("`e`"));
        assert!(texts.error().contains("alternative 3 of Letter has the number"), "{}", texts.error());
    }

    /// spec 010 FR7, FR10: where a clause takes the place of a corrected one, the correction is not lost without a word.
    #[test]
    fn a_correction_is_not_lost() {
        let texts = Texts::new("lost");
        let text = |step: &str, becomes: &str| {
            format!(
                "correction one-less\n  in sec-boxof BoxOf\n  step 1\n    {step}\n  becomes\n    {becomes}\n"
            )
        };
        texts.write(&texts.edition.data.join("corrections.txt"), &text("return n - 1", "return n"));
        let expected =
            "in the text lids: it takes the place of sec-boxof, which the correction one-less is about";
        assert_eq!(texts.error(), expected);
        texts.write(&texts.proposal.data.join("corrections.txt"), &text("return n - Lid(n)", "return n"));
        assert!(texts.made().is_ok());
        // The production that the text has another one for.
        let production = "correction no-b\n  in sec-letters\n  production\n    Letter :::\n      `a`\n      `b`\n  becomes\n    Letter :::\n      `a`\n";
        texts.write(&texts.edition.data.join("corrections.txt"), production);
        let expected = "in the text lids: it takes the place of |Letter|, which the correction no-b is about";
        assert_eq!(texts.error(), expected);
    }

    /// spec 010 FR10: a clause in the place of another was written for the steps that the edition has, or somebody has looked at what differs.
    #[test]
    fn what_a_text_was_written_for_is_what_the_edition_has() {
        let texts = Texts::new("base");
        let spec = texts.proposal.text().expect("it reads");
        let check =
            || Read::new(&texts.proposal).expect("it reads").check(&spec).map_err(|e| format!("{e:#}"));
        assert_eq!(check(), Ok(true));
        let edition = texts.edition.source.join("spec.html");
        texts.write(&edition, &EDITION.replace("Return _n_ - 1.", "Return _n_ - 3."));
        let error = check().unwrap_err();
        for said in [
            "differs: sec-boxof #",
            "before the changes has:\n    1. Return _n_ - 1.",
            "has:\n    1. Return _n_ - 3.",
        ] {
            assert!(error.contains(said), "{said}\n{error}");
        }
        let line = error.lines().find(|line| line.starts_with("differs: ")).expect("it says how").to_string();
        let about = texts.proposal.data.join("about.txt");
        texts.write(&about, &format!("{ABOUT}{line}\n"));
        assert_eq!(check(), Ok(true));
        texts.write(&edition, EDITION);
        assert!(check().unwrap_err().contains("nothing differs like this any more: sec-boxof #"));
        // Another heading, by now.
        texts.write(&about, ABOUT);
        texts.write(
            &edition,
            &EDITION.replace("BoxOf ( _n_: an integer )", "BoxOf ( _n_: an integer, _m_: an integer )"),
        );
        let error = check().unwrap_err();
        assert!(
            error.contains("has:\n    BoxOf ( _n_: an integer, _m_: an integer ): an integer"),
            "{error}"
        );
        // A production that has another alternative by now, in the place of which the text has its own.
        texts.write(&edition, &EDITION.replace("        `b`\n", "        `b`\n        `z`\n"));
        assert!(
            texts.error().contains("the edition's production of Letter has the number"),
            "{}",
            texts.error()
        );
        // A row that is there to show where the new one goes: it might not be the edition's any more.
        texts.write(&edition, EDITION);
        texts.change("spec.html", "        <ins class=\"block\">\n        <tr>", "        <tr>\n          <td>~tiny~</td>\n          <td>1</td>\n        </tr>\n        <ins class=\"block\">\n        <tr>");
        let error =
            Read::new(&texts.proposal).expect("it reads").check(&texts.proposal.text().expect("it reads"));
        let error = format!("{:#}", error.unwrap_err());
        assert!(
            error.contains(
                "sec-more-sizes shows a row that is not new, and only new ones are read: <td>~tiny~</td>"
            ),
            "{error}"
        );
    }

    /// spec 010 FR12, spec 004 FR25: the sentences of a text without layouts have their marks in a file, each by the name of its unit.
    #[test]
    fn a_text_without_layouts_has_its_marks_in_a_file() {
        let texts = Texts::new("marks");
        texts.change(
            "lids.html",
            "  <h1>Letters with a lid</h1>\n",
            "  <h1>Letters with a lid</h1>\n  <p>A lid can sit on a letter.</p>\n",
        );
        let layout = || {
            let read = Read::new(&texts.proposal)?;
            let part = read.transcribed.into_iter().find(|part| part.layout.contains("A lid can sit"));
            anyhow::Ok(part.expect("a part has the sentence").layout)
        };
        assert!(layout().expect("it reads").contains("<p>A lid can sit on a letter.</p>"));
        let marks = |text: &str| texts.write(&texts.proposal.data.join("marks.txt"), text);
        marks("# What we say.\nsec-letters-with-lids/prose-1 reader\n");
        assert!(layout().expect("it reads").contains("<p>{{= reader}}A lid can sit on a letter.</p>"));
        for (text, expected) in [
            (
                "sec-letters-with-lids/prose-2 reader\n",
                "marks.txt of lids has no such units: sec-letters-with-lids/prose-2",
            ),
            ("sec-lid/prose-1 nonsense\n", "the mark of sec-lid/prose-1"),
            ("sec-lid/prose-1 reader\nsec-lid/prose-1 head\n", "sec-lid/prose-1 has two marks"),
        ] {
            marks(text);
            let error = format!("{:#}", layout().unwrap_err());
            assert!(error.contains(expected), "{error}");
        }
    }

    /// spec 010 FR1, FR10: an operation that a text leaves to an implementation has the steps that ours has, and only one that it leaves.
    #[test]
    fn what_a_text_leaves_open_has_our_steps() {
        let texts = Texts::new("open");
        let ours = |id: &str, header: &str| {
            texts.words(&format!("{OWN}\n[implementation]\nclause {id}\n\n  {header}\n    return 7\n"));
        };
        let steps = "    1. Let _lid_ be the lid that sits on _n_.\n    1. Return _lid_.\n";
        ours("sec-lid", "operation Lid(n: integer): integer");
        assert!(texts.error().contains("the text has steps for Lid"), "{}", texts.error());
        let ours = |id: &str, header: &str| {
            let text = format!("[implementation]\nclause {id}\n\n  {header}\n    return 7\n");
            texts.write(&texts.proposal.data.join("phrasebook.txt"), &text);
        };
        texts.change("lids.html", steps, "").change("lids.html", "  <emu-alg>\n  </emu-alg>\n", "");
        texts.change(
            "lids.html",
            "type=\"abstract operation\"",
            "type=\"implementation-defined abstract operation\"",
        );
        ours("sec-lid", "implementation operation Lid(n: integer): integer");
        let new = lean(&texts.made().expect("it is given"), "AnnexB/Later/Lids/Lid.lean");
        assert!(new.contains(".math 7 1"), "{new}");
        ours("sec-lid", "implementation operation Lid(): integer");
        assert!(texts.error().contains("sec-lid does not declare implementation operation Lid(): integer"));
    }

    /// spec 004 FR25: a later text has units like its edition, under the name of its input. What its steps and its words mean is what it defines
    /// itself, and else what the edition does. Of a chapter about another standard nothing is done.
    #[test]
    fn a_later_text_has_units() {
        let texts = Texts::new("units");
        texts.change("lids.html", "Return _lid_.", "Return Open(_lid_).");
        texts.change(
            "lids.html",
            "  <h1>Letters with a lid</h1>\n",
            "  <h1>Letters with a lid</h1>\n  <p>A <dfn>lidded letter</dfn> has one more.</p>\n",
        );
        let proposal = Edition { input: "example-lids".to_string(), ..texts.proposal.clone() };
        let units =
            Units::new(&Known::default(), &proposal).and_then(|units| units.all()).expect("they are counted");
        let of =
            |name: &str| units.iter().find(|unit| unit.unit == name).unwrap_or_else(|| panic!("no {name}"));
        assert!(units.iter().all(|unit| unit.text == "example-lids"));
        let state = |name: &str| {
            let unit = of(name);
            let list = |all: &BTreeSet<String>| all.iter().cloned().collect::<Vec<_>>().join(", ");
            (list(&unit.waits), list(&unit.uses), unit.page.display().to_string())
        };
        let file = |name: &str| name.to_string();
        assert_eq!(state("sec-lid"), (String::new(), "ecma262:sec-open".to_string(), file("lids.html")));
        assert_eq!(
            state("sec-boxof"),
            (String::new(), "example-lids:sec-lid".to_string(), file("spec.html"))
        );
        assert_eq!(state("sec-letters-with-lids/production-1").0, "");
        assert_eq!(state("sec-letters-with-lids/definition-1").0, "a sentence outside a list");
        assert_eq!(state("sec-elsewhere-more").0, "an algorithm that is no data yet");
        // The edition's own units are as they were.
        let edition = Units::new(&Known::default(), &texts.edition)
            .and_then(|units| units.all())
            .expect("they are counted");
        let open = edition.iter().find(|unit| unit.unit == "sec-open").expect("it is there");
        assert_eq!(open.uses, BTreeSet::from(["ecma262:sec-boxof".to_string()]));
    }
}
