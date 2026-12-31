//! What the tables say that are not about the entries of a dictionary (spec 070 FR3): operators, flags, characters and their codes, and names or
//! numbers with what each means. `rows.txt` says what the columns of each are, and a row is a term of the type that it names there.
//!
//! Each cell is printed back from what was read of it, and has to have the same letters. Three kinds of columns say their own words there: those
//! that nobody reads (`picture`), objects, whose reader takes nothing else, and words, which stand here as numbers. Only what a file has too, such
//! as names, and signs go into Lean as they are: the words of the text may not be passed on (spec 003 FR14).

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::structure::{Letter, Script};

use crate::entries::{Reference, in_parentheses, of_a_cell, references, said, sentences};
use crate::formulas::formula;
use crate::phrases::{Phrases, Reading, decimal, object, string};
use crate::text::{Cell, Form as Kind, Paragraph, Table};
use crate::words::{Word, print, words as words_of};

/// How each table is read.
const ROWS: &str = include_str!("rows.txt");

pub struct Form {
    pub number: &'static str,
    pub name: &'static str,
    /// The module that the table goes into.
    pub module: &'static str,
    /// The type of a row; nothing for a table that is an example, or is read with its clause.
    pub row: Option<&'static str>,
    /// Whether nobody reads it here, though it says something.
    pub is_open: bool,
    columns: Vec<Column>,
    options: BTreeSet<&'static str>,
    /// The field that a head or a heading is.
    heading: Option<&'static str>,
}

struct Column {
    kind: &'static str,
    field: &'static str,
    goes_on: bool,
    may_be_empty: bool,
}

impl Column {
    /// The letters of a cell that have to be read: all but the spaces, and but the marks between the words of a row of them. A number with
    /// letters and an answer can begin with a large one.
    fn letters(&self, text: &str) -> String {
        let is_between = |c: &char| BETWEEN.iter().any(|mark| mark.starts_with(*c));
        let is_letter = |c: &char| match self.kind {
            "words" | "list" | "forms" | "destination" => !is_between(c),
            _ => true,
        };
        let letters = text.chars().filter(|c| !c.is_whitespace()).filter(is_letter);
        match self.kind {
            "hex" | "unicode" | "yes" => letters.flat_map(char::to_lowercase).collect(),
            _ => letters.collect(),
        }
    }
}

/// The forms, in the order of the list.
pub fn forms() -> Result<Vec<Form>> {
    let mut found: Vec<Form> = Vec::new();
    let mut module = "";
    for line in ROWS.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        if let Some(name) = line.strip_prefix('[').and_then(|line| line.strip_suffix(']')) {
            module = name;
            continue;
        }
        let form = form(line, module).with_context(|| format!("rows.txt: `{line}`"))?;
        let is_new = !found.iter().any(|own| own.number == form.number || own.name == form.name);
        ensure!(is_new, "rows.txt has the number or the name of `{line}` twice");
        found.push(form);
    }
    Ok(found)
}

fn form(line: &'static str, module: &'static str) -> Result<Form> {
    let mut words = line.split(' ');
    let number = words.next().context("no number")?;
    let name = words.next().context("no name")?;
    let (row, is_open) = match words.next() {
        Some("example") => (None, false),
        Some("open") => (None, true),
        row => (Some(row.context("no type")?), false),
    };
    let mut form = Form {
        number,
        name,
        module,
        row,
        is_open,
        columns: Vec::new(),
        options: BTreeSet::new(),
        heading: None,
    };
    for word in words {
        let whole = word.trim_end_matches(['^', '?']);
        let marks = &word[whole.len()..];
        let (kind, field) = whole.split_once(':').unwrap_or((whole, whole));
        match kind {
            "beside" | "headless" | "heads" => _ = form.options.insert(kind),
            "heading" | "turned" => {
                form.options.insert(kind);
                form.heading = Some(field);
            }
            _ => form.columns.push(Column {
                kind,
                field,
                goes_on: marks.contains('^'),
                may_be_empty: marks.contains('?'),
            }),
        }
    }
    ensure!(form.row.is_some() != form.columns.is_empty(), "a row has a type and columns, or neither");
    Ok(form)
}

/// What a field is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    One(String),
    List(Vec<String>),
}

/// What is read of a row.
#[derive(Clone, Debug, Default)]
pub struct Row {
    /// The fields with their terms, those that several columns have only once.
    pub fields: Vec<(String, Term)>,
    pub needs: Vec<String>,
    pub refers: Vec<Reference>,
    pub prose: Vec<Vec<Word>>,
    /// Notes and examples, because of which nothing has to be.
    pub notes: usize,
    /// How often each of the names in the next column is there.
    times: Vec<Vec<Word>>,
    /// The letters of the cell that is being read, printed from what was read of it.
    said: String,
}

impl Row {
    fn field(&mut self, name: &str, term: String) -> Result<()> {
        self.has(name, Term::One(term))
    }

    fn list(&mut self, name: &str, items: Vec<String>) -> Result<()> {
        self.has(name, Term::List(items))
    }

    fn has(&mut self, name: &str, term: Term) -> Result<()> {
        match self.fields.iter().find(|(own, _)| own == name) {
            Some((_, own)) => {
                ensure!(*own == term, "`{name}` is {own:?} in one column and {term:?} in another");
            }
            None => self.fields.push((name.to_string(), term)),
        }
        Ok(())
    }

    fn say(&mut self, text: &str) {
        self.said.push_str(text);
    }

    /// Words that are a sentence, or that nobody reads.
    fn say_words(&mut self, words: &[Word]) {
        words.iter().for_each(|word| self.say(&word.text));
    }

    fn need(&mut self, reading: &Reading) {
        reading.words.iter().for_each(|word| self.say(word));
        self.needs.push(reading.term.clone());
    }

    fn refer(&mut self, reference: Reference) {
        if !self.refers.contains(&reference) {
            self.refers.push(reference);
        }
    }

    /// The row as a term of Lean, field by field, with those lists that are not empty.
    pub fn terms(&self) -> Vec<(String, Term)> {
        let refers = self.refers.iter().map(Reference::term).collect::<Vec<_>>();
        let prose = self.prose.iter().map(|sentence| said(sentence)).collect::<Vec<_>>();
        let lists = [("needs", self.needs.clone()), ("refers", refers), ("prose", prose)];
        let lists = lists.into_iter().filter(|(_, items)| !items.is_empty());
        let lists = lists.map(|(name, items)| (name.to_string(), Term::List(items)));
        self.fields.iter().cloned().chain(lists).collect()
    }
}

/// The rows of a table.
pub fn rows(table: &Table, form: &Form, phrases: &Phrases) -> Result<Vec<Row>> {
    let mut found: Vec<Row> = Vec::new();
    let mut heading: Option<String> = None;
    let mut is_new = false;
    let mut above: Vec<Option<Cell>> = vec![None; form.columns.len()];
    for mut cells in lines(table, form)? {
        let shown = cells.iter().map(Cell::text).collect::<Vec<_>>().join(" | ");
        let at = || format!("table {}, `{shown}`", table.number);
        // A head or a heading is known by the number of its words.
        let number = |cell: &Cell| said(&of_a_cell(cell).concat());
        if form.options.contains("turned") {
            heading = cells.pop().map(|cell| number(&cell));
        } else if form.heading.is_some() && cells.len() == 1 {
            ensure!(!is_new, "{}: nothing is below the heading before it", at());
            (heading, is_new) = (Some(number(&cells[0])), true);
            continue;
        }
        is_new = false;
        ensure!(cells.len() == form.columns.len(), "{}: it has {} cells", at(), cells.len());
        let mut row = Row::default();
        for ((column, cell), above) in form.columns.iter().zip(&cells).zip(&mut above) {
            let is_above = column.goes_on && is_empty(cell);
            let cell = if is_above { above.as_ref().with_context(at)? } else { cell };
            self::cell(column, cell, phrases, &mut row)
                .with_context(|| format!("{}: {}", at(), column.field))?;
            let (said, there) = (std::mem::take(&mut row.said), of_a_cell(cell).concat());
            let there: String = there.iter().map(|word| word.text.as_str()).collect();
            let is_same = column.letters(&said) == column.letters(&there);
            ensure!(is_same, "{}: `{there}` is read as `{said}`", at());
            if column.goes_on && !is_above {
                *above = Some(cell.clone());
            }
        }
        if let (Some(field), Some(heading)) = (form.heading, &heading) {
            row.field(field, heading.clone())?;
        }
        found.push(row);
    }
    ensure!(
        !found.is_empty() && !is_new,
        "table {} has no rows, or none below its last heading",
        table.number
    );
    Ok(found)
}

/// The rows as the form has them: without those that are empty or a head again, those that stand beside each other one after the other, and
/// each cell of a turned table with its head.
fn lines(table: &Table, form: &Form) -> Result<Vec<Vec<Cell>>> {
    let has = |option: &str| form.options.contains(option);
    let texts = |cells: &[Cell]| cells.iter().map(Cell::text).collect::<Vec<_>>();
    let mut rows: Vec<Vec<Cell>> = table.rows.clone();
    if has("headless") {
        rows.insert(0, table.head.clone());
    }
    if has("heads") {
        let head = texts(&rows[0]);
        rows.retain(|row| texts(row) != head);
    }
    if has("turned") {
        let is_below = |row: &Vec<Cell>| row.iter().skip(table.head.len()).all(is_empty);
        ensure!(rows.iter().all(is_below), "table {} has a cell without a head", table.number);
        let below = |(at, head): (usize, &Cell)| {
            let cells = rows.iter().filter_map(|row| row.get(at)).filter(|cell| !is_empty(cell));
            cells.map(|cell| vec![cell.clone(), head.clone()]).collect::<Vec<_>>()
        };
        rows = table.head.iter().enumerate().flat_map(below).collect();
    }
    if has("beside") {
        // An empty column stands between them.
        let width = form.columns.len() + 1;
        let is_whole = |row: &Vec<Cell>| (row.len() + 1).is_multiple_of(width);
        ensure!(rows.iter().all(is_whole), "table {}: rows of another width", table.number);
        let between = rows.iter().flat_map(|row| row.iter().skip(width - 1).step_by(width));
        ensure!(between.clone().all(is_empty), "table {}: something is between its columns", table.number);
        let count = rows.iter().map(|row| (row.len() + 1) / width).max().unwrap_or(0);
        let one = |at: usize| rows.iter().filter_map(move |row| row.get(at * width..(at + 1) * width - 1));
        rows = (0..count).flat_map(one).map(<[Cell]>::to_vec).collect();
    }
    rows.retain(|row| !row.iter().all(is_empty));
    Ok(rows)
}

fn is_empty(cell: &Cell) -> bool {
    cell.text().trim().is_empty()
}

/// Read a cell, and say what was read.
fn cell(column: &Column, cell: &Cell, phrases: &Phrases, row: &mut Row) -> Result<()> {
    let paragraphs = of_a_cell(cell);
    let words = paragraphs.concat();
    let text = print(&words);
    let field = column.field;
    // What a character looks like can be a dash itself.
    let is_nothing = text.is_empty() || column.kind != "sign" && matches!(text.as_str(), "—" | "–");
    let optional = |term: String| if column.may_be_empty { format!("some {term}") } else { term };
    if is_nothing && column.may_be_empty {
        row.say(&text);
        return Ok(());
    }
    match column.kind {
        "picture" => row.say_words(&words),
        // The first paragraph, and sentences behind it.
        "sign" | "said" => {
            let first = paragraphs.first().context("no words")?;
            let sign: String = first.iter().map(|word| word.text.as_str()).collect();
            let term = if column.kind == "sign" { string(&sign) } else { said(first) };
            row.say(&sign);
            row.field(field, optional(term))?;
            paragraphs[1..].iter().for_each(|rest| sentences_of(rest, row));
        }
        "category" | "levels" | "elements" => {
            let reading = phrases.whole(column.kind, &words)?;
            let reading = reading.with_context(|| format!("no phrase of `{}` has `{text}`", column.kind))?;
            reading.words.iter().for_each(|word| row.say(word));
            match column.kind {
                "category" => row.field(field, reading.term)?,
                _ => row.list(field, crate::entries::terms(&reading.term))?,
            }
        }
        "name" => {
            // A number above the line is the one of a note below the table.
            let is_above = |letter: &&Letter| letter.script == Script::Above;
            let letters = || cell.paragraphs.iter().flat_map(|paragraph| &paragraph.letters);
            let note: String = letters().filter(is_above).map(|letter| letter.text.as_str()).collect();
            if !note.is_empty() {
                row.field("footnote", format!("some {}", note.parse::<u32>()?))?;
            }
            let without = |paragraph: &Paragraph| {
                words_of(
                    &paragraph.letters.iter().filter(|letter| !is_above(letter)).cloned().collect::<Vec<_>>(),
                )
            };
            // The same one can stand beside each of its forms.
            let all: Vec<Vec<Word>> = cell.paragraphs.iter().map(without).collect();
            let names = all.iter().map(|words| of_a_name(words)).collect::<Result<Vec<_>>>()?;
            let (name, behind) = names.first().context("no name")?.clone();
            ensure!(names.iter().all(|(own, _)| *own == name), "it has two names");
            ensure!(names[1..].iter().all(|(_, rest)| rest.is_empty()), "something is behind it again");
            row.say(&format!("{name}{note}"));
            behind_a_name(behind, phrases, row)?;
            names[1..].iter().for_each(|_| row.say(&name));
            if phrases.whole("no-name", &paragraphs[0])?.is_some() {
                ensure!(column.may_be_empty, "no name");
                return Ok(());
            }
            row.field(field, optional(string(&name)))?;
        }
        "titled" => {
            let from = words.iter().position(|word| word.text == "(").unwrap_or(words.len());
            if from > 0 {
                row.say_words(&words[..from]);
                row.field("name", format!("some {}", said(&words[..from])))?;
            }
            if let Some((alias, rest)) = in_parentheses(&words[from..]) {
                ensure!(rest.is_empty(), "`{}` stands behind the names", print(rest));
                row.say(&format!("({})", print(alias)));
                row.field("alias", format!("some {}", said(alias)))?;
            }
        }
        // `A SIGN (0Ah) (AS)`
        "coded" => match words.iter().position(|word| word.text == "(") {
            Some(from) => {
                let (code, rest) = in_parentheses(&words[from..]).context("a parenthesis without an end")?;
                let digits = print(code).strip_suffix('h').map(str::to_string).context("no number")?;
                let code = u32::from_str_radix(&digits, 16)?;
                row.say(&format!("{}({code:02X}h)", print(&words[..from])));
                row.field("name", format!("some {}", said(&words[..from])))?;
                row.field("code", format!("some {code}"))?;
                if let Some((alias, rest)) = in_parentheses(rest) {
                    ensure!(rest.is_empty(), "`{}` stands behind the names", print(rest));
                    row.say(&format!("({})", print(alias)));
                    row.field("alias", format!("some {}", said(alias)))?;
                }
            }
            None => sentences_of(&words, row),
        },
        // `2.x.y.z`: only the first number says something.
        "version" => {
            let number = text.strip_suffix(".x.y.z").context("no version")?.parse::<u32>()?;
            row.say(&format!("{number}.x.y.z"));
            row.field(field, number.to_string())?;
        }
        // `\0 (0x5c 0x30)`: some characters, and then their bytes.
        "bytes" => {
            let from = words.iter().position(|word| word.text == "(").context("no bytes")?;
            let shown: String = words[..from].iter().map(|word| word.text.as_str()).collect();
            let (inside, rest) = in_parentheses(&words[from..]).context("a parenthesis without an end")?;
            ensure!(rest.is_empty(), "`{}` stands behind the bytes", print(rest));
            let byte = |word: &Word| u8::from_str_radix(word.text.strip_prefix("0x")?, 16).ok();
            let bytes: Option<Vec<u8>> = inside.iter().map(byte).collect();
            ensure!(bytes.as_deref() == Some(shown.as_bytes()), "`{text}` has other bytes");
            let bytes: Vec<String> = shown.bytes().map(|byte| format!("{byte:#04x}")).collect();
            row.say(&format!("{shown}({})", bytes.concat()));
            row.list(field, bytes)?;
        }
        "words" => {
            let items = several(&words);
            row.say(&items.concat());
            row.list(field, strings(&items))?;
        }
        "list" => {
            let items: Vec<String> = words.split(|word| word.text == ",").map(print).collect();
            row.say(&items.concat());
            row.list(field, if is_nothing { vec![] } else { strings(&items) })?;
        }
        "forms" => {
            let forms: Vec<Vec<String>> = paragraphs.iter().map(|words| several(words)).collect();
            row.say(&forms.concat().concat());
            row.list(field, forms.iter().map(|items| format!("[{}]", strings(items).join(", "))).collect())?;
        }
        // Each in a paragraph, with its version behind it, which is a sentence here.
        "names" => {
            let mut names = Vec::new();
            for words in paragraphs {
                let name = words.first().context("no name")?.text.clone();
                row.say(&name);
                names.push(name);
                if words.len() > 1 {
                    row.say_words(&words[1..]);
                    row.prose.push(words);
                }
            }
            row.list(field, strings(&names))?;
        }
        "decimal" | "hex" | "octal" | "unicode" => {
            // The last item of a table can stand for all that come behind it.
            let (text, rest) = match text.strip_suffix(" …") {
                Some(number) => {
                    row.field("isRepeated", "true".to_string())?;
                    (number, "…")
                }
                None => (text.as_str(), ""),
            };
            let (base, sign) = match column.kind {
                "decimal" => (10, ""),
                "octal" => (8, ""),
                "hex" if text.starts_with("0x") => (16, "0x"),
                "hex" => (16, ""),
                _ => (16, "U+"),
            };
            let digits = text.strip_prefix(sign).with_context(|| format!("`{text}` has no `{sign}`"))?;
            let number =
                u32::from_str_radix(digits, base).with_context(|| format!("`{text}` is no number"))?;
            let width = digits.len();
            let again = match base {
                10 => format!("{number:0width$}"),
                8 => format!("{number:0width$o}"),
                _ => format!("{number:0width$X}"),
            };
            row.say(&format!("{sign}{again}{rest}"));
            row.field(field, optional(number.to_string()))?;
        }
        "bits" => {
            let (first, last) = text.split_once(" - ").unwrap_or((&text, &text));
            let (first, last) = (first.parse::<u32>()?, last.parse::<u32>()?);
            row.say(&if first == last { first.to_string() } else { format!("{first}-{last}") });
            row.field(field, format!("({first}, {last})"))?;
        }
        "yes" => {
            let is = phrases.whole("yes", &words[..1])?;
            let is = is.with_context(|| format!("`{text}` is neither yes nor no"))?;
            is.words.iter().for_each(|word| row.say(word));
            row.field(field, is.term)?;
            // `Yes, only for …`
            if let [_, comma, rest @ ..] = words.as_slice() {
                ensure!(comma.text == ",", "`{text}` goes on without a comma");
                row.say_words(&words[1..]);
                row.prose.push(rest.to_vec());
            }
        }
        "object" => match object(&words).filter(|(_, length)| *length == words.len()) {
            // Its reader takes nothing that is no object, so the words are its own.
            Some((object, _)) => {
                row.say_words(&words);
                row.field(field, format!("some {object}"))?;
            }
            None => paragraphs.iter().for_each(|words| sentences_of(words, row)),
        },
        "kinds" | "needs" => {
            let reading = phrases.whole(column.kind, &words)?;
            let reading = reading.with_context(|| format!("no phrase of `{}` has `{text}`", column.kind))?;
            if !reading.left.is_empty() {
                row.prose.push(words.clone());
            }
            reading.words.iter().for_each(|word| row.say(word));
            match column.kind {
                "needs" => row.needs.push(reading.term),
                _ => row.list(field, crate::entries::terms(&reading.term))?,
            }
        }
        "refers" => {
            // The titles of what it refers to are said nowhere else, and no other word is taken.
            row.say_words(&words);
            row.refers.extend(only_references(&words)?);
        }
        "prose" => {
            for (at, (words, paragraph)) in paragraphs.iter().zip(&cell.paragraphs).enumerate() {
                if matches!(words[0].text.as_str(), "NOTE" | "EXAMPLE") && paragraph.form != Kind::Figure {
                    row.say_words(words);
                    row.notes += 1;
                } else if at == 0 {
                    prose(words, phrases, row);
                } else {
                    // What it begins with holds for this paragraph and not for the row.
                    sentences_of(words, row);
                }
            }
        }
        "sentences" => {
            row.say_words(&words);
            let all: Vec<&[Word]> = paragraphs.iter().flat_map(|words| sentences(words)).collect();
            row.list(field, all.iter().map(|sentence| said(sentence)).collect())?;
            row.prose.extend(all.into_iter().map(<[Word]>::to_vec));
        }
        "program" => {
            let from = paragraphs.iter().position(|words| words[0].text == "{").context("no program")?;
            paragraphs[..from].iter().for_each(|words| sentences_of(words, row));
            let program: Vec<String> =
                paragraphs[from..].concat().into_iter().map(|word| word.text).collect();
            row.say(&program.concat());
            row.field("formula", formula(&program)?)?;
        }
        "destination" => {
            let [open, page, name, parameters @ .., close] = words.as_slice() else {
                bail!("it is too short")
            };
            ensure!(
                [open, page, close].map(|word| word.text.as_str()) == ["[", "page", "]"],
                "it is of no page"
            );
            let name = name.text.strip_prefix('/').context("no name")?;
            let parameters = several(parameters);
            row.say(&format!("[page/{name}{}]", parameters.concat()));
            row.field("name", string(name))?;
            row.list("parameters", strings(&parameters))?;
        }
        "size" => {
            let own = references(&words);
            let size = match (own.as_slice(), words.as_slice()) {
                ([], _) => {
                    let bits = text.parse::<u32>()?;
                    row.say(&bits.to_string());
                    format!(".bits {bits}")
                }
                // `See "Table 8 — X", item 3`
                ([Reference::Table(number)], [see, .., item, last])
                    if see.text == "See" && item.text == "item" =>
                {
                    row.say_words(&words);
                    format!(".item {} {}", string(number), last.text.parse::<u32>()?)
                }
                _ => bail!("`{text}` is no size"),
            };
            row.field(field, size)?;
        }
        "flag" => {
            let flag = text.strip_prefix("f = ").context("no flag")?.parse::<u32>()?;
            row.say(&format!("f={flag}"));
            row.field(field, flag.to_string())?;
        }
        "data" => {
            let first = paragraphs.first().context("no data")?;
            // The file has no space between some of them, and each begins with a letter.
            let all: String = first.iter().map(|word| word.text.as_str()).collect();
            let is_start = |(_, c): &(usize, char)| c.is_alphabetic();
            let starts: Vec<usize> = all.char_indices().filter(is_start).map(|(at, _)| at).collect();
            let ends = starts.iter().skip(1).copied().chain([all.len()]);
            let points: Vec<String> =
                starts.iter().zip(ends).map(|(from, to)| all[*from..to].to_string()).collect();
            row.say(&points.concat());
            row.list(field, strings(&points))?;
            paragraphs[1..].iter().for_each(|words| sentences_of(words, row));
        }
        "signatures" => {
            let mut rest = text.as_str();
            let mut found = Vec::new();
            while let Some((name, after)) = rest.split_once(" ('") {
                let (signature, after) = after.split_once("')").context("a signature without an end")?;
                row.say(&format!("{name}('{signature}')"));
                let name = Word { text: name.trim().to_string(), ..Word::default() };
                found.push(format!("({}, {})", said(&[name]), string(signature)));
                rest = after;
            }
            ensure!(rest.trim().is_empty() && !found.is_empty(), "`{rest}` is no signature");
            row.list(field, found)?;
        }
        // Sentences, and then lights, each in a paragraph.
        "lights" => {
            let mut lights = Vec::new();
            for words in &paragraphs {
                if matches!(words[0].text.as_str(), "Light" | "Ambient") {
                    lights.push(light(words)?);
                    row.say_words(words);
                } else {
                    sentences_of(words, row);
                }
            }
            row.list(field, lights)?;
        }
        // How often each of the names of the next column can be there.
        "times" => {
            // Signs of several characters are several words.
            let is_one = |_: &Word, next: &Word| !next.is_apart;
            row.times = words.chunk_by(is_one).map(<[Word]>::to_vec).collect();
            row.say_words(&words);
        }
        "zipped" => {
            let mut names: Vec<String> = Vec::new();
            let mut rest = &words[..];
            while !rest.is_empty() {
                // One of them has two words, and is no name of PDF: its term says what stands for it.
                let two = phrases.beginning("element", rest);
                let length = two.first().map_or(1, |reading| reading.length);
                let own: String = rest[..length].iter().map(|word| word.text.as_str()).collect();
                row.say(&own);
                names.push(two.first().map_or_else(|| string(&own), |reading| reading.term.clone()));
                rest = &rest[length..];
            }
            let times = std::mem::take(&mut row.times);
            ensure!(times.len() == names.len(), "{} names, and {} times", names.len(), times.len());
            let pair = |(name, times): (&String, &Vec<Word>)| {
                let reading = phrases.whole("occurrence", times)?;
                let reading =
                    reading.with_context(|| format!("nobody knows how often `{}` is", print(times)))?;
                Ok(format!("({name}, {})", reading.term))
            };
            row.list(field, names.iter().zip(&times).map(pair).collect::<Result<_>>()?)?;
        }
        kind => bail!("rows.txt: nobody knows what `{kind}` is"),
    }
    Ok(())
}

/// The letters of a name, which a narrow column can break, and what stands behind it in parentheses.
fn of_a_name(words: &[Word]) -> Result<(String, &[Word])> {
    let end = words.iter().position(|word| word.text == "(" && word.is_apart).unwrap_or(words.len());
    // One of these alone is a name: `and` is an operator.
    let is_between = |word: &Word| matches!(word.text.as_str(), "," | ";" | "or" | "and");
    let is_several = end > 1 && words[..end].iter().any(is_between);
    ensure!(!is_several, "`{}` is several names", print(&words[..end]));
    Ok((words[..end].iter().map(|word| word.text.as_str()).collect(), &words[end..]))
}

/// The version of a name, how it is written, or where more is said of it.
fn behind_a_name(mut rest: &[Word], phrases: &Phrases, row: &mut Row) -> Result<()> {
    while let Some((inside, after)) = in_parentheses(rest) {
        row.say("(");
        for (at, part) in inside.split(|word| word.text == ";").enumerate() {
            row.say(if at > 0 { ";" } else { "" });
            let aside = phrases.beginning("behind-a-name", part);
            match (phrases.whole("needs", part)?, aside.first()) {
                (Some(reading), _) if reading.left.is_empty() => row.need(&reading),
                // How its letters are written, or where more is said of it, which can be another text.
                (None, Some(aside)) => {
                    row.say_words(part);
                    match only_references(&part[aside.length..]) {
                        Ok(found) => found.into_iter().for_each(|reference| row.refer(reference)),
                        Err(_) => row.prose.push(part.to_vec()),
                    }
                }
                _ => bail!("nobody knows `{}` behind a name", print(inside)),
            }
        }
        row.say(")");
        rest = after;
    }
    ensure!(rest.is_empty(), "`{}` stands behind a name", print(rest));
    Ok(())
}

/// The first paragraph of a row: what stands in parentheses at its beginning, where that is what an entry needs, and its sentences.
fn prose(words: &[Word], phrases: &Phrases, row: &mut Row) {
    let mut rest = words;
    while let Some((inside, after)) = in_parentheses(rest) {
        // `("go there"; PDF 1.6)`: what an abbreviation stands for.
        let is_quoted = |part: &[Word]| {
            part.len() > 2 && [&part[0], &part[part.len() - 1]].iter().all(|w| w.text == "\"")
        };
        let parts: Vec<&[Word]> = inside.split(|word| word.text == ";").collect();
        let read = |part: &[Word]| {
            phrases.whole("needs", part).ok().flatten().filter(|reading| reading.left.is_empty())
        };
        let needs: Vec<Option<Reading>> = parts.iter().map(|part| read(part)).collect();
        // One that says no need is only beside a need a part of these, as `(PDF 2.0; one kind only)`.
        let is_one = needs.iter().any(Option::is_some);
        if !is_one && !parts.iter().all(|part| is_quoted(part)) {
            break;
        }
        row.say("(");
        for (at, (part, need)) in parts.into_iter().zip(&needs).enumerate() {
            row.say(if at > 0 { ";" } else { "" });
            match need {
                Some(reading) => row.need(reading),
                None => {
                    row.say_words(part);
                    row.prose.push(part.to_vec());
                }
            }
        }
        row.say(")");
        rest = after;
    }
    sentences_of(rest, row);
}

/// A light has a number, a color and where it goes, as three lists of numbers would have it; one from all sides has a color only. Nothing else is
/// taken, so the words of the cell are its own.
fn light(words: &[Word]) -> Result<String> {
    let text: String = words.iter().map(|word| word.text.as_str()).collect();
    let (name, rest) = text.split_once("Colour:").with_context(|| format!("`{text}` has no color"))?;
    let (color, direction) =
        rest.split_once("Direction:").map_or((rest, None), |(color, direction)| (color, Some(direction)));
    let number = name.strip_prefix("Light");
    let is_name = name == "Ambient" || number.is_some_and(|own| own.is_empty() || own.parse::<u32>().is_ok());
    ensure!(is_name && (name == "Ambient") == direction.is_none(), "`{text}` is no light");
    let numbers = |text: &str| -> Result<String> {
        let inner = text.strip_prefix('<').and_then(|text| text.strip_suffix('>'));
        let parts: Vec<&str> = inner.with_context(|| format!("`{text}` is no list"))?.split(',').collect();
        ensure!(parts.len() == 3, "`{text}` has {} numbers", parts.len());
        let one = |part: &&str| {
            // `.5` and `-.5`
            let (sign, digits) = part.strip_prefix('-').map_or(("", *part), |digits| ("-", digits));
            let whole = if digits.starts_with('.') { "0" } else { "" };
            decimal(&format!("{sign}{whole}{digits}")).with_context(|| format!("`{part}` is no number"))
        };
        Ok(format!("[{}]", parts.iter().map(one).collect::<Result<Vec<_>>>()?.join(", ")))
    };
    let direction = direction.map(numbers).transpose()?;
    let direction = direction.map_or(String::new(), |direction| format!(", direction := some {direction}"));
    Ok(format!("{{ color := {}{direction} }}", numbers(color)?))
}

/// The sentences of a paragraph, and what they refer to.
fn sentences_of(words: &[Word], row: &mut Row) {
    row.say_words(words);
    references(words).into_iter().for_each(|reference| row.refer(reference));
    row.prose.extend(sentences(words).into_iter().map(<[Word]>::to_vec));
}

/// The tables and clauses that a cell consists of.
fn only_references(words: &[Word]) -> Result<Vec<Reference>> {
    let mut found: Vec<Reference> = Vec::new();
    let mut is_in_quotes = false;
    let mut is_of_a_table = false;
    for (at, word) in words.iter().enumerate() {
        let text = word.text.as_str();
        is_in_quotes ^= matches!(text, "\"" | "“" | "”");
        let is_number = text.split('.').all(|part| part.parse::<u32>().is_ok());
        let is_behind = at > 0 && words[at - 1].text == "Table";
        match text {
            "Table" | "Tables" => is_of_a_table = true,
            // Its title goes on to the end, also without marks around it.
            "—" | "–" | "-" if is_of_a_table && !is_in_quotes => break,
            _ if is_number && is_of_a_table && (!is_in_quotes || is_behind) => {
                found.push(Reference::Table(text.to_string()));
            }
            _ if is_number && text.contains('.') && !is_in_quotes => {
                found.push(Reference::Clause(text.to_string()));
            }
            _ => ensure!(
                is_in_quotes || matches!(text, "\"" | "“" | "”" | "," | "and"),
                "`{text}` is no reference"
            ),
        }
    }
    ensure!(!found.is_empty(), "no reference");
    Ok(found)
}

/// What can stand between the words of a row of them, and in the place of none.
const BETWEEN: [&str; 3] = [",", "—", "–"];

/// Words that name something each, without what is between them.
fn several(words: &[Word]) -> Vec<String> {
    words.iter().map(|word| word.text.clone()).filter(|text| !BETWEEN.contains(&text.as_str())).collect()
}

fn strings(items: &[String]) -> Vec<String> {
    items.iter().map(|item| string(item)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::words::tests::letters;

    /// A table with the paragraphs of each cell, one behind the other with `/` between them.
    fn table(head: &[&str], rows: &[&[&str]]) -> Table {
        let paragraph = |text: &str| Paragraph { letters: letters(text), ..Paragraph::default() };
        let cell = |text: &&str| Cell {
            paragraphs: text.split(" / ").filter(|text| !text.is_empty()).map(paragraph).collect(),
        };
        let row = |cells: &[&str]| cells.iter().map(cell).collect::<Vec<_>>();
        Table {
            number: "9".to_string(),
            head: row(head),
            rows: rows.iter().map(|cells| row(cells)).collect(),
            ..Table::default()
        }
    }

    fn read(line: &'static str, head: &[&str], rows: &[&[&str]]) -> Result<Vec<String>> {
        let phrases = Phrases::read(crate::made::PHRASES)?;
        let shown = |(name, term): (String, Term)| match term {
            Term::One(term) => format!("{name} := {term}"),
            Term::List(items) => format!("{name} := [{}]", items.join(", ")),
        };
        let one = |row: Row| row.terms().into_iter().map(shown).collect::<Vec<_>>().join(", ");
        Ok(self::rows(&table(head, rows), &form(line, "M")?, &phrases)?.into_iter().map(one).collect())
    }

    /// spec 070 FR3: every column of a row is a field, a number that is there in several ways is one, and what stands before the sentences of a
    /// row is a term as well.
    #[test]
    fn rows_are_terms() {
        let read = |line, row: &[&str]| read(line, &[], &[row]).unwrap().remove(0);
        let number = |text: &str| said(&words_of(&letters(text)));
        assert_eq!(
            read(
                "9 a Sign sign:glyph? decimal:code hex:code octal:code titled",
                &["", "9", "09", "011", "A TAB (HT)"]
            ),
            format!("code := 9, name := some {}, alias := some {}", number("A TAB"), number("HT"))
        );
        assert_eq!(
            read("9 a Sequence sign:sequence coded", &["#", "A SIGN (0Ah) (AS)"]),
            format!(
                "sequence := \"#\", name := some {}, code := some 10, alias := some {}",
                number("A SIGN"),
                number("AS")
            )
        );
        assert_eq!(
            read("9 a Sequence sign:sequence coded", &["#a", "Any sign."]),
            format!("sequence := \"#a\", prose := [{}]", number("Any sign."))
        );
        assert_eq!(
            read(
                "9 a Escape said:character version:number bytes:escape",
                &["a dot", "4.x.y.z", "#p (0x23 0x70)"]
            ),
            format!("character := {}, number := 4, escape := [0x23, 0x70]", number("a dot"))
        );
        assert_eq!(
            read("9 a Place name levels", &["A", "Up there or Down"]),
            "name := \"A\", levels := [.high, .low]"
        );
        assert_eq!(
            read("9 a Function name program", &["A", "y / { exch pop }"]),
            format!("name := \"A\", formula := .ok .y, prose := [{}]", number("y"))
        );
        assert_eq!(
            read("9 a Flag bits name? prose", &["3 - 5", "Ab c", "(from 1.4 on) One. Two."]),
            format!(
                "bits := (3, 5), name := some \"Abc\", needs := [.since ⟨1, 4⟩], prose := [{}, {}]",
                said(&words_of(&letters("One."))),
                said(&words_of(&letters("Two.")))
            )
        );
        assert_eq!(
            read("9 a Operator forms:operands name kinds yes:is", &["— / a b", "Op / Op", "name", "No"]),
            "operands := [[], [\"a\", \"b\"]], name := \"Op\", kinds := [.name], is := false"
        );
        assert_eq!(
            read(
                "9 a Place name object:array size refers",
                &["Ab (from 1.2 on)", "[0 /B]", "See \"Table 8 — X\", item 3", "7.2, \"Y\""]
            ),
            "name := \"Ab\", array := some (.array [(.integer 0), (.name \"B\")]), size := .item \"8\" 3, needs := [.since ⟨1, 2⟩], \
             refers := [.clause \"7.2\"]"
        );
        assert_eq!(
            read(
                "9 a Place name times:in zipped:in list:marks",
                &["A", "often [x]", "piece of it B", "x, y z"]
            ),
            "name := \"A\", in := [(aPiece, .any), (\"B\", .inA)], marks := [\"x\", \"y z\"]"
        );
        assert_eq!(
            read(
                "9 a Place destination flag data signatures:values",
                &["[page /Ab x y]", "f = 2", "x1y1 x2 / Nothing.", "one ('abcd') two ('RG ')"]
            ),
            format!(
                "name := \"Ab\", parameters := [\"x\", \"y\"], flag := 2, data := [\"x1\", \"y1\", \"x2\"], \
                 values := [({}, \"abcd\"), ({}, \"RG \")], prose := [{}]",
                number("one"),
                number("two"),
                number("Nothing.")
            )
        );
    }

    /// spec 070 FR3: the lights of a scheme, each in a paragraph behind the sentences: one without a direction comes from all sides.
    #[test]
    fn lights_are_terms() {
        let line = "9 a Scheme name lights";
        let all =
            "Dark. / Light 1 Colour: <1, .5, 0> Direction: <-2.0, -.5, 0> / Ambient Colour: <0.25, 0, 1>";
        assert_eq!(
            read(line, &[], &[&["A", all]]).unwrap().remove(0),
            format!(
                "name := \"A\", lights := [{{ color := [1, 0.5, 0], direction := some [(-2.0), (-0.5), 0] }}, \
                 {{ color := [0.25, 0, 1] }}], prose := [{}]",
                said(&words_of(&letters("Dark.")))
            )
        );
        for wrong in [
            "Light 1 Colour: <1, .5, 0>",
            "Ambient Colour: <1, 0, 0> Direction: <1, 0, 0>",
            "Light 1 Colour: <1, .5>",
        ] {
            assert!(read(line, &[], &[&["A", wrong]]).is_err(), "{wrong}");
        }
    }

    /// spec 070 FR3: nothing that a row says besides goes away: where more is said of a name, how it is written, what an abbreviation stands
    /// for, and what only a later paragraph needs.
    #[test]
    fn nothing_of_a_row_is_lost() {
        let read = |line, row: &[&str]| read(line, &[], &[row]).unwrap().remove(0);
        let number = |text: &str| said(&words_of(&letters(text)));
        assert_eq!(read("9 a Place name", &["Ab (see 7.2)"]), "name := \"Ab\", refers := [.clause \"7.2\"]");
        assert_eq!(
            read("9 a Place name", &["l (small L; from 1.2 on)"]),
            format!("name := \"l\", needs := [.since ⟨1, 2⟩], prose := [{}]", number("small L"))
        );
        assert_eq!(
            read("9 a Place prose", &["(\"go there\"; from 1.6 on) Go. / (from 1.7 on) Stay."]),
            format!(
                "needs := [.since ⟨1, 6⟩], prose := [{}, {}, {}]",
                number("\"go there\""),
                number("Go."),
                number("(from 1.7 on) Stay.")
            )
        );
        assert_eq!(
            read("9 a Place prose", &["(from 2.0 on; one kind only) Say it."]),
            format!(
                "needs := [.since ⟨2, 0⟩], prose := [{}, {}]",
                number("one kind only"),
                number("Say it.")
            )
        );
        // Without any need these are words as others.
        assert_eq!(
            read("9 a Place prose", &["(one kind only) Say it."]),
            format!("prose := [{}]", number("(one kind only) Say it."))
        );
    }

    /// spec 070 FR3: an empty cell has what the one above it has, rows can stand beside each other, a row of one cell is a field of those below
    /// it, and so is the head of a turned table.
    #[test]
    fn tables_have_their_shapes() {
        let read = |line, head: &[&str], rows: &[&[&str]]| read(line, head, rows).unwrap();
        let number = |text: &str| said(&words_of(&letters(text)));
        assert_eq!(
            read(
                "9 a Place name:kind^ name",
                &["K", "N"],
                &[&["one", "A"], &["", "B"], &["", ""], &["two", "C"]]
            ),
            [
                "kind := \"one\", name := \"A\"",
                "kind := \"one\", name := \"B\"",
                "kind := \"two\", name := \"C\""
            ]
        );
        assert_eq!(
            read(
                "9 a Place name decimal:code beside",
                &[],
                &[&["A", "1", "", "C", "3"], &["B", "2", "", "", ""]]
            ),
            ["name := \"A\", code := 1", "name := \"B\", code := 2", "name := \"C\", code := 3"]
        );
        assert_eq!(
            read(
                "9 a Place name decimal:code heading:kind",
                &[],
                &[&["First"], &["A", "1"], &["Second one"], &["B", "2"]]
            ),
            [
                format!("name := \"A\", code := 1, kind := {}", number("First")),
                format!("name := \"B\", code := 2, kind := {}", number("Second one"))
            ]
        );
        assert_eq!(
            read("9 a Place name turned:kind", &["X", "Y"], &[&["A", "B"], &["", "C"]]),
            [("A", "X"), ("B", "Y"), ("C", "Y")]
                .map(|(name, head)| format!("name := \"{name}\", kind := {}", number(head)))
        );
        let refused =
            |line, head: &[&str], rows: &[&[&str]]| self::read(line, head, rows).unwrap_err().to_string();
        assert!(
            refused("9 a Place name decimal:code beside", &[], &[&["A", "1", "x", "C", "3"]])
                .contains("between")
        );
        assert!(refused("9 a Place name turned:kind", &["X"], &[&["A", "B"]]).contains("without a head"));
        let two = [&["First"][..], &["Second"], &["A", "1"]];
        assert!(refused("9 a Place name decimal:code heading:kind", &[], &two).contains("nothing is below"));
        assert_eq!(read("9 a Place name headless", &["A"], &[&["B"]]), ["name := \"A\"", "name := \"B\""]);
        assert_eq!(
            read("9 a Place name heads", &["N"], &[&["n"], &["A"], &["n"], &["B"]]),
            ["name := \"A\"", "name := \"B\""]
        );
    }

    /// spec 070 FR3: what a column is not stops the reader.
    #[test]
    fn what_no_column_has_is_refused() {
        for (line, row, why) in [
            ("9 a Place decimal:code hex:code", &["9", "0A"][..], "one column"),
            ("9 a Place decimal:code", &["x"][..], "no number"),
            ("9 a Place decimal:code", &["+9"][..], "is read as"),
            ("9 a Place name", &["Ab (or so)"][..], "behind a name"),
            ("9 a Place name", &["Ab (from 1.4 on for you)"][..], "behind a name"),
            ("9 a Place name", &["Ab / Ab (from 1.4 on)"][..], "behind it again"),
            ("9 a Place name", &["Ab or Cd"][..], "several names"),
            ("9 a Place name", &["Ab, Cd"][..], "several names"),
            ("9 a Place flag", &["f = 02"][..], "is read as"),
            ("9 a Place size", &["Table 8, item 3"][..], "no size"),
            ("9 a Place name heading:kind", &["A"][..], "last heading"),
            ("9 a Place name", &["Ab / Cd"][..], "two names"),
            ("9 a Place name", &["A", "B"][..], "2 cells"),
            ("9 a Place yes:is", &["perhaps"][..], "neither yes nor no"),
            ("9 a Place coded", &["A SIGN (0ah)"][..], "is read as"),
            ("9 a Place coded", &["A SIGN (AS)"][..], "no number"),
            ("9 a Place refers", &["see 7.2"][..], "no reference"),
            ("9 a Place kinds", &["thing"][..], "no phrase"),
            ("9 a Place times:in zipped:in", &["often", "A B"][..], "2 names, and 1 times"),
            ("9 a Place times:in zipped:in", &["seldom", "A"][..], "how often"),
            ("9 a Place name wide", &["A", "B"][..], "`wide`"),
            ("9 a Place levels", &["Sideways"][..], "no phrase of `levels`"),
            ("9 a Place version:number", &["4.2"][..], "no version"),
            ("9 a Place bytes:escape", &["#p (0x23 0x71)"][..], "other bytes"),
            ("9 a Place program", &["pop"][..], "no program"),
            ("9 a Place text:words", &["any"][..], "`text`"),
        ] {
            let refused = format!("{:#}", read(line, &[], &[row]).unwrap_err());
            assert!(refused.contains(why), "{line}: {refused}");
        }
    }

    /// spec 070 FR3: every line of the list is one, and no table has two.
    #[test]
    fn every_line_of_the_list_is_a_form() {
        let forms = forms().unwrap();
        assert!(forms.iter().all(|form| !form.module.is_empty() && !(form.is_open && form.row.is_some())));
        assert!(form("9 a", "M").is_err() && form("9 a Place", "M").is_err());
    }
}
