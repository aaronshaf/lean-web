//! What the library declares: each table of the pages with what `prose.txt` says of it. Nothing is assumed: a table that nobody says
//! anything of, words that lead to nothing, and a line that is of no use are errors.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::data::{Place, Tables, is_offset, is_version};
use crate::prose::{Block, Module, Said, add};

/// A field of a structure, as `record` in `Fonts/Record.lean` writes it.
#[derive(Clone, Debug, Default)]
pub struct Field {
    pub name: String,
    /// The type and the name in the words of the page.
    pub type_text: String,
    pub text: String,
    pub comment: String,
    pub type_: String,
    pub args: Vec<(String, String)>,
    pub is_each: bool,
    pub count: Option<String>,
    pub size: Option<String>,
    pub to: Option<To>,
    pub from: Option<String>,
    pub condition: Option<String>,
    /// The major versions that are known, for a field that says one.
    pub known: Vec<u32>,
    /// Whether somebody says that this offset is a number here, and that what it leads to is read by hand.
    is_apart: bool,
    /// From where the page says that the offset counts.
    base: String,
    /// What is said by hand of the arguments: a parameter, and its value.
    given: Vec<(String, String)>,
}

/// What an offset leads to: words for something that has no type of its own, or a structure, or so many of one after another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum To {
    /// What the page says, before anybody looked what that is.
    Said(String),
    Words(String),
    Type {
        name: String,
        args: Vec<(String, String)>,
        count: Option<String>,
    },
}

#[derive(Clone, Debug, Default)]
pub struct Structure {
    pub name: String,
    pub comment: String,
    /// Where it is on the pages, each with the fields that it has there.
    pub places: Vec<(Place, Vec<usize>)>,
    /// Those that have it in other words, with their rows.
    pub others: Vec<(Place, Vec<Vec<String>>)>,
    /// A part of a table of the pages: that table's name here, and the places where it has the part.
    pub part_of: Option<(String, Vec<Place>)>,
    pub fields: Vec<Field>,
    pub parameters: Vec<String>,
    /// It is a part of a table, from whose start its offsets most often count, and not from its own (`otff#data-types`).
    is_record: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Formats {
    pub name: String,
    pub comment: String,
    pub by: String,
    /// The number of each format, how the case is called, and its structure with its arguments.
    pub cases: Vec<(String, String, String, Vec<String>)>,
    pub parameters: Vec<String>,
}

/// A table of numbers: its name, its comment, its places with the rows that each has, and the rows.
#[derive(Clone, Debug, Default)]
pub struct Numbers {
    pub name: String,
    pub comment: String,
    pub places: Vec<(Place, Vec<usize>)>,
    pub rows: Vec<Row>,
}

#[derive(Clone, Debug, Default)]
pub struct Row {
    pub number: String,
    pub text: String,
    pub name: String,
    pub comment: String,
}

#[derive(Clone, Debug)]
pub enum Item {
    Structure(Structure),
    Formats(Formats),
    /// A structure that is read by hand: its name, and the module that has it and says its rows.
    ByHand(String, String),
}

#[derive(Clone, Debug, Default)]
pub struct Own {
    pub name: String,
    pub namespace: String,
    pub comment: String,
    pub imports: Vec<String>,
    pub items: Vec<Item>,
    pub numbers: Vec<Numbers>,
}

pub fn library(modules: &[Module], structures: &Tables, numbers: &Tables) -> Result<Vec<Own>> {
    let mut seen: BTreeSet<(bool, Place)> = BTreeSet::new();
    let mut all = Vec::new();
    for module in modules {
        let mut own = Own {
            name: module.name.clone(),
            namespace: module.namespace.clone(),
            comment: module.comment.clone(),
            ..Own::default()
        };
        own.imports = module
            .lines
            .iter()
            .filter(|said| said.key == "import")
            .map(|s| before(&s.value, " = ").into())
            .collect();
        for block in &module.blocks {
            let at = || format!("prose.txt, line {}", block.line);
            let is_of_numbers = block.get("numbers").is_some()
                || block
                    .places
                    .iter()
                    .all(|place| !structures.contains_key(place) && numbers.contains_key(place))
                    && !block.places.is_empty();
            for place in &block.places {
                let is_new = seen.insert((is_of_numbers, place.clone()));
                ensure!(is_new, "{}: `{} | {}` is there twice", at(), place.0, place.1);
            }
            if block.head.starts_with("not yet") {
                continue;
            }
            match is_of_numbers {
                true => own.numbers.push(of_numbers(block, numbers).with_context(at)?),
                false => own.items.extend(item(block, structures).with_context(at)?),
            }
        }
        formats_by_name(&mut own.items)?;
        all.push(own);
    }
    let missing = |tables: &Tables, is_of_numbers: bool| -> Vec<String> {
        let left = tables.keys().filter(|place| !seen.contains(&(is_of_numbers, (*place).clone())));
        left.map(|(page, caption)| format!("{page} | {caption}")).collect()
    };
    let missing = [missing(structures, false), missing(numbers, true)].concat();
    ensure!(missing.is_empty(), "prose.txt says nothing of {}", missing.join("; "));
    resolve(modules, &mut all)?;
    Ok(all)
}

fn before<'a>(text: &'a str, end: &str) -> &'a str {
    text.split(end).next().unwrap_or_default()
}

/// The name that a caption gives: `PairPosFormat2 subtable`, `'cmap' Subtable Format 4`, `DeltaSetIndexMap format 0`.
pub fn name_of(caption: &str) -> String {
    let caption = caption.split([':', '—', ',']).next().unwrap_or_default();
    let caption = before(caption, " (format");
    let mut words: Vec<&str> = caption.split(' ').filter(|word| !word.starts_with('\'')).collect();
    while words.len() > 1
        && matches!(words[words.len() - 1].to_lowercase().as_str(), "table" | "subtable" | "record")
    {
        words.pop();
    }
    words.into_iter().map(capital).collect()
}

/// How the rows of a table of numbers are called: by the name that the page gives, or by the words of the first part of what it says; by
/// all of its words where another row begins with the same ones.
fn called(texts: &[&str]) -> Vec<String> {
    let first: Vec<String> = texts.iter().map(|text| joined(first_part(text))).collect();
    let is_alone = |name: &String| first.iter().filter(|other| *other == name).count() == 1;
    texts
        .iter()
        .zip(&first)
        .map(|(text, name)| if is_alone(name) { name.clone() } else { joined(text) })
        .collect()
}

/// Up to a sign that ends a part, but not to the point of `Unicode 2.0`.
fn first_part(text: &str) -> &str {
    let is_end = |(at, c): &(usize, char)| {
        let is_number = text[at + c.len_utf8()..].starts_with(|c: char| c.is_ascii_digit());
        *at > 0 && (",;:—([".contains(*c) || *c == '.' && !is_number)
    };
    text.char_indices().find(is_end).map_or(text, |(at, _)| &text[..at])
}

/// `Mark-to-base attachment` as `markToBaseAttachment`, and `IPA Extensions` as `ipaExtensions`. A name stays as it is, `BlueScale` and
/// `FW_THIN`, but for a word that only the beginning of a cell makes great.
fn joined(text: &str) -> String {
    let is_word = |text: &str| text.chars().skip(1).all(|c| c.is_ascii_lowercase());
    if is_name(text) {
        return if is_word(text) { small(text) } else { text.to_string() };
    }
    let words = text.split(|c: char| !c.is_ascii_alphanumeric()).filter(|word| !word.is_empty());
    let first = |word: &str| {
        let is_short_form = word.len() > 1 && word.chars().all(|c| !c.is_ascii_lowercase());
        if is_short_form { word.to_lowercase() } else { small(word) }
    };
    words.enumerate().map(|(at, word)| if at == 0 { first(word) } else { capital(word) }).collect()
}

fn capital(word: &str) -> String {
    let mut letters = word.chars();
    letters.next().map_or(String::new(), |first| first.to_uppercase().chain(letters).collect())
}

fn small(word: &str) -> String {
    let mut letters = word.chars();
    letters.next().map_or(String::new(), |first| first.to_lowercase().chain(letters).collect())
}

fn is_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic())
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Words that Lean has for itself.
const KEYWORDS: [&str; 8] = ["class", "end", "extend", "from", "in", "meta", "private", "return"];

/// Names with a number below when there are several alike, and a stroke where Lean has the word.
fn distinct(names: Vec<String>) -> Vec<String> {
    let mut times: BTreeMap<&str, usize> = BTreeMap::new();
    let count = |name: &String| names.iter().filter(|other| *other == name).count();
    let below = |n: usize| -> String {
        n.to_string().chars().map(|c| char::from_u32(0x2080 + u32::from(c) - 0x30).unwrap_or(c)).collect()
    };
    names
        .iter()
        .map(|name| {
            let time = times.entry(name).or_default();
            *time += 1;
            match (count(name), KEYWORDS.contains(&name.as_str())) {
                (1, true) => format!("{name}_"),
                (1, false) => name.clone(),
                _ => format!("{name}{}", below(*time)),
            }
        })
        .collect()
}

fn of_numbers(block: &Block, numbers: &Tables) -> Result<Numbers> {
    let last = longest(&block.places, numbers).context("a table of numbers is on a page")?;
    let rows =
        numbers.get(last).with_context(|| format!("`{} | {}` is no table of numbers", last.0, last.1))?;
    let mut own = Numbers {
        name: block.get("numbers").map_or_else(|| name_of(&last.1), |said| said.value.clone()),
        comment: block.comment.clone(),
        ..Numbers::default()
    };
    for row in rows {
        own.rows.push(Row { number: row[0].clone(), text: row[1].clone(), ..Row::default() });
    }
    // A tag is its own name.
    let tag =
        |row: &Vec<String>| Some(row[0].strip_prefix('\'')?.strip_suffix('\'')?.trim_end().replace('/', ""));
    let mut names = match rows.iter().map(tag).collect() {
        Some(tags) => tags,
        None => called(&rows.iter().map(|row| row[1].as_str()).collect::<Vec<_>>()),
    };
    for said in block.lines.iter().filter(|said| said.key != "numbers") {
        let at = own.rows.iter().position(|row| before(&row.number, " to ") == said.key);
        let at = at.with_context(|| format!("line {}: no row `{}`", said.line, said.key))?;
        match said.value.split_once(' ').with_context(|| format!("line {}", said.line))? {
            ("as", name) => names[at] = name.to_string(),
            (">", comment) => add(&mut own.rows[at].comment, comment),
            _ => bail!("line {}: `{}` says nothing of a number", said.line, said.value),
        }
    }
    let names = distinct(names);
    own.rows.iter_mut().zip(names).for_each(|(row, name)| row.name = name);
    let is_a_name = |name: &str| !name.is_empty() && !name.starts_with(|c: char| c.is_ascii_digit());
    let bad: Vec<&str> =
        own.rows.iter().filter(|row| !is_a_name(&row.name)).map(|row| row.text.as_str()).collect();
    ensure!(bad.is_empty(), "no name for {bad:?}");
    for place in &block.places {
        let there = numbers.get(place).with_context(|| format!("no table `{} | {}`", place.0, place.1))?;
        own.places.push((place.clone(), rows_there(there, rows)?));
    }
    Ok(own)
}

/// The place that has all rows: the one with the most, and of several the last one.
fn longest<'a>(places: &'a [Place], tables: &Tables) -> Option<&'a Place> {
    places.iter().max_by_key(|place| tables.get(*place).map_or(0, Vec::len))
}

/// Which rows a place has of all of them, in their order.
fn rows_there(there: &[Vec<String>], all: &[Vec<String>]) -> Result<Vec<usize>> {
    let mut found = Vec::new();
    for row in there {
        let from = found.last().map_or(0, |last| last + 1);
        let at = all[from..].iter().position(|other| other[..2] == row[..2]);
        found.push(
            from + at
                .with_context(|| format!("`{}` is not in the longest of these places", row.join(" | ")))?,
        );
    }
    Ok(found)
}

fn item(block: &Block, structures: &Tables) -> Result<Vec<Item>> {
    if let Some(rest) = block.head.strip_prefix("by hand ") {
        let [place] = &block.places[..] else { bail!("one place is by hand at a time") };
        ensure!(structures.contains_key(place), "no structure `{} | {}`", place.0, place.1);
        let (name, module) = rest.split_once(" in ").context("`by hand <name> in <module>`")?;
        return Ok(vec![Item::ByHand(name.to_string(), module.to_string())]);
    }
    if let Some(head) = block.head.strip_prefix("formats ") {
        return formats(block, head).map(|formats| vec![Item::Formats(formats)]);
    }
    let structure = structure(block, structures)?;
    let parts: Vec<_> = block.lines.iter().filter(|said| said.key == "part").collect();
    if parts.is_empty() {
        return Ok(vec![Item::Structure(structure)]);
    }
    parts_of(structure, &parts).map(|parts| parts.into_iter().map(Item::Structure).collect())
}

fn formats(block: &Block, head: &str) -> Result<Formats> {
    let (name, by) = head.split_once(" by ").context("`formats <name> by <type or parameter>`")?;
    let mut own = Formats {
        name: name.to_string(),
        comment: block.comment.clone(),
        by: by.to_string(),
        ..Formats::default()
    };
    for said in &block.lines {
        let (case, type_) = said.value.split_once(" : ").with_context(|| format!("line {}", said.line))?;
        own.cases.push((said.key.clone(), case.to_string(), type_.to_string(), Vec::new()));
    }
    Ok(own)
}

/// `formats Coverage by uint16` without a line has every structure `CoverageFormat<n>` of the module, and `formats Paint by uint8` every
/// `Paint…` whose caption says `(format <n>)`.
fn formats_by_name(items: &mut [Item]) -> Result<()> {
    let all: Vec<(String, String)> = items
        .iter()
        .filter_map(|item| match item {
            Item::Structure(own) => Some((
                own.name.clone(),
                own.places.last().map_or(String::new(), |((_, caption), _)| caption.clone()),
            )),
            _ => None,
        })
        .collect();
    for item in items {
        let Item::Formats(own) = item else { continue };
        if !own.cases.is_empty() {
            continue;
        }
        for (name, caption) in all.iter().filter(|(name, _)| name.starts_with(&own.name)) {
            if let Some(number) = name.strip_prefix(&format!("{}Format", own.name)) {
                own.cases.push((number.into(), format!("format{number}"), name.clone(), Vec::new()));
            } else if let Some((_, number)) = caption.split_once("(format ") {
                own.cases.push((number.trim_end_matches(')').into(), small(name), name.clone(), Vec::new()));
            }
        }
        ensure!(!own.cases.is_empty(), "no structure is a format of {}", own.name);
        own.cases.sort_by_key(|(number, ..)| number.parse::<u32>().unwrap_or_default());
    }
    Ok(())
}

fn structure(block: &Block, structures: &Tables) -> Result<Structure> {
    let get = |place: &Place| {
        structures.get(place).with_context(|| format!("no structure `{} | {}`", place.0, place.1))
    };
    let mut own = Structure { comment: block.comment.clone(), ..Structure::default() };
    // The rows of a structure that is described in prose are by hand, as `take` would write them.
    let own_rows = block.lines.iter().filter(|said| said.key == "row");
    let own_rows: Vec<Vec<String>> =
        own_rows.map(|said| said.value.split(" | ").map(str::to_string).collect()).collect();
    let (rows, caption) = match longest(&block.places, structures) {
        Some(last) => (get(last)?, last.1.as_str()),
        None => (&own_rows, block.head.strip_prefix("structure ").context("a structure without a place")?),
    };
    // A table whose only structure has no caption is called as its page: `head`, `hhea`.
    let page = block.places.last().map_or("", |(page, _)| page);
    let caption = if caption.is_empty() { page } else { caption };
    own.name = block.get("name").map_or_else(|| name_of(caption), |said| said.value.clone());
    own.is_record = caption.to_lowercase().contains("record");

    for row in rows {
        let name = plain_name(&row[1]);
        let mut field = Field { type_text: row[0].clone(), text: row[1].clone(), name, ..Field::default() };
        field.type_ = capital_of_a_record(&row[0]);
        let inside =
            row[1].split_once('[').and_then(|(_, rest)| rest.rsplit_once(']')).map(|(count, _)| count);
        field.count = inside.map(|count| count.trim().to_string());
        if let Some((to, base)) = row.get(2).zip(row.get(3)) {
            field.base = base.trim().to_string();
            field.to = (!to.trim().is_empty()).then(|| To::Said(to.trim().to_string()));
        }
        own.fields.push(field);
    }
    let names = distinct(own.fields.iter().map(|field| field.name.clone()).collect());
    own.fields.iter_mut().zip(names).for_each(|(field, name)| field.name = name);
    for place in &block.places {
        match rows_there(get(place)?, rows) {
            Ok(there) => own.places.push((place.clone(), there)),
            // The same types in the same order under other names: `[tupleCount]` for `[tupleVariationCount]`.
            Err(_) if get(place)?.iter().map(|row| &row[0]).eq(rows.iter().map(|row| &row[0])) => {
                own.others.push((place.clone(), get(place)?.clone()));
            }
            Err(why) => return Err(why),
        }
    }
    since(&mut own);
    // Every place of a structure has versions of its own.
    for place in &block.places {
        for row in get(place)?.iter().filter(|row| is_version(&row[0], &row[1])) {
            let field = own.fields.iter_mut().find(|field| field.name == plain_name(&row[1]));
            let field = field.with_context(|| format!("no field `{}`", row[1]))?;
            field.known.extend(majors(&row[2])?);
        }
    }
    for said in &block.lines {
        if ["name", "row", "part"].contains(&said.key.as_str()) {
            continue;
        }
        say(&mut own, &said.key, &said.value)
            .with_context(|| format!("line {}: `{} {}`", said.line, said.key, said.value))?;
    }
    for field in own.fields.iter_mut().filter(|field| is_version(&field.type_, &field.name)) {
        field.known.sort_unstable();
        field.known.dedup();
        ensure!(!field.known.is_empty(), "nobody says which `{}` of {} is known", field.name, own.name);
    }
    let has_names = own.fields.iter().all(|field| !field.name.is_empty());
    ensure!(has_names, "a field of {} has no name", own.name);
    Ok(own)
}

/// The major versions in a cell of `take`, or behind `is`: `1`, or `0x00010000 0x00020000`.
fn majors(numbers: &str) -> Result<Vec<u32>> {
    let major = |number: &str| match number.strip_prefix("0x") {
        Some(digits) => u32::from_str_radix(digits, 16).map(|both| both >> 16),
        None => number.parse(),
    };
    numbers.split_whitespace().map(|n| major(n).with_context(|| format!("`{n}` is no version"))).collect()
}

/// The parts of a table that are read apart, each to its last field: `part usWinDescent Os2Typo > <comment>`.
fn parts_of(whole: Structure, parts: &[&Said]) -> Result<Vec<Structure>> {
    let mut found = Vec::new();
    let mut from = 0;
    for said in parts {
        let at = || format!("line {}: `part <last field> <name> > <comment>`", said.line);
        let (last, rest) = said.value.split_once(' ').with_context(at)?;
        let (name, comment) = rest.split_once(" > ").with_context(at)?;
        let end = 1 + whole.fields.iter().position(|field| field.name == last).with_context(at)?;
        ensure!(from < end, "{} is not after the one before it", at());
        let has_it = |(place, there): &(Place, Vec<usize>)| there.contains(&(end - 1)).then(|| place.clone());
        let mut part = Structure { name: name.into(), comment: comment.into(), ..Structure::default() };
        part.fields = whole.fields[from..end].to_vec();
        part.fields.iter_mut().for_each(|field| field.condition = None);
        part.part_of = Some((whole.name.clone(), whole.places.iter().filter_map(has_it).collect()));
        found.push(part);
        from = end;
    }
    ensure!(from == whole.fields.len(), "{}: the last fields are in no part", whole.name);
    Ok(found)
}

/// The name of a field without the number of elements: `offsets[n]`, `(reserved)`.
fn plain_name(text: &str) -> String {
    let name: String =
        text.trim_start_matches('(').chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
    name
}

/// The type in Lean: the pages write a record's name with a small letter at times, `smallGlyphMetrics`.
fn capital_of_a_record(text: &str) -> String {
    let is_number = text.starts_with("int") || text.starts_with("uint");
    if is_number || text.contains(' ') { text.to_string() } else { capital(text) }
}

/// The fields that a later version of a structure has more: they are there from that version on.
fn since(own: &mut Structure) {
    let versions: Vec<Option<(u32, Option<u32>)>> =
        own.places.iter().map(|((_, caption), _)| version_of(caption)).collect();
    let places: Vec<BTreeSet<usize>> =
        own.places.iter().map(|(_, there)| there.iter().copied().collect()).collect();
    let is_packed = own.fields.iter().any(|field| field.type_ == "Version16Dot16");
    for (at, field) in own.fields.iter_mut().enumerate() {
        let first = places.iter().position(|there| there.contains(&at)).filter(|first| *first > 0);
        let Some((major, minor)) = first.and_then(|first| versions[first]) else { continue };
        let was_there = |before: &Option<(u32, Option<u32>)>| before.is_some_and(|(own, _)| own == major);
        field.condition = Some(match minor {
            None => format!("version ≥ {major}"),
            Some(minor) if is_packed => format!("version ≥ 0x{major:04X}{minor:0<4}"),
            Some(minor) if versions.iter().take(first.unwrap_or(0)).any(was_there) => {
                format!("minorVersion ≥ {minor}")
            }
            Some(_) => format!("majorVersion ≥ {major}"),
        });
    }
}

/// The version that a caption ends with, one number or two: `GSUB Header, version 1.1`, `COLR version 1`.
fn version_of(caption: &str) -> Option<(u32, Option<u32>)> {
    let end = caption.trim_end_matches(|c: char| c.is_ascii_digit() || c == '.');
    if !end.trim_end().to_lowercase().ends_with("version") {
        return None;
    }
    match caption[end.len()..].split_once('.') {
        Some((major, minor)) => Some((major.parse().ok()?, Some(minor.parse().ok()?))),
        None => Some((caption[end.len()..].parse().ok()?, None)),
    }
}

/// What a line says of one field or of several.
fn say(own: &mut Structure, key: &str, value: &str) -> Result<()> {
    if key == "with" {
        own.parameters = value.split(' ').map(str::to_string).collect();
        return Ok(());
    }
    if key == "let" {
        let (name, meaning) = value.split_once(" = ").context("`let <name> = <term>`")?;
        let counted = own.fields.iter_mut().filter(|field| field.count.as_deref() == Some(name));
        let changed = counted.map(|field| field.count = Some(meaning.to_string())).count();
        ensure!(changed > 0, "no field has so many");
        return Ok(());
    }
    for name in key.split(',') {
        // A field without a name is called by its number.
        let at = name.parse::<usize>().ok().map(|number| number - 1);
        let at = at.or_else(|| own.fields.iter().position(|field| field.name == name));
        let field = at.and_then(|at| own.fields.get_mut(at)).with_context(|| format!("no field `{name}`"))?;
        let (word, rest) = value.split_once(' ').unwrap_or((value, ""));
        match word {
            ">" => add(&mut field.comment, rest),
            "as" => field.name = rest.to_string(),
            "count" => field.count = Some(rest.to_string()),
            "size" => field.size = Some(rest.to_string()),
            "each" => (field.is_each, field.count) = (true, Some(rest.to_string())),
            "if" => field.condition = Some(rest.to_string()),
            "type" => field.type_ = rest.to_string(),
            "to" => {
                let quoted = rest.strip_prefix('"').and_then(|rest| rest.strip_suffix('"'));
                field.to =
                    Some(quoted.map_or_else(|| To::Said(rest.into()), |words| To::Words(words.into())));
            }
            "from" => field.from = Some(rest.to_string()),
            "is" => field.known = majors(rest)?,
            // What it leads to is read by hand, from the number.
            "apart" => field.is_apart = true,
            "with" => {
                let (parameter, term) = rest.split_once(" := ").context("`with <parameter> := <term>`")?;
                field.given.push((parameter.to_string(), term.to_string()));
            }
            _ => bail!("`{word}` is nothing that can be said of a field"),
        }
    }
    Ok(())
}

/// Types that are numbers, and the words `Bytes` for what is only bytes.
const NUMBERS: [&str; 20] = [
    "uint8",
    "int8",
    "uint16",
    "int16",
    "uint24",
    "uint32",
    "int32",
    "Fixed",
    "FWORD",
    "UFWORD",
    "F2DOT14",
    "LONGDATETIME",
    "Tag",
    "Offset8",
    "Offset16",
    "Offset24",
    "Offset32",
    "Version16Dot16",
    "Int24",
    "bytes",
];

/// What a parameter is: the bytes from which offsets count, or a number.
pub fn is_bytes(parameter: &str) -> bool {
    ["table", "storage", "images"].contains(&parameter)
}

/// The names in a term.
fn names(term: &str) -> Vec<&str> {
    let is_part = |c: char| c.is_alphanumeric() || c == '_' || c == '.' || c == '«' || c == '»';
    term.split(|c| !is_part(c))
        .filter(|w| w.starts_with(|c: char| c.is_alphabetic()))
        .map(|w| before(w, "."))
        .collect()
}

struct Words<'a> {
    /// The module, and the words of the pages with what they mean here.
    words: BTreeMap<&'a str, &'a str>,
    itself: BTreeSet<&'a str>,
    /// What is no parameter: functions and names of flags.
    functions: BTreeSet<&'a str>,
}

/// Every type by the module that has it and its name: how it is called from another module, and its parameters.
type Types = BTreeMap<(String, String), (String, Vec<String>)>;

fn resolve(modules: &[Module], all: &mut [Own]) -> Result<()> {
    let words: Vec<Words<'_>> = modules.iter().map(words_of).collect();
    let mut types = Types::new();
    let elsewhere = |own: &Own, name: &str| {
        let inside = own.namespace.strip_prefix("Fonts").unwrap_or(&own.namespace).trim_start_matches('.');
        if inside.is_empty() { name.to_string() } else { format!("{inside}.{name}") }
    };
    for own in all.iter() {
        for item in &own.items {
            let (name, parameters) = match item {
                Item::Structure(structure) => (&structure.name, structure.parameters.clone()),
                Item::Formats(formats) => (&formats.name, Vec::new()),
                Item::ByHand(..) => continue,
            };
            let is_new =
                types.insert((own.name.clone(), name.clone()), (elsewhere(own, name), parameters)).is_none();
            ensure!(is_new, "{} has two structures `{name}`", own.name);
        }
    }
    // Types of modules that are written by hand: `import Fonts.Table.Parts = DeltaSet(wordDeltaCount regionIndexCount)`.
    for module in modules {
        for said in module.lines.iter().filter(|said| said.key == "import") {
            let given = said.value.split_once(" = ").map_or("", |(_, names)| names);
            for given in given.split(", ").filter(|given| !given.is_empty()) {
                let (name, parameters) = given.split_once('(').unwrap_or((given, ""));
                let parameters = parameters.trim_end_matches(')').split(' ').filter(|p| !p.is_empty());
                let parameters = parameters.map(str::to_string).collect();
                types.insert((module.name.clone(), last(name).into()), (name.into(), parameters));
            }
        }
    }
    // Parameters come up from what a structure has in it, so it is done again until nothing changes.
    for _ in 0..12 {
        let before = types.clone();
        for (own, words) in all.iter_mut().zip(&words) {
            let (module, imports) = (own.name.clone(), own.imports.clone());
            for item in &mut own.items {
                let known = Known { module: &module, imports: &imports, types: &before };
                let (name, parameters) = match item {
                    Item::Structure(structure) => {
                        settle(structure, words, &known)
                            .with_context(|| format!("{module}.{}", structure.name))?;
                        (&structure.name, &structure.parameters)
                    }
                    Item::Formats(formats) => {
                        settle_formats(formats, &known)?;
                        (&formats.name, &formats.parameters)
                    }
                    Item::ByHand(..) => continue,
                };
                types
                    .get_mut(&(module.clone(), name.clone()))
                    .expect("it was put there")
                    .1
                    .clone_from(parameters);
            }
        }
        if types == before {
            return Ok(());
        }
    }
    bail!("the parameters of the structures do not settle")
}

/// A name without the module before it.
fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn words_of(module: &Module) -> Words<'_> {
    let mut words = BTreeMap::new();
    for (names, meaning) in module.words("words") {
        words.extend(names.into_iter().map(|name| (name, meaning)));
    }
    let itself = module.words("itself").flat_map(|(names, _)| names).collect();
    let functions = module.words("functions").flat_map(|(names, _)| names).collect();
    Words { words, itself, functions }
}

struct Known<'a> {
    module: &'a str,
    imports: &'a [String],
    types: &'a Types,
}

impl Known<'_> {
    /// A type by its name, of the module itself or of one that it imports: how it is called here, and its parameters.
    fn find(&self, name: &str) -> Option<(&str, &Vec<String>)> {
        let name = last(name);
        let of = |module: &str| self.types.get(&(module.to_string(), name.to_string()));
        if let Some((called, parameters)) = of(self.module) {
            return Some((called.strip_prefix(&format!("{}.", self.module)).unwrap_or(called), parameters));
        }
        self.imports
            .iter()
            .find_map(|import| of(last(import)))
            .map(|(called, parameters)| (called.as_str(), parameters))
    }
}

/// The type of one element, what an offset leads to and from where, and the parameters that all that needs.
fn settle(own: &mut Structure, words: &Words<'_>, known: &Known<'_>) -> Result<()> {
    let mut parameters = own.parameters.clone();
    let mut fields: Vec<String> = Vec::new();
    // What an offset leads to is read when all fields are there, so it can use those after it.
    let all: Vec<String> = own.fields.iter().map(|field| field.name.clone()).collect();
    let is_record = own.is_record;
    let own_name = own.name.clone();
    let pages: BTreeSet<String> = own.places.iter().map(|((page, _), _)| page.clone()).collect();
    let is_head = own.places.iter().any(|((_, caption), _)| {
        caption.is_empty() || caption.contains("eader") || caption.contains("ersion")
    }) || pages.iter().any(|page| own.name.to_lowercase() == *page);
    for field in &mut own.fields {
        let at = |what: &str| format!("`{}`: {what}", field.name);
        let need = |parameters: &mut Vec<String>, term: &str, fields: &[String]| {
            for name in names(term) {
                let is_function = words.functions.contains(name) || name.starts_with(char::is_uppercase);
                let is_free = !fields.iter().any(|f| f == name) && !is_function && name != "here";
                if is_free && !parameters.iter().any(|p| p == name) {
                    parameters.push(name.to_string());
                }
            }
        };
        for term in
            [&field.count, &field.size, &field.condition].into_iter().flatten().filter(|term| *term != "..")
        {
            need(&mut parameters, term, &fields);
        }
        let given = field.given.clone();
        let arguments = |wanted: &[String], is_target: bool, is_record: bool| -> Vec<(String, String)> {
            let of = |parameter: &String| {
                let said =
                    given.iter().rev().find(|(name, _)| name == parameter).map(|(_, term)| term.clone());
                let around = if parameter == "table" && (is_target || !is_record) {
                    "here"
                } else {
                    parameter.as_str()
                };
                (parameter.clone(), said.unwrap_or_else(|| around.to_string()))
            };
            wanted.iter().map(of).collect()
        };
        if !NUMBERS.contains(&field.type_.as_str()) {
            let (called, wanted) =
                known.find(&field.type_).with_context(|| at(&format!("no type `{}`", field.type_)))?;
            field.type_ = called.to_string();
            field.args = arguments(wanted, false, is_record);
            for (_, term) in &field.args {
                need(&mut parameters, term, &fields);
            }
        }
        // The page says where an offset leads, or `prose.txt` does. Whoever reads it as a number here has to say that.
        ensure!(
            !is_offset(&field.type_) || field.to.is_some() || field.is_apart,
            "{}",
            at("is an offset, and nobody says where it leads")
        );
        if field.is_apart {
            field.to = None;
        }
        if let Some(To::Said(there)) = &field.to {
            field.to = target(there, words, known).with_context(|| at("where it leads"))?;
        }
        if let Some(To::Type { name, args, count }) = &mut field.to {
            let (called, wanted) = known.find(name).with_context(|| at(&format!("no type `{name}`")))?;
            *name = called.to_string();
            *args = arguments(wanted, true, is_record);
            for term in args.iter().map(|(_, term)| term).chain(count.iter()) {
                need(&mut parameters, term, &all);
            }
        }
        if field.to.is_none() {
            field.from = None;
        } else if field.from.is_none() {
            // The parts of a table count from its start, and those of a record from the start of the table that it is in.
            let base = field.base.replace('\'', "");
            let is_the_page =
                is_head && pages.iter().any(|page| base.to_lowercase().starts_with(page.as_str()));
            // "Table" alone, or nothing at all, does not say whether the record's own start is meant or that of the table around it.
            let says_nothing = base.is_empty() || base == "table";
            ensure!(
                !(is_record && says_nothing),
                "{}",
                at("is in a record, and nobody says from where it counts")
            );
            let is_itself = plain_base(&base) == own_name
                || own_name.starts_with(&format!("{}Format", plain_base(&base)))
                || says_nothing
                || base.starts_with("this ")
                || is_the_page
                || words.itself.contains(base.as_str());
            ensure!(
                is_record || is_itself,
                "{}",
                at(&format!("counts from `{base}`, which is not said to be this"))
            );
            field.from = Some(if is_record && !is_itself { "table" } else { "here" }.to_string());
        }
        if let Some(from) = field.from.clone().filter(|from| from != "here") {
            need(&mut parameters, &from, &fields);
        }

        fields.push(field.name.clone());
    }
    own.parameters = parameters;
    Ok(())
}

/// The name of what an offset counts from.
fn plain_base(base: &str) -> String {
    let last = |c: &str| ["table", "subtable", "header", "record"].contains(&c.to_lowercase().as_str());
    let words: Vec<&str> = base.split(' ').collect();
    let end = if words.len() > 1 && last(words[words.len() - 1]) { words.len() - 1 } else { words.len() };
    words[..end].concat()
}

/// What the words of an offset lead to: what `words` says of them, a structure by its caption or by one of the words, or only words.
fn target(there: &str, words: &Words<'_>, known: &Known<'_>) -> Result<Option<To>> {
    let short = [" for ", " that ", " containing "].iter().fold(there, |there, end| before(there, end));
    let said = words.words.get(there).or_else(|| words.words.get(short)).copied();
    if said == Some("") {
        return Ok(None);
    }
    if let Some(quoted) = said.and_then(|said| said.strip_prefix('"')?.strip_suffix('"')) {
        return Ok(Some(To::Words(quoted.to_string())));
    }
    let of = |name: &str, count: Option<&str>| {
        let count = count.map(|count| count.trim_end_matches(']').to_string());
        Some(To::Type { name: name.to_string(), args: Vec::new(), count })
    };
    if let Some(said) = said.or(Some(there).filter(|there| there.ends_with(']'))) {
        let (name, count) = said.split_once('[').map_or((said, None), |(name, count)| (name, Some(count)));
        return Ok(of(name, count));
    }
    // `PairSet tables`, `caret value tables`, `each item variation data subtable`; then `GSUB shrinkage-enable JstfModList table`.
    let single = short.strip_prefix("each ").unwrap_or(short);
    let single = single.strip_suffix("tables").map_or(single.to_string(), |start| format!("{start}table"));
    let whole = name_of(&single.replace('-', " "));
    let parts = short.split(' ').rev().map(capital);
    match [whole].into_iter().chain(parts).find(|name| known.find(name).is_some()) {
        Some(name) => Ok(of(&name, None)),
        None => bail!("`{there}` is nothing known here"),
    }
}

fn settle_formats(own: &mut Formats, known: &Known<'_>) -> Result<()> {
    // The first field says which format it is, or a parameter.
    let is_type = NUMBERS.contains(&own.by.as_str());
    let mut parameters: Vec<String> = (!is_type).then(|| own.by.clone()).into_iter().collect();
    for (_, _, type_, args) in &mut own.cases {
        let (called, wanted) =
            known.find(type_).with_context(|| format!("{}: no type `{type_}`", own.name))?;
        *type_ = called.to_string();
        args.clone_from(wanted);
        for parameter in wanted {
            if !parameters.contains(parameter) {
                parameters.push(parameter.clone());
            }
        }
    }
    own.parameters = parameters;
    Ok(())
}
