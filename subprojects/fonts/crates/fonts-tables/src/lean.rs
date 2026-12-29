//! The modules of `Fonts/Gen/`, from what the library declares: `record`, `table_of` and `variants` of `Fonts/Record.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::data::Place;
use crate::model::{Field, Formats, Item, Numbers, Own, Structure, To, is_bytes};

/// How many characters a line has at most, as in the modules that are written by hand.
const WIDTH: usize = 140;

pub fn module(own: &Own) -> String {
    let mut out = String::from(
        "-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.\n",
    );
    for import in &own.imports {
        let _ = writeln!(out, "import {import}");
    }
    out.push_str("import Fonts.Gen.Numbers\n");
    let _ = write!(out, "\n/-!\n{}\n-/\n\nnamespace {}\n", wrapped(&own.comment, WIDTH), own.namespace);
    for item in in_order(&own.items) {
        match item {
            Item::Structure(structure) => {
                out.push('\n');
                write_structure(structure, &mut out);
            }
            Item::Formats(formats) => {
                out.push('\n');
                write_formats(formats, &mut out);
            }
            Item::ByHand(..) => {}
        }
    }
    let _ = write!(out, "\nend {}\n", own.namespace);
    out
}

/// The tables of numbers of all modules, in one, for what is written by hand between them and the structures uses them.
pub fn numbers(all: &[Own]) -> String {
    let mut out = String::from(
        "-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.\nimport Fonts.Record\n",
    );
    out.push_str("\n/-!\n# The tables of numbers\n\nWhat masks and other numbers stand for, from the pages of OpenType.\n-/\n");
    for own in all.iter().filter(|own| !own.numbers.is_empty()) {
        let _ = write!(out, "\nnamespace {}\n", own.namespace);
        for numbers in &own.numbers {
            out.push('\n');
            write_numbers(numbers, &mut out);
        }
        let _ = write!(out, "\nend {}\n", own.namespace);
    }
    out
}

/// What the suite `fonts/structures` asks of every structure and of every table of numbers: a list of their layouts.
pub fn index(all: &[Own]) -> String {
    let mut out = String::from(
        "-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.\n",
    );
    out.push_str("import Fonts.Gen.Numbers\n");
    for own in all.iter().filter(|own| !own.items.is_empty()) {
        let _ = writeln!(out, "import Fonts.Gen.{}", own.name);
    }
    let by_hand = all.iter().flat_map(|own| &own.items).filter_map(|item| match item {
        Item::ByHand(_, module) => Some(module.as_str()),
        _ => None,
    });
    for module in by_hand.collect::<BTreeSet<_>>() {
        let _ = writeln!(out, "import {module}");
    }
    out.push_str("\n/-!\n# Every structure and every table of numbers\n\nFor the suites that compare them with the pages (spec 064 FR23).\n-/\n");
    out.push_str(
        "\nnamespace Fonts.Gen\n\n/-- The rows of a structure by the names that they have at another place. -/\n\
         def called (names : List String) (layouts : List Layout) : List (String × String) :=\n  \
         ((layouts.flatMap (·.rows)).map (·.1)).zip names\n\n/-- The structures. -/\ndef structures : List (List Layout) := [\n",
    );
    for own in all {
        let inside = |name: &str| format!("{}.{name}", own.namespace);
        let mut parts: BTreeMap<&Place, (&str, Vec<String>)> = BTreeMap::new();
        for item in &own.items {
            match item {
                Item::Structure(structure) => {
                    if !structure.places.is_empty() {
                        let _ = writeln!(out, "  {}.layouts,", inside(&structure.name));
                    }
                    for (place, rows) in &structure.others {
                        let names: Vec<_> = rows.iter().map(|row| format!("\"{}\"", row[1])).collect();
                        let rows =
                            format!("called [{}] {}.layouts", names.join(", "), inside(&structure.name));
                        let _ = writeln!(out, "  [{}],", layout(place, &structure.name, &rows));
                    }
                    if let Some((whole, places)) = &structure.part_of {
                        for place in places {
                            parts.entry(place).or_insert((whole, Vec::new())).1.push(inside(&structure.name));
                        }
                    }
                }
                Item::ByHand(name, _) => {
                    let _ = writeln!(out, "  {name}.layouts,");
                }
                Item::Formats(_) => {}
            }
        }
        for (place, (whole, parts)) in parts {
            let rows: Vec<_> = parts.iter().map(|part| format!("{part}.layouts")).collect();
            let rows = format!("([{}] : List (List Layout)).flatten.flatMap (·.rows)", rows.join(", "));
            let _ = writeln!(out, "  [{}],", layout(place, whole, &rows));
        }
    }
    trim_comma(&mut out);
    out.push_str("]\n\n/-- The tables of numbers. -/\ndef numbers : List (List Values) := [\n");
    for own in all {
        for numbers in &own.numbers {
            let _ = writeln!(out, "  {}.{}.tables,", own.namespace, numbers.name);
        }
    }
    trim_comma(&mut out);
    out.push_str("]\n\nend Fonts.Gen\n");
    out
}

fn layout((page, caption): &Place, name: &str, rows: &str) -> String {
    format!("{{ page := \"{page}\", caption := \"{caption}\", name := \"{name}\", rows := {rows} }}")
}

fn trim_comma(out: &mut String) {
    if out.ends_with(",\n") {
        out.truncate(out.len() - 2);
    }
}

/// A structure comes after those that it is made of, and otherwise in the order of `prose.txt`.
fn in_order(items: &[Item]) -> Vec<&Item> {
    let by_name: BTreeMap<&str, &Item> = items.iter().map(|item| (name(item), item)).collect();
    let mut done = BTreeSet::new();
    let mut order = Vec::new();
    for item in items {
        put(item, &by_name, &mut done, &mut order);
    }
    order
}

fn put<'a>(
    item: &'a Item,
    by_name: &BTreeMap<&str, &'a Item>,
    done: &mut BTreeSet<&'a str>,
    order: &mut Vec<&'a Item>,
) {
    if !done.insert(name(item)) {
        return;
    }
    for part in parts(item) {
        if let Some(part) = by_name.get(part) {
            put(part, by_name, done, order);
        }
    }
    order.push(item);
}

fn name(item: &Item) -> &str {
    match item {
        Item::Structure(structure) => &structure.name,
        Item::Formats(formats) => &formats.name,
        Item::ByHand(name, ..) => name,
    }
}

fn parts(item: &Item) -> Vec<&str> {
    match item {
        Item::Structure(structure) => structure
            .fields
            .iter()
            .flat_map(|field| {
                let to = match &field.to {
                    Some(To::Type { name, .. }) => Some(name.as_str()),
                    _ => None,
                };
                [Some(field.type_.as_str()), to]
            })
            .flatten()
            .collect(),
        Item::Formats(formats) => formats.cases.iter().map(|(_, _, type_, _)| type_.as_str()).collect(),
        Item::ByHand(..) => Vec::new(),
    }
}

/// `(a b : Nat) (table : Bytes)`, in their order.
fn binders(parameters: &[String]) -> String {
    let mut out = String::new();
    let mut open: Option<bool> = None;
    for parameter in parameters {
        let is = is_bytes(parameter);
        if open != Some(is) {
            if let Some(was) = open {
                out.push_str(if was { " : Bytes)" } else { " : Nat)" });
            }
            out.push_str(" (");
            open = Some(is);
        } else {
            out.push(' ');
        }
        out.push_str(parameter);
    }
    if let Some(was) = open {
        out.push_str(if was { " : Bytes)" } else { " : Nat)" });
    }
    out
}

fn applied(args: &[(String, String)]) -> String {
    let terms: Vec<&str> = args.iter().map(|(_, term)| term.as_str()).collect();
    if terms.is_empty() { String::new() } else { format!("({})", terms.join(", ")) }
}

/// The places of something, each in quotation marks, with the names of what is not there: `"colr" "COLR version 0" to numLayerRecords`.
fn places(places: &[(Place, Vec<usize>)], names: &[&str]) -> String {
    let one = |((page, caption), there): &(Place, Vec<usize>)| {
        let is_beginning = there.iter().copied().eq(0..there.len());
        let rest = match there.last() {
            _ if there.len() == names.len() => String::new(),
            Some(last) if is_beginning => format!(" to {}", names[*last]),
            _ => {
                let left = (0..names.len()).filter(|at| !there.contains(at)).map(|at| names[at]);
                format!(" without {}", left.collect::<Vec<_>>().join(" "))
            }
        };
        format!("\"{page}\" \"{caption}\"{rest}")
    };
    places.iter().map(one).collect::<Vec<_>>().join(",\n    ")
}

fn comment(text: &str, indent: &str, out: &mut String) {
    if text.is_empty() {
        return;
    }
    let text = text.replace('\n', " ");
    for line in wrapped(&format!("/-- {text} -/"), WIDTH - indent.len()).lines() {
        let _ = writeln!(out, "{indent}{line}");
    }
}

/// Each paragraph in lines of at most so many characters.
fn wrapped(text: &str, width: usize) -> String {
    let mut out = String::new();
    for (at, line) in text.split('\n').enumerate() {
        if at > 0 {
            out.push('\n');
        }
        let mut length = 0;
        for word in line.split(' ').filter(|word| !word.is_empty()) {
            let more = word.chars().count();
            if length > 0 && length + 1 + more > width {
                out.push('\n');
                length = 0;
            } else if length > 0 {
                out.push(' ');
                length += 1;
            }
            out.push_str(word);
            length += more;
        }
    }
    out
}

fn write_structure(own: &Structure, out: &mut String) {
    comment(&own.comment, "", out);
    let names: Vec<&str> = own.fields.iter().map(|field| field.name.as_str()).collect();
    let _ = write!(out, "record {}{}", own.name, binders(&own.parameters));
    if !own.places.is_empty() {
        let _ = write!(out, " in {}", places(&own.places, &names));
    }
    out.push_str(" where\n");
    for field in &own.fields {
        comment(&field.comment, "  ", out);
        let _ = writeln!(out, "  {}", line_of(field));
    }
}

fn line_of(field: &Field) -> String {
    let mut line = field.name.clone();
    // What `record` would say of the field by itself, from its name, its type and its count.
    let count = field.count.as_deref().map(|count| format!("[{count}]"));
    if field.text != format!("{}{}", field.name, count.unwrap_or_default()) || field.size.is_some() {
        let _ = write!(line, " \"{}\"", field.text);
    }
    line.push_str(" : ");
    if field.is_each {
        line.push_str("each ");
    }
    if field.type_text != last(&field.type_) {
        let _ = write!(line, "\"{}\" ", field.type_text);
    }
    line += &field.type_;
    line += &applied(&field.args);
    if let Some(count) = &field.count {
        let size = field.size.as_ref().map_or(String::new(), |size| format!("; {size}"));
        let _ = write!(line, "[{count}{size}]");
    }
    match &field.to {
        Some(To::Words(words) | To::Said(words)) => {
            let _ = write!(line, " → \"{words}\"");
        }
        Some(To::Type { name, args, count }) => {
            let count = count.as_ref().map_or(String::new(), |count| format!("[{count}]"));
            let _ = write!(line, " → {name}{}{count}", applied(args));
        }
        None => {}
    }
    if let Some(from) = field.from.as_ref().filter(|from| *from != "here") {
        let _ = write!(line, " from {from}");
    }
    if let Some(condition) = &field.condition {
        let _ = write!(line, " if ({condition})");
    }
    if !field.known.is_empty() {
        let known: Vec<String> = field.known.iter().map(u32::to_string).collect();
        let _ = write!(line, " known {}", known.join(", "));
    }
    line
}

fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn write_formats(own: &Formats, out: &mut String) {
    comment(&own.comment, "", out);
    let _ = writeln!(out, "variants {}{} by {} where", own.name, binders(&own.parameters), own.by);
    for (number, case, type_, args) in &own.cases {
        let args: Vec<_> = args.iter().map(|name| (name.clone(), name.clone())).collect();
        let _ = writeln!(out, "  | {number} => {case} : {type_}{}", applied(&args));
    }
}

fn write_numbers(own: &Numbers, out: &mut String) {
    comment(&own.comment, "", out);
    let names: Vec<&str> = own.rows.iter().map(|row| row.name.as_str()).collect();
    let _ = writeln!(out, "table_of {} in {} where", own.name, places(&own.places, &names));
    for row in &own.rows {
        comment(&row.comment, "  ", out);
        let text = if row.text == row.name { String::new() } else { format!(" \"{}\"", row.text) };
        let number = match row.number.strip_prefix('\'').and_then(|tag| tag.strip_suffix('\'')) {
            Some(tag) => format!("tag \"{tag}\""),
            None => row.number.clone(),
        };
        let _ = writeln!(out, "  {}{text} := {number}", row.name);
    }
}
