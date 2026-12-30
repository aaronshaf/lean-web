//! The marker segments of T.81 as Lean, by tables B.2 to B.11: their parameters with the bits that each has, how long a segment is, and which values each process
//! allows. Which parameters come several times is in `SEGMENTS`, and what the table says of the length has to agree with that.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use super::program::Said;
use super::tables::{hold, next};
use crate::lean::{Module, comment};
use crate::table::{GOES_ON, Table};

/// Why the drawings of the segments are left out.
const DRAWING: &str = "the table below it has the same parameters, and how they follow each other is in the list of the segments here";

/// How the parameters of a segment follow one another.
enum Shape {
    /// Each once.
    Plain,
    /// The third one says how many there are of a group with these names, which stands behind it or behind the last one before the others.
    Counted { count: &'static str, group: &'static [&'static str], name: &'static str, list: &'static str },
    /// The same again and again, up to the end of the segment.
    Many { name: &'static str, list: &'static str },
    /// Bytes up to the end.
    Bytes,
}

struct Segment {
    section: &'static str,
    table: &'static str,
    name: &'static str,
    about: &'static str,
    /// A line of its drawing, in which the parameters stand in their order.
    line: &'static str,
    shape: Shape,
}

const SEGMENTS: [Segment; 10] = [
    Segment {
        section: "§B.2.2",
        table: "B.2",
        name: "FrameHeader",
        line: "SOF_n Lf P Y X Nf",
        about: "The header of a frame",
        shape: Shape::Counted {
            count: "Nf",
            group: &["C", "H", "V", "Tq"],
            name: "FrameComponent",
            list: "components",
        },
    },
    Segment {
        section: "§B.2.3",
        table: "B.3",
        name: "ScanHeader",
        line: "SOS",
        about: "The header of a scan",
        shape: Shape::Counted {
            count: "Ns",
            group: &["Cs", "Td", "Ta"],
            name: "ScanComponent",
            list: "components",
        },
    },
    Segment {
        section: "§B.2.4.1",
        table: "B.4",
        name: "QuantizationTables",
        line: "DQT",
        about: "What a DQT segment has",
        shape: Shape::Many { name: "QuantizationTable", list: "tables" },
    },
    Segment {
        section: "§B.2.4.2",
        table: "B.5",
        name: "HuffmanTables",
        line: "DHT",
        about: "What a DHT segment has",
        shape: Shape::Many { name: "HuffmanTable", list: "tables" },
    },
    Segment {
        section: "§B.2.4.3",
        table: "B.6",
        name: "Conditionings",
        line: "DAC",
        about: "What a DAC segment has",
        shape: Shape::Many { name: "Conditioning", list: "tables" },
    },
    Segment {
        section: "§B.2.4.4",
        table: "B.7",
        name: "RestartInterval",
        line: "DRI",
        about: "What a DRI segment has",
        shape: Shape::Plain,
    },
    Segment {
        section: "§B.2.4.5",
        table: "B.8",
        name: "Comment",
        line: "COM",
        about: "What a COM segment has",
        shape: Shape::Bytes,
    },
    Segment {
        section: "§B.2.4.6",
        table: "B.9",
        name: "ApplicationData",
        line: "APP_n",
        about: "What an APP segment has",
        shape: Shape::Bytes,
    },
    Segment {
        section: "§B.2.5",
        table: "B.10",
        name: "NumberOfLines",
        line: "DNL",
        about: "What a DNL segment has",
        shape: Shape::Plain,
    },
    Segment {
        section: "§B.3.3",
        table: "B.11",
        name: "Expansion",
        line: "EXP",
        about: "What an EXP segment has",
        shape: Shape::Plain,
    },
];

/// The processes, in the order of the columns.
const PROCESSES: [&str; 4] = ["baseline", "sequential", "progressive", "lossless"];

/// The lists whose values are bits of another parameter each: `Q_k` has 8 or 16 by Pq, `L_i` are 16, and `V_{i,j}` as many as these say.
const OF_LISTS: [&str; 3] = ["Q", "L", "V"];

#[derive(Clone, Debug)]
struct Parameter {
    /// Without its index: `Cs` for `Csj`.
    name: String,
    /// `8`, or `8, 16`
    sizes: Vec<u32>,
    /// What each process allows, as the cells have it.
    values: Vec<String>,
}

/// The name without the index that it has: `C_i`, `Tqi`, `V_{i, j}`.
fn name(cell: &str) -> &str {
    let own = cell.split('_').next().unwrap_or(cell);
    if cell.contains('_') {
        own
    } else {
        own.strip_suffix(['i', 'j']).filter(|own| own.len() > 1 && *own != "R" && *own != "Pt").unwrap_or(own)
    }
}

fn parameters(table: &Table, said: &Said, number: &str) -> Result<Vec<Parameter>> {
    let [first, second, third, rows @ ..] = &table.rows[..] else { bail!("a table without rows") };
    ensure!(first.texts() == ["Parameter", "Size (bits)", "Values"], "the titles are {:?}", first.texts());
    ensure!(
        second.texts() == [GOES_ON, GOES_ON, "Sequential DCT", "Progressive DCT", "Lossless"],
        "the processes are {:?}",
        second.texts()
    );
    ensure!(
        third.texts() == [GOES_ON, GOES_ON, "Baseline", "Extended", GOES_ON, GOES_ON],
        "the processes are {:?}",
        third.texts()
    );
    let mut found = Vec::new();
    let mut remarks = Vec::new();
    for row in rows {
        if let [one] = &row.cells[..] {
            remarks.push(one.text.clone());
            continue;
        }
        let [parameter, size, values @ ..] = &row.cells[..] else { bail!("a parameter without values") };
        let sizes = size
            .text
            .split(", ")
            .map(|own| own.parse().with_context(|| format!("`{own}` bits")))
            .collect::<Result<_>>()?;
        let of_all: Vec<String> =
            values.iter().flat_map(|cell| std::iter::repeat_n(cell.text.clone(), cell.columns)).collect();
        ensure!(of_all.len() == 4, "`{}` has values for {} processes", parameter.text, of_all.len());
        found.push(Parameter { name: name(&parameter.text).to_string(), sizes, values: of_all });
    }
    // Its remarks, the names with the indices that they have there, and how many rows it has.
    let names: Vec<&str> =
        rows.iter().filter(|row| row.cells.len() > 1).map(|row| row.cells[0].text.as_str()).collect();
    hold(said, number, &format!("{} {} {}", remarks.join(" "), names.join(" "), table.rows.len()))?;
    Ok(found)
}

/// The values of a cell as ranges in Lean, each with its condition. `x` is the segment.
fn ranges(cell: &str) -> Result<String> {
    // `7b)`: a note, which `special` knows.
    let number = |text: &str| -> Result<u32> {
        let own = text.replace(' ', "");
        own.parse().with_context(|| format!("`{text}` is no number"))
    };
    let range = |text: &str| -> Result<String> {
        let (least, most) = text.split_once('-').unwrap_or((text, text));
        Ok(format!("({}, {})", number(least)?, number(most)?))
    };
    if cell.contains(" = ") {
        // `0-255 (Tc = 0), 1-63 (Tc = 1)`
        let mut lean = String::new();
        let mut rest = cell;
        while !rest.is_empty() {
            let (values, after) = rest.split_once(" (").context("a value without a condition")?;
            let (condition, after) = after.split_once(')').context("a condition without an end")?;
            let (name, value) = condition.split_once(" = ").context("no condition")?;
            lean += &format!("if x.{name} = {} then [{}] else ", number(value)?, range(values)?);
            rest = after.strip_prefix(", ").unwrap_or(after);
        }
        return Ok(format!("({lean}[])"));
    }
    let all: Vec<String> = cell.split(", ").map(range).collect::<Result<_>>()?;
    Ok(format!("[{}]", all.join(", ")))
}

/// Cells with a note, or with more than numbers, by the parameter: what they mean. The notes themselves are remarks of `words.txt`.
const SPECIAL: [(&str, &str, &str); 6] = [
    // Which ones the frame has is asked where a scan begins.
    ("Cs", "0-255a)", "[(0, 255)]"),
    ("Ss", "1-7b)", "(if isDifferential then [(0, 0)] else [(1, 7)])"),
    ("Se", "Ss-63c)", "(if x.Ss = 0 then [(0, 0)] else [(x.Ss, 63)])"),
    ("NL", "1-65 535^{a)}", "[(1, 65535)]"),
    // How many MCU are in a row is known where a scan begins.
    ("Ri", "n × MCUR", "[(0, 65535)]"),
    ("Q", "1-255, 1-65 535", "(if x.Pq = 0 then [(1, 255)] else [(1, 65535)])"),
];

fn allowed(own: &Parameter) -> Result<String> {
    let of = |cell: &str| -> Result<String> {
        if cell == "Undefined" {
            return Ok("[]".to_string());
        }
        match SPECIAL.iter().find(|(name, text, _)| *name == own.name && *text == cell) {
            Some((.., lean)) => Ok(lean.to_string()),
            None => ranges(cell).with_context(|| format!("`{}` has the values `{cell}`", own.name)),
        }
    };
    let all: Vec<String> = own.values.iter().map(|cell| of(cell)).collect::<Result<_>>()?;
    if all.iter().all(|one| *one == all[0]) {
        return Ok(all[0].clone());
    }
    let arms: Vec<String> =
        PROCESSES.iter().zip(&all).map(|(process, values)| format!("| .{process} => {values}")).collect();
    Ok(format!("(match process with {})", arms.join(" ")))
}

/// Fields that follow one another: the layout, the names as a pattern, and as what they are in `x`.
struct Fields {
    layout: String,
    names: String,
    values: String,
}

fn fields(all: &[Parameter]) -> Result<Fields> {
    let mut parts: Vec<(String, String, String)> = Vec::new();
    let mut rest = all;
    while let Some((own, after)) = rest.split_first() {
        let [size] = own.sizes[..] else { bail!("`{}` has several sizes", own.name) };
        match (size, after.first()) {
            (4, Some(other)) if other.sizes == [4] => {
                let (a, b) = (&own.name, &other.name);
                parts.push((
                    ".bigBits (.pair (.number 4) (.number 4))".into(),
                    format!("({a}, {b})"),
                    format!("(x.{a}, x.{b})"),
                ));
                rest = &after[1..];
            }
            (8 | 16, _) => {
                parts.push((format!(".number {}", size / 8), own.name.clone(), format!("x.{}", own.name)));
                rest = after;
            }
            _ => bail!("`{}` has {size} bits, which are no bytes", own.name),
        }
    }
    let (last, before) = parts.split_last().context("no fields")?;
    let layout =
        before.iter().map(|(layout, ..)| format!(".pair ({layout}) <| ")).collect::<String>() + &last.0;
    let tuple = |own: Vec<&String>| {
        if own.len() == 1 {
            own[0].clone()
        } else {
            format!("({})", own.into_iter().cloned().collect::<Vec<_>>().join(", "))
        }
    };
    Ok(Fields {
        layout,
        names: tuple(parts.iter().map(|own| &own.1).collect()),
        values: tuple(parts.iter().map(|own| &own.2).collect()),
    })
}

/// The bytes of some parameters, each once.
fn bytes(all: &[&Parameter]) -> Result<u32> {
    let bits: u32 = all.iter().map(|own| own.sizes[0]).sum();
    ensure!(bits % 8 == 0, "{bits} bits are no bytes");
    Ok(bits / 8)
}

fn structure(name: &str, about: &str, members: &[(String, String, String)]) -> String {
    let mut out = format!("{}\nstructure {name} where\n", comment(about, 0));
    for (name, of, about) in members {
        if !about.is_empty() {
            out += &format!("  /-- {about} -/\n");
        }
        out += &format!("  {name} : {of}\n");
    }
    out + "deriving Repr, DecidableEq, Inhabited"
}

fn numbers(all: &[Parameter]) -> Vec<(String, String, String)> {
    all.iter().map(|own| (own.name.clone(), "Nat".to_string(), String::new())).collect()
}

/// The parameters of a structure that are not as the table allows them. `more` stands for those of its lists.
fn outside(name: &str, table: &str, all: &[Parameter], lists: &[&str], more: &str) -> Result<String> {
    let mut terms = Vec::new();
    for own in all {
        terms.push(match lists.contains(&own.name.as_str()) {
            true => format!("x.{0}.toList.flatMap (notIn .{0} · {1})", own.name, allowed(own)?),
            false => format!("notIn .{0} x.{0} {1}", own.name, allowed(own)?),
        });
    }
    if !more.is_empty() {
        terms.push(more.to_string());
    }
    let terms = terms.join(" ++\n  ");
    // A name that nothing uses is none.
    let is_used = |name: &str| terms.split(|c: char| !c.is_alphanumeric()).any(|word| word == name);
    let of = |name: &'static str| if is_used(name) { name } else { "_" };
    let (process, is_differential) = (of("process"), of("isDifferential"));
    Ok(format!(
        "{}\ndef {name}.outside ({process} : Process) ({is_differential} : Bool) (x : {name}) : List Parameter :=\n  {terms}",
        comment(
            &format!(
                "The parameters whose values table {table} does not allow in a process. Only a frame of the hierarchical mode has differences."
            ),
            0
        ),
    ))
}

pub fn module(text: &mut Reading, said: &Said) -> Result<Module> {
    let about = "What the marker segments of T.81 have behind their length, by tables B.2 to B.11, with the names of the text. A layout says which values some bytes are, and `outside` which of \
                 these a table does not allow.";
    let mut out =
        Module::new("Jpeg.Segments", "ITU-T T.81", about, &["Images.Gen.Jpeg.Marker", "Raster.Layout"]);
    let mut all_names: Vec<String> = Vec::new();
    let mut bodies: Vec<String> = Vec::new();
    for own in &SEGMENTS {
        // Before each table is a drawing of the segment, whose letters are the same names.
        text.leave_table(own.section, own.line, DRAWING)?;
        let table = next(text, own.section)?;
        let all = parameters(&table, said, own.table).with_context(|| format!("table {}", own.table))?;
        for one in &all {
            if !all_names.contains(&one.name) {
                all_names.push(one.name.clone());
            }
        }
        let made = segment(own, &all).with_context(|| format!("table {}", own.table))?;
        bodies.push(format!("/-! ## {} (table {}) -/", own.name, own.table));
        bodies.extend(made);
    }
    out.put(&format!(
        "/-- A parameter of a marker segment, by its name. -/\ninductive Parameter where\n  | {}\nderiving Repr, DecidableEq, Inhabited",
        all_names.join(" | ")
    ));
    out.put(
        "/-- A parameter with a value that is in none of these ranges. -/\ndef notIn (parameter : Parameter) (value : Nat) (allowed : List (Nat × Nat)) : List Parameter :=\n  \
         if allowed.any fun (least, most) => least ≤ value && value ≤ most then [] else [parameter]",
    );
    bodies.iter().for_each(|body| out.put(body));
    Ok(out)
}

/// The structures of a segment with their layouts.
fn segment(own: &Segment, all: &[Parameter]) -> Result<Vec<String>> {
    let (length, rest) = all.split_first().context("no parameters")?;
    // One process has it at least: some have no quantization tables, and some no conditioning.
    let says =
        length.values.iter().find(|cell| *cell != "Undefined").context("a length for no process")?.as_str();
    ensure!(
        length.sizes == [16] && length.values.iter().all(|cell| cell == says || cell == "Undefined"),
        "the length is {length:?}"
    );
    let (name, about, table) = (own.name, own.about, own.table);
    let head = format!("{about}, behind its length (table {table}).");
    // The list of symbols has the names of two lengths for each other's segments. The table defines them (spec 066 DEC-8).
    let other = match length.name.as_str() {
        "La" | "Lp" => " §3.2 has the names `La` and `Lp` the other way round.",
        _ => "",
    };
    let of_length = |value: String| {
        format!(
            "{}\ndef {name}.{} (x : {name}) : Nat := {value}",
            comment(&format!("The length that the segment has to say, `{says}`.{other}"), 0),
            length.name
        )
    };
    let mut made = Vec::new();
    match &own.shape {
        Shape::Plain => {
            let Fields { layout, names, values } = fields(rest)?;
            let order: Vec<&str> = rest.iter().map(|one| one.name.as_str()).collect();
            let all: Vec<&Parameter> = all.iter().collect();
            ensure!(
                says == bytes(&all)?.to_string(),
                "the segment has {} bytes, and says {says}",
                bytes(&all)?
            );
            made.push(structure(name, &head, &numbers(rest)));
            made.push(format!("/-- Its bytes. -/\ndef {name}.layout : Layout .own {name} :=\n  .map ({layout}) (fun {names} => ⟨{}⟩) fun x => {values}", order.join(", ")));
            made.push(outside(name, table, rest, &[], "")?);
            made.push(of_length(says.to_string()).replace("(x : ", "(_ : "));
        }
        Shape::Bytes => {
            let [bytes] = rest else { bail!("more than bytes") };
            ensure!(
                bytes.sizes == [8] && bytes.values.iter().all(|cell| cell == "0-255") && says == "2-65 535",
                "these are no bytes of any length: {rest:?}"
            );
            made.push(
                structure(name, &head, &[(bytes.name.clone(), "ByteArray".into(), String::new())])
                    .replace("DecidableEq, Inhabited", "DecidableEq"),
            );
            made.push(format!("/-- Its bytes. -/\ndef {name}.layout : Layout .rest {name} := .map .rest (fun {0} => ⟨{0}⟩) fun x => x.{0}", bytes.name));
            made.push(of_length(format!("2 + x.{}.size", bytes.name)));
        }
        Shape::Counted { count, group, name: item, list } => {
            let at =
                rest.iter().position(|one| one.name == *count).with_context(|| format!("no `{count}`"))?;
            let (before, after) = (&rest[..at], &rest[at + 1..]);
            ensure!(
                after.len() >= group.len() && after.iter().zip(*group).all(|(own, name)| own.name == *name),
                "behind `{count}` is {after:?}"
            );
            let (own_group, behind) = after.split_at(group.len());
            let fixed: Vec<&Parameter> =
                [length].into_iter().chain(before).chain([&rest[at]]).chain(behind).collect();
            let of_group: Vec<&Parameter> = own_group.iter().collect();
            let expected = format!("{} + {} × {count}", bytes(&fixed)?, bytes(&of_group)?);
            ensure!(says == expected, "the length is `{expected}`, and it says `{says}`");
            let Fields { layout, names, values } = fields(own_group)?;
            made.push(structure(
                item,
                &format!("What there is for each component (table {table})."),
                &numbers(own_group),
            ));
            made.push(format!("/-- Its bytes. -/\ndef {item}.layout : Layout .own {item} :=\n  .map ({layout}) (fun {names} => ⟨{}⟩) fun x => {values}", group.join(", ")));
            made.push(outside(item, table, own_group, &[], "")?);
            let mut members = numbers(before);
            members.push((
                list.to_string(),
                format!("Array {item}"),
                format!("{count} says how many there are."),
            ));
            members.extend(numbers(behind));
            made.push(structure(name, &head, &members));
            let counted = format!(
                ".counted (.number {}) (fun n => .array n {item}.layout) (·.size) fun _ _ h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).1",
                rest[at].sizes[0] / 8
            );
            let mut layouts = String::new();
            let (mut names, mut values) = (Vec::new(), Vec::new());
            if !before.is_empty() {
                let own = fields(before)?;
                layouts += &format!(".pair ({}) <| ", own.layout);
                names.push(own.names);
                values.push(own.values);
            }
            names.push(list.to_string());
            values.push(format!("x.{list}"));
            if behind.is_empty() {
                layouts += &counted;
            } else {
                let own = fields(behind)?;
                layouts += &format!(".pair ({counted}) <| {}", own.layout);
                names.push(own.names);
                values.push(own.values);
            }
            let order: Vec<&str> = members.iter().map(|(name, ..)| name.as_str()).collect();
            made.push(format!(
                "/-- Its bytes. -/\ndef {name}.layout : Layout .own {name} :=\n  .map ({layouts})\n    (fun ({}) => ⟨{}⟩) fun x => ({})",
                names.join(", "),
                order.join(", "),
                values.join(", ")
            ));
            let more = format!(
                "notIn .{count} x.{list}.size {} ++\n  x.{list}.toList.flatMap ({item}.outside process isDifferential)",
                allowed(&rest[at])?
            );
            let own: Vec<Parameter> = before.iter().chain(behind).cloned().collect();
            made.push(outside(name, table, &own, &[], &more)?);
            made.push(of_length(format!("{} + {} * x.{list}.size", bytes(&fixed)?, bytes(&of_group)?)));
        }
        Shape::Many { name: item, list } => {
            let (first, others): (Vec<&Parameter>, Vec<&Parameter>) =
                rest.iter().partition(|one| !OF_LISTS.contains(&one.name.as_str()));
            let head_bytes = bytes(&first)?;
            let own_first: Vec<Parameter> = first.iter().map(|one| (*one).clone()).collect();
            let Fields { layout, names, values } = fields(&own_first)?;
            let order: Vec<&str> = rest.iter().map(|one| one.name.as_str()).collect();
            let of: Vec<&str> = others.iter().map(|one| one.name.as_str()).collect();
            let (layout, pattern, back, expected, length_of) = match of[..] {
                // Its precision says how many bits each of the 64 numbers has.
                ["Q"] => {
                    let [one, two] = others[0].sizes[..] else {
                        bail!("the numbers have the sizes {:?}", others[0].sizes)
                    };
                    (
                        format!(
                            ".andThen ({layout}) fun {names} => match Pq with\n    | 0 => .array 64 (.number {})\n    | 1 => .array 64 (.number {})\n    | _ => .never",
                            one / 8,
                            two / 8
                        ),
                        format!("({names}, Q)"),
                        format!("({values}, x.Q)"),
                        format!(
                            "2 + ∑_{{t=1}}^n ({} + {} × Pq(t))",
                            head_bytes + 64 * one / 8,
                            64 * (two - one) / 8
                        ),
                        format!(
                            "2 + (x.{list}.toList.map fun t => {} + {} * t.Pq).sum",
                            head_bytes + 64 * one / 8,
                            64 * (two - one) / 8
                        ),
                    )
                }
                // The first list says how many the second one has.
                ["L", "V"] => {
                    ensure!(others.iter().all(|own| own.sizes == [8]), "the lists have the sizes {others:?}");
                    (
                        format!(
                            ".pair ({layout}) <| .andThen (.array 16 (.number 1)) fun L => .array L.sum (.number 1)"
                        ),
                        format!("({names}, L, V)"),
                        format!("({values}, x.L, x.V)"),
                        format!("2 + ∑_{{t=1}}^n ({} + m_t )", head_bytes + 16),
                        format!("2 + (x.{list}.toList.map fun t => {} + t.V.size).sum", head_bytes + 16),
                    )
                }
                [] => (
                    layout,
                    names,
                    values,
                    format!("2 + {head_bytes} × n"),
                    format!("2 + {head_bytes} * x.{list}.size"),
                ),
                _ => bail!("nobody knows these lists: {of:?}"),
            };
            ensure!(says == expected, "the length is `{expected}`, and it says `{says}`");
            let member = |one: &Parameter| {
                let is_list = others.iter().any(|own| own.name == one.name);
                (one.name.clone(), if is_list { "Array Nat" } else { "Nat" }.to_string(), String::new())
            };
            let members: Vec<_> = rest.iter().map(member).collect();
            made.push(structure(item, &format!("One of the tables (table {table})."), &members));
            made.push(format!("/-- Its bytes. -/\ndef {item}.layout : Layout .own {item} :=\n  .map ({layout})\n    (fun {pattern} => ⟨{}⟩) fun x => {back}", order.join(", ")));
            made.push(outside(item, table, rest, &of, "")?);
            made.push(structure(name, &head, &[(list.to_string(), format!("Array {item}"), String::new())]));
            made.push(format!("/-- Its bytes. -/\ndef {name}.layout : Layout .rest {name} := .map (.many {item}.layout) (fun {list} => ⟨{list}⟩) fun x => x.{list}"));
            made.push(of_length(length_of));
        }
    }
    Ok(made)
}
