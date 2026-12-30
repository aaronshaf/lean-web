//! ITU-T T.81, for what it says formally: its flow charts as programs, its tables, and its syntax (spec 066 FR3, FR18). Its words may not be in the
//! repository (spec 003 FR14), so nothing here has more of them than titles of columns and names.

mod boxes;
pub mod flow;
mod program;
mod segments;
mod tables;
pub mod text;

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};
use rfc_text::reading::Reading;
use units::sentences::Form;

use crate::lean::Module;
use crate::table::Table;
use flow::{Flow, Words};
use program::{Program, Said};

/// What the boxes of the charts mean that say something in words, and what is said of names.
const WORDS: &str = include_str!("words.txt");

/// The Lean files, by their names in the directory.
pub fn files(jpeg: &mut Reading) -> Result<Vec<(String, String)>> {
    let is_about_a_box = |line: &&str| line.split(' ').next().is_some_and(|word| word.contains('.'));
    let (places, names): (Vec<&str>, Vec<&str>) =
        WORDS.lines().filter(|line| !line.starts_with('#')).partition(is_about_a_box);
    let words = Words::read(&places.join("\n"))?;
    let said = Said::read(&names.join("\n"))?;
    let (flows, between) = flows(jpeg, &words)?;
    let program = Program::of(&flows, &said)?;
    let mut modules = vec![program.registers()?];
    modules.extend(program.charts()?);
    modules.push(segments::module(jpeg, &said)?);
    let titles: Vec<String> = flows.iter().map(|flow| flow.title.to_string()).collect();
    modules.extend(tables::modules(jpeg, &said, &titles, &between)?);
    Ok(modules.into_iter().map(Module::file).collect())
}

/// `words.txt` with the numbers that the text has.
pub fn settled(jpeg: &mut Reading) -> Result<String> {
    let (charts, _) = charts(jpeg, |figure, lines| Ok((figure.to_string(), lines)))?;
    Words::settled(WORDS, &charts)
}

/// The charts of the figures that are read, by the sections in which they stand. Behind each is its title, or behind both of two that stand above each other.
fn flows(jpeg: &mut Reading, words: &Words) -> Result<(Vec<Flow>, BTreeMap<&'static str, Table>)> {
    let (found, between) = charts(jpeg, |figure, lines| Flow::read(figure, &lines, words))?;
    let unused: Vec<&(String, usize)> = words
        .places()
        .filter(|(figure, own)| {
            !found.iter().any(|flow| flow.figure == *figure && flow.blocks.contains_key(own))
        })
        .collect();
    ensure!(unused.is_empty(), "`words.txt` has places that no chart has: {unused:?}");
    Ok((found, between))
}

/// The tables that stand before the charts of these figures, in the same sections.
const BETWEEN: [&str; 2] = ["F.8", "G.3"];

/// Drawings of all codes by the run before a coefficient and its category, which are left out: their sections, and the figures before which they stand.
const ARRAYS: [(&str, &str); 3] = [("§F.1.2.2.1", ""), ("§F.1.5.2", ""), ("§G.1.2.2", "G.3")];
const ARRAY: &str =
    "it is a picture of the byte for a run and a category, and the sentences before it say how that is made";

/// The charts in their order as `read` takes them, with the tables that stand between them by the figure behind each.
fn charts<T>(
    jpeg: &mut Reading,
    read: impl Fn(&str, Vec<String>) -> Result<T>,
) -> Result<(Vec<T>, BTreeMap<&'static str, Table>)> {
    let (mut found, mut between) = (Vec::new(), BTreeMap::new());
    for (section, figures) in CHARTS {
        for figure in *figures {
            if BETWEEN.contains(figure) {
                between.insert(*figure, tables::next(jpeg, section)?);
            }
            if ARRAYS.contains(&(section, figure)) {
                jpeg.leave_table(section, "COMPOSITE VALUES", ARRAY)?;
            }
            let chart = jpeg.next(section, Form::Code).with_context(|| format!("figure {figure}"))?;
            found.push(read(figure, chart.lines)?);
        }
    }
    for (section, _) in ARRAYS.iter().filter(|(_, figure)| figure.is_empty()) {
        jpeg.leave_table(section, "COMPOSITE VALUES", ARRAY)?;
    }
    Ok((found, between))
}

/// The sections with charts, and the numbers of their figures in the order in which they stand there.
const CHARTS: &[(&str, &[&str])] = &[
    ("§C.2", &["C.1", "C.2", "C.3"]),
    ("§D.1.4", &["D.1", "D.2", "D.3", "D.4"]),
    ("§D.1.5.3", &["D.5"]),
    ("§D.1.5.4", &["D.6"]),
    ("§D.1.6", &["D.7", "D.8", "D.9", "D.10", "D.11"]),
    ("§D.1.7", &["D.12"]),
    ("§D.1.8", &["D.13", "D.14", "D.15"]),
    ("§D.2.4", &["D.16", "D.17", "D.18"]),
    ("§D.2.6", &["D.19", "D.20", "D.21"]),
    ("§D.2.7", &["D.22"]),
    ("§F.1.4", &["F.2", "F.3"]),
    ("§F.1.4.2", &["F.4"]),
    ("§F.1.4.3.1", &["F.5", "F.6"]),
    ("§F.1.4.3.1.2", &["F.7", "F.8"]),
    ("§F.1.4.3.1.3", &["F.9"]),
    ("§F.2.2.1", &["F.12"]),
    ("§F.2.2.2", &["F.13", "F.14"]),
    ("§F.2.2.3", &["F.15", "F.16"]),
    ("§F.2.2.4", &["F.17"]),
    ("§F.2.2.5", &["F.18"]),
    ("§F.2.4.1", &["F.19"]),
    ("§F.2.4.2", &["F.20"]),
    ("§F.2.4.3.1", &["F.21"]),
    ("§F.2.4.3.1.1", &["F.22"]),
    ("§F.2.4.3.1.2", &["F.23"]),
    ("§F.2.4.3.1.3", &["F.24"]),
    ("§G.1.2.2", &["G.3", "G.4", "G.5", "G.6"]),
    ("§G.1.3.2", &["G.7", "G.8", "G.9"]),
    ("§G.2", &["G.10", "G.11"]),
    ("§E.1.1", &["E.1"]),
    ("§E.1.2", &["E.2"]),
    ("§E.1.3", &["E.3"]),
    ("§E.1.4", &["E.4"]),
    ("§E.1.5", &["E.5"]),
    ("§E.2.1", &["E.6"]),
    ("§E.2.2", &["E.7"]),
    ("§E.2.3", &["E.8"]),
    ("§E.2.4", &["E.9"]),
    ("§E.2.5", &["E.10"]),
    ("§J.1.1", &["J.1"]),
    ("§J.2.1", &["J.3"]),
    ("§K.2", &["K.1", "K.2", "K.3", "K.4"]),
];
