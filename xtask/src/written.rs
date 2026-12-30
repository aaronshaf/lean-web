//! What has become of the units of some texts from one commit to another (spec 006 FR14): what `units-first` judges a hand-off by, and what
//! `next --since` says of each lane. Units are compared by their names. A reader that takes a text apart in another way gives them other ones, and then nobody can
//! say of a unit that somebody wrote it: these are counted apart.

use std::collections::{BTreeMap, BTreeSet};

use crate::coverage::{CALLER, Listed, State, UNSEEN};
use crate::modules::Module;
use crate::{deps, layout};

/// What a unit of a text waits for that no crate reads begins with this.
const READER: &str = "a reader of ";

/// What a unit waits for that a reader takes by itself, a definition with a phrase or a block of IDL, as long as nothing of its text is transcribed. The first
/// entry of the text makes all of these count as written, and they are no work of anybody.
pub const FIRST_ENTRY: &str = "the transcription of its text";

/// Units by their texts and names, each with how far it is.
pub type Units<'a> = BTreeMap<(&'a str, &'a str), &'a State>;

pub fn by_name<'a>(units: impl IntoIterator<Item = &'a Listed>) -> Units<'a> {
    units.into_iter().map(|unit| ((unit.text.as_str(), unit.unit.as_str()), &unit.state)).collect()
}

/// The text that a file is work on: `css-values-4` for `spec-data/css-values-4/20240312/marks.txt`, in any part of the project. Who has read a text, what it is and its
/// license are no work on it, and neither is what a program writes about every text at once (`notation web lists`, `coverage --rules`).
pub fn text_of(path: &str) -> Option<&str> {
    let (text, rest) = layout::inside(path, "spec-data/")?.split_once('/')?;
    let file = rest.rsplit('/').next()?;
    let is_about = ABOUT.contains(&file) || file.starts_with("LICENSE");
    (!is_about).then_some(text)
}

const ABOUT: [&str; 5] = ["readings.txt", "about.txt", "missing.txt", "dictionary.txt", "rules.txt"];

/// The texts that a module of Lean cites in its comments, each with the places, `rfc9110 9.3.1`: a unit is written by that, too, and no file of `spec-data/` says so. What a test
/// cites is written nowhere.
pub fn cited_in(path: &str, source: &str) -> BTreeSet<(String, String)> {
    let is_module = path.ends_with(".lean") && layout::inside(path, "lean/").is_some();
    if !is_module || deps::is_test(&Module::new(path, "").name) {
        return BTreeSet::new();
    }
    units::Tree::cited_in(path, source)
}

/// How many units have moved, each in one of these ways.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Moved {
    /// They were to be written, and are written now; or their whole text was not there, and came with them.
    pub written: usize,
    /// They were to be written, and are left out now with their reasons.
    pub left_out: usize,
    /// They were to be written, and somebody says now that they ask for nothing, which nobody else has read yet.
    pub marked: usize,
    /// They still wait, for less than before.
    pub waits_less: usize,
    /// Paragraphs that nobody had looked at, and that are to be written now.
    pub seen: usize,
    /// A reader takes them by itself, now that something of their text is transcribed.
    pub taken: usize,
    /// They were not there, and are written or left out: a reader takes their text apart in another way.
    pub new: usize,
    /// They were written, and are to be written again or not there any more.
    pub back: usize,
    /// Texts whose units all waited for somebody to read their kind of text, and that are read now.
    pub has_reader: usize,
    /// How many are to be written now.
    pub left: usize,
}

impl Moved {
    pub fn of(before: &Units<'_>, now: &Units<'_>) -> Moved {
        let mut moved = Moved::default();
        let was_there: BTreeSet<&str> = before.keys().map(|(text, _)| *text).collect();
        for (name, new) in now {
            match (before.get(name), new) {
                (Some(State::ToWrite(old)), State::Done | State::ReadOnce) => {
                    let is_taken = old.len() == 1 && old.contains(FIRST_ENTRY);
                    *(if is_taken { &mut moved.taken } else { &mut moved.written }) += 1;
                }
                // One that waits only for a caller in another text is written.
                (Some(State::ToWrite(_)), State::Undecided(what)) if what.starts_with(CALLER) => {
                    moved.written += 1;
                }
                (Some(State::ToWrite(_)), State::LeftOut(_) | State::Undecided(_)) => moved.left_out += 1,
                (Some(State::ToWrite(_)), State::NothingYet) => moved.marked += 1,
                // Somebody had said that it asks for nothing, and it does something after all.
                (Some(State::NothingYet), State::Done | State::ReadOnce) => moved.written += 1,
                (Some(State::ToWrite(old)), State::ToWrite(new)) => {
                    if old.contains(UNSEEN) && !new.contains(UNSEEN) {
                        moved.seen += 1;
                    } else if new.len() < old.len() && new.is_subset(old) {
                        moved.waits_less += 1;
                    }
                }
                (Some(_), State::ToWrite(_)) => moved.back += 1,
                (None, State::Done | State::ReadOnce) if !was_there.contains(name.0) => moved.written += 1,
                (None, State::Done | State::ReadOnce | State::NothingYet | State::LeftOut(_)) => {
                    moved.new += 1
                }
                (None, State::ToWrite(_) | State::Undecided(_)) | (Some(_), _) => {}
            }
        }
        let is_open = |state: &State| matches!(state, State::ToWrite(_));
        moved.back += before.iter().filter(|(name, old)| !is_open(old) && !now.contains_key(*name)).count();
        moved.left = now.values().filter(|state| is_open(state)).count();
        moved.has_reader = read_first(before, now);
        moved
    }
}

/// How many texts have a reader now that had none: all of their units waited for one, and none does.
fn read_first(before: &Units<'_>, now: &Units<'_>) -> usize {
    let waits = |state: &State| matches!(state, State::ToWrite(waits) if waits.iter().any(|what| what.starts_with(READER)));
    let texts = |units: &Units<'_>, is_unread: bool| -> BTreeSet<String> {
        let own = units.iter().filter(|(_, state)| waits(state) == is_unread);
        own.map(|((text, _), _)| text.to_string()).collect()
    };
    let (unread, read) = (texts(before, true), texts(before, false));
    let (still, now_read) = (texts(now, true), texts(now, false));
    unread
        .iter()
        .filter(|text| !read.contains(*text) && !still.contains(*text) && now_read.contains(*text))
        .count()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR14: what somebody wrote is told from what a reader finds by itself, from what is left out, and from what is open again.
    #[test]
    fn units_move_in_one_way_each() {
        let waits = |what: &[&str]| State::ToWrite(what.iter().map(ToString::to_string).collect());
        let out = || State::LeftOut("spec 068 DEC-3".into());
        let listed = |units: &[(&str, State)]| -> Vec<Listed> {
            let one = |(place, state): &(&str, State)| {
                let (text, unit) = place.split_once(':').unwrap();
                Listed {
                    text: text.into(),
                    unit: unit.into(),
                    subsystem: "Codecs".into(),
                    state: state.clone(),
                }
            };
            units.iter().map(one).collect()
        };
        let before = listed(&[
            ("a:1", waits(&["a table"])),
            ("a:2", waits(&["a table"])),
            ("a:3", waits(&["a table", "a formula"])),
            ("a:4", waits(&[UNSEEN])),
            ("a:5", waits(&[FIRST_ENTRY])),
            ("a:6", State::ReadOnce),
            ("a:7", State::Done),
            ("a:8", State::ReadOnce),
            ("a:9", waits(&["a table"])),
            ("a:12", waits(&["a table"])),
            ("a:13", waits(&[UNSEEN])),
            ("a:14", State::NothingYet),
            ("a:15", State::NothingYet),
            ("b:x", waits(&["a reader of PDFs"])),
        ]);
        let now = listed(&[
            ("a:1", State::ReadOnce),
            ("a:2", out()),
            ("a:3", waits(&["a formula"])),
            ("a:4", waits(&["a sentence"])),
            ("a:5", State::ReadOnce),
            ("a:6", waits(&["a table"])),
            ("a:8", State::Done),
            ("a:9", waits(&["a figure"])),
            ("a:10", State::Done),
            ("a:11", waits(&["a table"])),
            ("a:12", State::Undecided("a caller: b#1".into())),
            // A mark that says that something asks for nothing writes nothing, and neither does who reads it.
            ("a:13", State::NothingYet),
            ("a:14", out()),
            ("a:15", State::ReadOnce),
            ("b:1", waits(&["a table"])),
            // A text that nobody had, with what is written of it.
            ("c:1", State::ReadOnce),
            ("c:2", out()),
        ]);
        let moved = Moved::of(&by_name(&before), &by_name(&now));
        let expected = Moved {
            written: 4,
            left_out: 1,
            marked: 1,
            waits_less: 1,
            seen: 1,
            taken: 1,
            new: 2,
            back: 2,
            has_reader: 1,
            left: 6,
        };
        assert_eq!(moved, expected);
        assert_eq!(Moved::of(&by_name(&now), &by_name(&now)), Moved { left: 6, ..Moved::default() });
    }
}
