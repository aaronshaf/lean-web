//! Whether the reader of a text uses all that it takes from it (spec 003 FR8). A table that was read, or a value that was found, can
//! still be dropped. So each word and each sign of these places is changed, one at a time; each line is left out, put twice, and put
//! behind the next one; and so are paragraphs that stand next to each other. The reader has to refuse such a text, or to write
//! something else from it.

use std::ops::Range;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::Result;

use crate::pages::Paragraph;
use crate::phrases::{Place, with_places};
use crate::reading::Reading;

/// A change of one place, by the numbers of the section, the paragraph and the line.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Change {
    /// Another word or sign is in this place of the line.
    Word(usize, usize, usize, Range<usize>),
    Without(usize, usize, usize),
    Twice(usize, usize, usize),
    /// The line is behind the one after it.
    Behind(usize, usize, usize),
    /// The paragraph is behind the one after it.
    ParagraphBehind(usize, usize),
}

/// What a reader does not notice, each with its section, and how many changes there were. `reading` is a text after it was read, and
/// `written` what the reader gave. A change is noticed as well when it leaves more unread than the text itself.
pub fn unnoticed<T: PartialEq + Sync>(
    reading: &Reading,
    written: &T,
    read: impl Fn(&mut Reading) -> Result<T> + Sync,
) -> (Vec<String>, usize) {
    let changes = changes(reading);
    let open = reading.open_parts().len();
    let (next, found) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    let work = || {
        while let Some(change) = changes.get(next.fetch_add(1, Ordering::Relaxed)) {
            let (section, paragraphs) = change.made(reading);
            let mut other = reading.with(section, paragraphs);
            if read(&mut other).is_ok_and(|own| own == *written)
                && other.open_parts().len() == open
                && !change.means_the_same(reading)
                && let Ok(mut found) = found.lock()
            {
                found.push(change);
            }
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, usize::from) {
            scope.spawn(work);
        }
    });
    let mut found = found.into_inner().unwrap_or_default();
    found.sort_by_key(|change| changes.iter().position(|own| own == *change));
    (found.into_iter().map(|change| change.shown(reading)).collect(), changes.len())
}

/// The changes of what was read. Digits with a check value need none.
fn changes(reading: &Reading) -> Vec<Change> {
    let mut found = Vec::new();
    for (own, section) in reading.rfc.sections.iter().enumerate() {
        let is_given = |i: usize| reading.given.contains(&(own, i));
        let (_, ends, places) = with_places(&section.paragraphs);
        let values = reading.values.get(&own).map_or(&[][..], Vec::as_slice);
        let starts: Vec<usize> = [0].into_iter().chain(ends.iter().copied()).collect();
        let has_values =
            |i: usize| values.iter().any(|value| starts[i] <= value.start && value.end <= starts[i + 1]);
        for (i, paragraph) in section.paragraphs.iter().enumerate() {
            for (n, line) in paragraph.lines.iter().enumerate() {
                let is_read = |place: &Range<usize>| {
                    is_given(i)
                        || at(&places, i, n, place.start).is_some_and(|start| {
                            values.iter().any(|value| value.start <= start && start < value.end)
                        })
                };
                found.extend(
                    tokens(line).into_iter().filter(is_read).map(|place| Change::Word(own, i, n, place)),
                );
                if is_given(i) {
                    found.push(Change::Without(own, i, n));
                    found.push(Change::Twice(own, i, n));
                    if paragraph.lines.get(n + 1).is_some_and(|next| next.trim() != line.trim()) {
                        found.push(Change::Behind(own, i, n));
                    }
                }
            }
            let is_read = |i: usize| is_given(i) || i < section.paragraphs.len() && has_values(i);
            if is_read(i) && is_read(i + 1) {
                found.push(Change::ParagraphBehind(own, i));
            }
        }
    }
    found
}

/// Where a place of a line is in the one line of a section.
fn at(places: &[Place], paragraph: usize, line: usize, column: usize) -> Option<usize> {
    let word = places
        .iter()
        .rev()
        .find(|word| (word.paragraph, word.line) == (paragraph, line) && word.column <= column)?;
    Some(word.at + column - word.column)
}

/// The words and signs of a line. A sign that stands several times without a space is one, `<<` and `----`.
fn tokens(line: &str) -> Vec<Range<usize>> {
    let mut found: Vec<Range<usize>> = Vec::new();
    let is_of_word = |c: char| c.is_alphanumeric() || c == '_';
    for (i, c) in line.char_indices().filter(|(_, c)| *c != ' ') {
        match found.last_mut() {
            Some(last)
                if last.end == i
                    && line[..i].ends_with(|before| before == c || is_of_word(before) && is_of_word(c)) =>
            {
                last.end = i + c.len_utf8();
            }
            _ => found.push(i..i + c.len_utf8()),
        }
    }
    found
}

/// Another word or sign that is as long: `65521` is `65522`, `next` is `nexs`, and `<<` is `<>`.
fn other(token: &str) -> String {
    let mut out = token.to_string();
    let Some(last) = out.pop() else { return out };
    out.push(match last {
        '0'..='8' => char::from(last as u8 + 1),
        '9' => '0',
        'a' | 'A' => char::from(last as u8 + 1),
        'b'..='z' | 'B'..='Z' => char::from(last as u8 - 1),
        '<' => '>',
        '>' => '<',
        '+' | '=' => '-',
        '-' | '*' => '+',
        '&' => '^',
        '|' => '&',
        '(' => '[',
        ')' => ']',
        ',' => '.',
        '"' => '\'',
        _ => '~',
    });
    out
}

impl Change {
    fn section(&self) -> usize {
        match self {
            Change::Word(own, ..)
            | Change::Without(own, ..)
            | Change::Twice(own, ..)
            | Change::Behind(own, ..)
            | Change::ParagraphBehind(own, _) => *own,
        }
    }

    /// Whether the text says the same with it: a line of C that only declares variables can stand anywhere before they are used, and the
    /// reader refuses it behind that.
    fn means_the_same(&self, reading: &Reading) -> bool {
        let Change::Behind(own, i, n) = self else { return false };
        let paragraph = &reading.rfc.sections[*own].paragraphs[*i];
        let declares = |line: &str| {
            let words: Vec<&str> = line.trim().trim_end_matches(';').split_whitespace().collect();
            let is_name =
                |word: &&str| word.trim_end_matches(',').chars().all(|c| c.is_alphanumeric() || c == '_');
            const TYPES: [&str; 5] = ["int", "unsigned", "uint8_t", "uint32_t", "uint64_t"];
            line.ends_with(';') && words.len() > 1 && TYPES.contains(&words[0]) && words.iter().all(is_name)
        };
        declares(&paragraph.lines[*n]) || declares(&paragraph.lines[n + 1])
    }

    /// The paragraphs of the section with this change.
    fn made(&self, reading: &Reading) -> (usize, Vec<Paragraph>) {
        let own = self.section();
        let mut paragraphs = reading.rfc.sections[own].paragraphs.clone();
        match self {
            Change::Word(_, i, n, place) => {
                let line = &mut paragraphs[*i].lines[*n];
                line.replace_range(place.clone(), &other(&line[place.clone()]));
            }
            Change::Without(_, i, n) => {
                paragraphs[*i].lines.remove(*n);
                if paragraphs[*i].lines.is_empty() {
                    paragraphs.remove(*i);
                }
            }
            Change::Twice(_, i, n) => {
                let line = paragraphs[*i].lines[*n].clone();
                paragraphs[*i].lines.insert(*n, line);
            }
            Change::Behind(_, i, n) => paragraphs[*i].lines.swap(*n, n + 1),
            Change::ParagraphBehind(_, i) => paragraphs.swap(*i, i + 1),
        }
        (own, paragraphs)
    }

    fn shown(&self, reading: &Reading) -> String {
        let section = &reading.rfc.sections[self.section()];
        let line = |i: usize, n: usize| section.paragraphs[i].lines[n].trim();
        let what = match self {
            Change::Word(_, i, n, place) => {
                let own = &section.paragraphs[*i].lines[*n];
                format!("`{}` for `{}` in `{}`", other(&own[place.clone()]), &own[place.clone()], own.trim())
            }
            Change::Without(_, i, n) => format!("without `{}`", line(*i, *n)),
            Change::Twice(_, i, n) => format!("`{}` twice", line(*i, *n)),
            Change::Behind(_, i, n) => format!("`{}` behind `{}`", line(*i, *n), line(*i, n + 1)),
            Change::ParagraphBehind(_, i) => {
                format!("`{}` and its paragraph behind `{}`", line(*i, 0), line(i + 1, 0))
            }
        };
        format!("{}: {what}", section.name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\n1.  Fields\n\n   A field has 14 bits.\n\n      Name  Bits\n      ----  ----\n      LEN   5\n      DIST  9\n\n      \
                        for (i = 0; i < n; i++) {\n         int a;\n         f(i, a);\n      }\n";

    /// What is written of the text by a reader that looks at everything, or drops something.
    fn read(reading: &mut Reading, drops: &str) -> Result<String> {
        let [bits] = reading.numbers::<1>("§1", "A field has {n} bits.")?;
        let table = reading.columns("§1", &["Name", "Bits"])?;
        let code = reading.code("§1", "for (")?;
        let rows: Vec<String> = table.rows.iter().map(|row| row.join(" ")).collect();
        Ok(match drops {
            "the sentence" => format!("{rows:?} {code}"),
            "the table" => format!("{bits} {code}"),
            "the last row" => format!("{bits} {:?} {code}", &rows[..1]),
            "the code" => format!("{bits} {rows:?}"),
            _ => format!("{bits} {rows:?} {}", code.split_whitespace().collect::<Vec<_>>().join(" ")),
        })
    }

    /// spec 003 FR8: whoever drops a value, a table, a row of it or a piece of code is told so, and whoever uses all of them is not.
    #[test]
    fn what_is_dropped_is_told() {
        let dropped = |drops: &str| {
            let mut reading = Reading::new(TEXT);
            let written = read(&mut reading, drops).unwrap();
            unnoticed(&reading, &written, |other| read(other, drops))
        };
        // One value; 8 words and 4 lines of the table, and 25 and 4 of the code; and three paragraphs that follow one another.
        let lines = 4 + 4 + 3;
        let (found, count) = dropped("nothing");
        assert_eq!((found, count), (vec![], 1 + 8 + lines + 25 + lines + 2));
        for (drops, count, one) in [
            ("the sentence", 1, "1: `15` for `14` in `A field has 14 bits.`"),
            // Two words, the line without them and with them twice, and the row before it twice.
            ("the last row", 5, "1: without `DIST  9`"),
            // Four words, each row away and twice, both in the other order, and the line of dashes twice, which is a row then.
            ("the table", 4 + 2 + 2 + 1 + 1, "1: `LEN   5` behind `DIST  9`"),
            // All but the first two words and the first line, by which it is found, and `int a;` behind the line below it.
            ("the code", 25 - 2 + lines - 3, "1: `f(i, a);` twice"),
        ] {
            let (found, _) = dropped(drops);
            assert!(
                found.len() == count && found.iter().any(|own| own == one),
                "{drops}: {} {found:#?}",
                found.len()
            );
        }
    }

    /// spec 003 FR8: a line of C that only declares variables can stand before or behind another one.
    #[test]
    fn declarations_can_stand_elsewhere() {
        let mut reading = Reading::new(TEXT);
        let written = read(&mut reading, "").unwrap();
        let all = changes(&reading);
        let same: Vec<String> =
            all.iter().filter(|own| own.means_the_same(&reading)).map(|own| own.shown(&reading)).collect();
        assert_eq!(same, ["1: `for (i = 0; i < n; i++) {` behind `int a;`", "1: `int a;` behind `f(i, a);`"]);
        assert!(written.starts_with("14"));
    }

    /// spec 003 FR8: another word is as long, so that a table still has its columns.
    #[test]
    fn words_change_in_their_place() {
        for (own, expected) in [
            ("65521", "65522"),
            ("9", "0"),
            ("next", "nexs"),
            ("a", "b"),
            ("<<", "<>"),
            ("=", "-"),
            ("----", "---+"),
        ] {
            assert_eq!(other(own), expected);
        }
        let shown =
            |line: &str| tokens(line).into_iter().map(|place| line[place].to_string()).collect::<Vec<_>>();
        assert_eq!(shown("a_1 <<= b[2]--;"), ["a_1", "<<", "=", "b", "[", "2", "]", "--", ";"]);
    }
}
