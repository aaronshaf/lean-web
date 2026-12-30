//! Whether the reader of a text uses all that it takes from it (spec 003 FR8). A table that was read, or a value that was found, can
//! still be dropped. So each word and each sign of these places is changed, one at a time; each line is left out, put twice, and put
//! behind the next one; and so are paragraphs that stand next to each other. The reader has to refuse such a text, or to write
//! something else from it.

use std::ops::Range;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::Result;

use crate::abnf;
use crate::drawings::Drawing;
use crate::pages::{Paragraph, indentation};
use crate::phrases::{Place, with_places};
use crate::presentation::{is_comment, is_others, is_unordered};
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
    let ([found], count) = unnoticed_by(reading, read, |own| [own == written]);
    (found, count)
}

/// The same for several ways to look at what the reader gives: `is_same` says for each whether that is what it was. So a text is read once for each
/// change, and not once for each way.
pub fn unnoticed_by<T, const N: usize>(
    reading: &Reading,
    read: impl Fn(&mut Reading) -> Result<T> + Sync,
    is_same: impl Fn(&T) -> [bool; N] + Sync,
) -> ([Vec<String>; N], usize) {
    let changes = changes(reading);
    let open = reading.open_parts().len();
    let (next, found) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    let work = || {
        loop {
            let number = next.fetch_add(1, Ordering::Relaxed);
            let Some(change) = changes.get(number) else { break };
            let (section, paragraphs) = change.made(reading);
            let mut other = reading.with(section, paragraphs);
            let Ok(own) = read(&mut other) else { continue };
            let same = is_same(&own);
            if same.contains(&true)
                && other.open_parts().len() == open
                && !change.means_the_same(reading)
                && let Ok(mut found) = found.lock()
            {
                found.push((number, same));
            }
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..processors::share() {
            scope.spawn(work);
        }
    });
    let mut found = found.into_inner().unwrap_or_default();
    found.sort_by_key(|(number, _)| *number);
    let of = |way: usize| {
        let own = found.iter().filter(|(_, same)| same[way]);
        own.map(|(number, _)| changes[*number].shown(reading)).collect()
    };
    (std::array::from_fn(of), changes.len())
}

/// The changes of what was read. Digits with a check value need none.
fn changes(reading: &Reading) -> Vec<Change> {
    let mut found = Vec::new();
    for (own, section) in reading.rfc.sections.iter().enumerate() {
        let is_given = |i: usize| reading.given.contains(&(own, i));
        // Which of two structures is first says nothing, and all that is in one of them does.
        let is_drawn = |i: usize| reading.drawn.contains(&(own, i));
        let is_ruled =
            |i: usize, n: usize| reading.ruled.get(&(own, i)).is_some_and(|lines| lines.contains(&n));
        let shown = |i: usize, n: usize| reading.shown.get(&(own, i)).and_then(|lines| lines.get(&n));
        let (_, ends, places) = with_places(&section.paragraphs);
        let values = reading.values.get(&own).map_or(&[][..], Vec::as_slice);
        let starts: Vec<usize> = [0].into_iter().chain(ends.iter().copied()).collect();
        let has_values =
            |i: usize| values.iter().any(|value| starts[i] <= value.start && value.end <= starts[i + 1]);
        for (i, paragraph) in section.paragraphs.iter().enumerate() {
            let definitions = Definitions::of(reading, own, i);
            let is_box = is_drawn(i) && Drawing::is_one(paragraph);
            for (n, line) in paragraph.lines.iter().enumerate() {
                // Definitions are read without their comments.
                let is_of_definition = |place: &Range<usize>| {
                    let own = definitions.as_ref().and_then(|own| Some((&own.lines, own.line(n)?)));
                    own.is_some_and(|(lines, n)| !is_comment(lines, n, place.start))
                };
                let is_read = |place: &Range<usize>| {
                    is_given(i)
                        || is_drawn(i)
                        || is_ruled(i, n) && !abnf::is_comment(line, place.start)
                        || shown(i, n).is_some_and(|own| own.contains(&place.start))
                        || is_of_definition(place)
                        || at(&places, i, n, place.start).is_some_and(|start| {
                            values.iter().any(|value| value.start <= start && start < value.end)
                        })
                };
                // A line of a box says where it begins and ends, and nothing more.
                let tokens = if is_box && Drawing::has_edge(paragraph, n) {
                    std::iter::once(indentation(line)..line.len()).collect()
                } else {
                    tokens(line)
                };
                found.extend(
                    tokens
                        .iter()
                        .filter(|place| is_read(place))
                        .map(|place| Change::Word(own, i, n, place.clone())),
                );
                let is_shown = shown(i, n).is_some();
                if is_given(i)
                    || is_drawn(i)
                    || is_ruled(i, n)
                    || is_shown
                    || tokens.iter().any(is_of_definition)
                {
                    found.push(Change::Without(own, i, n));
                    found.push(Change::Twice(own, i, n));
                    // An example says nothing about a line that is none.
                    if paragraph.lines.get(n + 1).is_some_and(|next| next.trim() != line.trim())
                        && (!is_shown || shown(i, n + 1).is_some())
                    {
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

/// The lines of definitions in TLS's presentation language from their beginning to the end of one of their paragraphs.
struct Definitions {
    lines: Vec<String>,
    /// The number that the first line of the paragraph has among them, and how many lines of it are before them.
    from: usize,
    apart: usize,
}

impl Definitions {
    fn of(reading: &Reading, section: usize, paragraph: usize) -> Option<Definitions> {
        let &(first, apart) = reading.defined.get(&(section, paragraph))?;
        let paragraphs = &reading.rfc.sections[section].paragraphs;
        let mut lines = paragraphs[first].lines[apart..].to_vec();
        let mut from = 0;
        for paragraph in &paragraphs[first + 1..=paragraph] {
            lines.push(String::new());
            from = lines.len();
            lines.extend(paragraph.lines.iter().cloned());
        }
        Some(Definitions { lines, from, apart: if first == paragraph { apart } else { 0 } })
    }

    /// The number of a line of the paragraph among them.
    fn line(&self, n: usize) -> Option<usize> {
        Some(self.from + n.checked_sub(self.apart)?)
    }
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
        '~' => '^',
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
    /// reader refuses it behind that. Definitions have parts that can stand in any order too.
    fn means_the_same(&self, reading: &Reading) -> bool {
        let (own, i, n) = match self {
            Change::Word(own, i, n, _) | Change::Without(own, i, n) | Change::Behind(own, i, n) => {
                (own, i, n)
            }
            Change::Twice(own, i, n) => {
                let paragraph = &reading.rfc.sections[*own].paragraphs[*i];
                if reading.drawn.contains(&(*own, *i)) && Drawing::is_one(paragraph) {
                    return Drawing::is_same(paragraph, &self.made(reading).1[*i]);
                }
                let line = &paragraph.lines[*n];
                let start = line.len() - line.trim_start().len();
                // A rule can stand twice, and so can a comment and an example.
                return reading.shown.contains_key(&(*own, *i))
                    || reading.ruled.contains_key(&(*own, *i))
                        && (abnf::begins(line) || abnf::is_comment(line, start));
            }
            Change::ParagraphBehind(..) => return false,
        };
        let paragraph = &reading.rfc.sections[*own].paragraphs[*i];
        if reading.drawn.contains(&(*own, *i)) && Drawing::is_one(paragraph) {
            let (_, paragraphs) = self.made(reading);
            return paragraphs.get(*i).is_some_and(|other| Drawing::is_same(paragraph, other));
        }
        if reading.ruled.contains_key(&(*own, *i)) {
            // Rules can stand in any order, and with any comment.
            let is_only_comment = |n: usize| {
                let line = &paragraph.lines[n];
                abnf::is_comment(line, line.len() - line.trim_start().len())
            };
            let is_same = match self {
                Change::Behind(..) => {
                    is_only_comment(*n)
                        || is_only_comment(n + 1)
                        || abnf::begins(&paragraph.lines[*n]) && abnf::begins(&paragraph.lines[n + 1])
                }
                _ => is_only_comment(*n),
            };
            if is_same {
                return true;
            }
        }
        if let Some(own) = Definitions::of(reading, *own, *i)
            && let Some(n) = own.line(*n)
        {
            let has_others = |n: usize| own.lines.get(n).is_some_and(|line| is_others(line));
            let is_the_same = match self {
                Change::Behind(..) => has_others(n) || has_others(n + 1) || is_unordered(&own.lines, n),
                _ => has_others(n),
            };
            if is_the_same {
                return true;
            }
        }
        if !matches!(self, Change::Behind(..)) {
            return false;
        }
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

    /// spec 003 FR8, spec 069 FR1: every change of a drawing below a ruler of bits is noticed, but for those that draw the same; and a reader that
    /// drops a name is found.
    #[test]
    fn changes_of_drawings_are_noticed() {
        let edge = "+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+";
        let numbers = "    0                   1\n    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5\n";
        let value = "   \\                               \\\n   /             Value             /\n";
        let text = format!(
            "\n1.  A\n\n{numbers}   {edge}\n   |   Type = 1    |    Length     |\n   {edge}\n{value}   {edge}\n"
        );
        let shown = |reading: &mut Reading| {
            let parts = reading.drawings()?[0].1[0].parts()?;
            Ok(parts.iter().map(|part| format!("{part:?}")).collect::<Vec<_>>())
        };
        let mut reading = Reading::new(&text);
        let written = shown(&mut reading).unwrap();
        let (found, count) = unnoticed(&reading, &written, shown);
        assert!(found.is_empty() && count > 50, "{count}: {found:?}");
        // The second part is the length.
        let dropped = |reading: &mut Reading| {
            let mut parts = shown(reading)?;
            parts.remove(1);
            Ok(parts)
        };
        let mut reading = Reading::new(&text);
        let written = dropped(&mut reading).unwrap();
        let (found, _) = unnoticed(&reading, &written, dropped);
        assert_eq!(found, ["1: `Lengtg` for `Length` in `|   Type = 1    |    Length     |`"]);
    }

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

    /// spec 003 FR8: of a change that only one part of what is written shows, both are told.
    #[test]
    fn what_is_written_can_be_looked_at_in_parts() {
        let mut reading = Reading::new(TEXT);
        let both =
            |reading: &mut Reading| Ok((read(reading, "nothing")?, read(&mut Reading::new(TEXT), "")?));
        let written = both(&mut reading).unwrap();
        let ([all, last], count) = unnoticed_by(&reading, both, |own| [*own == written, own.1 == written.1]);
        // What is refused is noticed, however one looks at it.
        assert!(all.is_empty() && last.len() > 10 && last.len() < count, "{} of {count}", last.len());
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

    /// spec 069 FR2, spec 003 FR8: rules in ABNF are changed too, but for their comments and the sentences below them, and it says nothing in which
    /// order they stand.
    #[test]
    fn rules_that_are_dropped_are_told() {
        let text = "\n1.  A\n\n   a = b ; a comment\n     / c\n     ; another one\n   d = 2e\n   And here is what they are for.\n";
        let of = |reading: &mut Reading, count: usize| {
            let found = reading.rules(&[])?;
            Ok(found
                .iter()
                .flat_map(|(_, all)| all.iter().take(count).map(crate::abnf::Rule::print))
                .collect::<Vec<_>>())
        };
        let mut reading = Reading::new(text);
        let mut written = of(&mut reading, 2).unwrap();
        written.sort();
        // 3, 2 and 3 words and signs, and each of the 4 lines away, twice, and behind the one below it.
        let sorted = |other: &mut Reading| {
            of(other, 2).map(|mut own| {
                own.sort();
                own
            })
        };
        assert_eq!(unnoticed(&reading, &written, sorted), (vec![], 3 + 2 + 3 + 3 * 4));
        let written = of(&mut Reading::new(text), 1).unwrap();
        let (found, _) = unnoticed(&reading, &written, |other| of(other, 1));
        assert!(found.contains(&"1: `2d` for `2e` in `d = 2e`".to_string()), "{found:#?}");
        assert!(found.iter().all(|own| own.contains("`d = 2e`")), "{found:#?}");
    }

    /// spec 069 FR1, spec 003 FR8: definitions in TLS's presentation language are changed too, but for what their comments say and where they stand when that
    /// means nothing.
    #[test]
    fn definitions_that_are_dropped_are_told() {
        let text =
            "\n1.  A\n\n   Two of them:\n   enum { a(1), b(2) } E;   /* a comment */\n   uint8 F[4];\n";
        let mut reading = Reading::new(text);
        let of = |reading: &mut Reading, drops: bool| {
            let found = reading.definitions()?;
            let members =
                found.iter().flat_map(|(_, blocks)| blocks.iter().flat_map(|one| one.block.members.clone()));
            let skipped = usize::from(drops);
            Ok(members.skip(skipped).map(|own| crate::presentation::Block::words(&[own])).collect::<Vec<_>>())
        };
        let written = of(&mut reading, false).unwrap();
        // 14 and 6 signs, and each of the two lines away and twice. That the first is behind the second says the same.
        let (found, count) = unnoticed(&reading, &written, |other| of(other, false));
        assert_eq!((found, count), (vec![], 14 + 6 + 2 + 2 + 1));
        let mut reading = Reading::new(text);
        let written = of(&mut reading, true).unwrap();
        let (found, _) = unnoticed(&reading, &written, |other| of(other, true));
        assert!(
            found.contains(&"1: `2` for `1` in `enum { a(1), b(2) } E;   /* a comment */`".to_string()),
            "{found:#?}"
        );
        assert!(
            found.iter().all(|own| !own.contains("comment` for") && !own.contains("F[4];`")),
            "{found:#?}"
        );
    }

    /// spec 069 FR1, spec 003 FR8: a change that leaves more unread is noticed by who asks for all of a text, and not by who reads a part of it.
    #[test]
    fn who_reads_a_part_is_asked_for_no_more() {
        let text = "\n1.  A\n\n      x = 4\n\n      y = 5\n";
        let first = |reading: &mut Reading, is_part: bool| {
            let _ = reading.paragraph("§1", "x = 4");
            if is_part {
                reading.ask_for_no_more();
            }
            Ok("x")
        };
        let unnoticed = |is_part: bool| {
            let mut reading = Reading::new(text);
            let written = first(&mut reading, is_part).unwrap();
            unnoticed(&reading, &written, |other| first(other, is_part)).0
        };
        assert!(
            !unnoticed(false).iter().any(|own| own == "1: `w` for `x` in `x = 4`"),
            "{:?}",
            unnoticed(false)
        );
        assert!(unnoticed(true).len() > unnoticed(false).len());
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
