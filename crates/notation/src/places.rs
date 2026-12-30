//! Words by their place in a text (docs/notation.md, "Words by their place").
//!
//! Where the terms of a text do not let us write its words down, its phrasebook says where they stand:
//!
//! ```text
//! let $x = #floor($q)
//!   @sec-temporal-round:12.4-61 $x=9-9 $x=42-42 $q=48-60 #1f0c55ab
//! ```
//!
//! That is line 12 of the clause, counted from its opening tag, and there the characters 4 to 61. In the place of the characters 9
//! and 42 stands `$x`, and of those from 48 to 60 `$q`, as they would in a phrasebook with words. The number at the end is made of the
//! words: when they are other words in another version of the text, nobody reads our meaning into them. Several lines are one with a
//! space between them: `@sec-temporal-round:12-14.4-161`.

use std::ops::RangeInclusive;

use anyhow::{Context, Result, ensure};
use units::marks;

use crate::phrase;
use crate::spec::{Clause, Spec};

/// A place in a text, and what stands there in the place of some of the words.
#[derive(Debug, PartialEq, Eq)]
struct Place {
    clause: String,
    lines: RangeInclusive<usize>,
    characters: RangeInclusive<usize>,
    instead: Vec<(String, RangeInclusive<usize>)>,
    /// Made of the words that stand there.
    number: String,
}

/// The number of some words, in hexadecimal digits.
pub fn number_of(words: &str) -> String {
    format!("{:016x}", marks::number_of(words))
}

/// `12` or `12-14`, and what comes after it.
fn range(text: &str) -> Option<(RangeInclusive<usize>, &str)> {
    let number = |text: &str| -> Option<(usize, usize)> {
        let len = text.bytes().take_while(u8::is_ascii_digit).count();
        Some((text[..len].parse().ok()?, len))
    };
    let (first, len) = number(text)?;
    let rest = &text[len..];
    match rest.strip_prefix('-').and_then(|after| Some((number(after)?, after))) {
        Some(((last, len), after)) => Some((first..=last, &after[len..])),
        None => Some((first..=first, rest)),
    }
}

impl Place {
    /// The place that a text begins with, after its `@`, and what comes after it. Nothing when none is there: an `@` is also a constant.
    fn read(text: &str) -> Option<(Place, &str)> {
        let (clause, rest) = text.split_once(':')?;
        if clause.is_empty() || clause.contains(char::is_whitespace) {
            return None;
        }
        let (lines, rest) = range(rest)?;
        let (characters, mut rest) = range(rest.strip_prefix('.')?)?;
        let mut instead = Vec::new();
        while !rest.starts_with(" #") {
            let (what, after) = rest.strip_prefix(' ')?.split_once('=')?;
            // `$a = $b` can not stand in the place of anything.
            let (characters, after) = range(after)?;
            instead.push((what.to_string(), characters));
            rest = after;
        }
        let len = rest[2..].bytes().take_while(u8::is_ascii_hexdigit).count();
        let (number, rest) = rest[2..].split_at(len);
        Some((
            Place { clause: clause.to_string(), lines, characters, instead, number: number.to_string() },
            rest,
        ))
    }

    fn show(&self) -> String {
        let range = |range: &RangeInclusive<usize>| match range.start() == range.end() {
            true => range.start().to_string(),
            false => format!("{}-{}", range.start(), range.end()),
        };
        let instead = self.instead.iter().map(|(what, characters)| format!(" {what}={}", range(characters)));
        let (lines, characters) = (range(&self.lines), range(&self.characters));
        format!("@{}:{lines}.{characters}{} #{}", self.clause, instead.collect::<String>(), self.number)
    }

    /// The words that stand there, with what is in the place of some of them.
    fn words(&self, spec: &Spec) -> Result<String> {
        let whole = lines_of(spec, &self.clause, &self.lines)?;
        let all: Vec<char> = whole.chars().collect();
        let part = |from: usize, to: usize| -> Result<String> {
            let part = from.checked_sub(1).and_then(|from| all.get(from..to));
            Ok(part.with_context(|| format!("no characters {from} to {to}"))?.iter().collect())
        };
        let words = part(*self.characters.start(), *self.characters.end())?;
        let number = number_of(&words);
        ensure!(number == self.number, "the words there have the number {number}, and not {}", self.number);
        let mut out = String::new();
        let mut at = *self.characters.start();
        for (what, characters) in &self.instead {
            ensure!(at <= *characters.start(), "`{what}` stands before what comes before it");
            out += &part(at, characters.start() - 1)?;
            out += what;
            at = characters.end() + 1;
        }
        Ok(out + &part(at, *self.characters.end())?)
    }
}

/// The number that a line has in a clause. One of another file, which stands in the clause because it is imported there, has none.
fn line_of(spec: &Spec, clause: &Clause, i: usize) -> Option<usize> {
    let (first, there) = (&spec.places[clause.start], &spec.places[i]);
    (there.file == first.file).then(|| there.line + 1 - first.line)
}

/// Some lines of a clause as one, counted from the one with its opening tag.
fn lines_of(spec: &Spec, id: &str, lines: &RangeInclusive<usize>) -> Result<String> {
    let clause = spec.all().into_iter().find(|clause| clause.id == id);
    let clause = clause.with_context(|| format!("the text has no {id}"))?;
    let there = (clause.start..clause.end)
        .filter(|&i| line_of(spec, clause, i).is_some_and(|line| lines.contains(&line)));
    let there: Vec<&str> = there.map(|i| spec.lines[i].trim()).collect();
    ensure!(!there.is_empty(), "{id} has no line {}", lines.start());
    Ok(there.join(" "))
}

/// A phrasebook by places, with the words that stand there.
pub fn words(text: &str, spec: &Spec) -> Result<String> {
    let mut out = String::new();
    for (i, line) in text.lines().enumerate() {
        let mut rest = line;
        while let Some(at) = rest.find('@') {
            out += &rest[..at];
            rest = &rest[at + 1..];
            match Place::read(rest) {
                Some((place, after)) => {
                    out += &place.words(spec).with_context(|| format!("line {}: {}", i + 1, place.show()))?;
                    rest = after;
                }
                None => out.push('@'),
            }
        }
        out += rest;
        out.push('\n');
    }
    Ok(out)
}

/// A phrasebook with words, by places: for each wording the first place in the text that has it. The other way round than `words`.
pub fn places(text: &str, spec: &Spec) -> Result<String> {
    let all = Lines::of(spec);
    let mut out = String::new();
    let mut section = "";
    let mut problems = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let mut place = |words: &str| match all.find(words).or_else(|| all.find_capital(words)) {
            Some(place) => place.show(),
            None => {
                problems.push(format!("line {}: the text has no `{words}`", i + 1));
                words.to_string()
            }
        };
        if let Some(name) = line.strip_prefix('[').and_then(|line| line.strip_suffix(']')) {
            section = name;
        }
        let new = match section {
            _ if line.is_empty() || line.starts_with(['#', '[']) => line.to_string(),
            "remarks" | "claims" | "members" => place(line),
            "asides" => format!("\"{}\"", place(line.trim_matches('"'))),
            "captions" => match line.split_once(" | ") {
                Some((of, caption)) => format!("{of} | {}", place(caption)),
                None => line.to_string(),
            },
            "typenames" if !phrase::has_usual_words(line) => {
                let mut parts = line.splitn(4, " | ").map(str::to_string).collect::<Vec<_>>();
                parts
                    .iter_mut()
                    .skip(1)
                    .take(2)
                    .filter(|part| *part != "-")
                    .for_each(|part| *part = place(part));
                parts.join(" | ")
            }
            _ => match line.strip_prefix("  ") {
                Some(template) if !matches!(section, "operations" | "implementation") => {
                    let (template, label) = phrase::labelled(template);
                    format!(
                        "  {}{}",
                        place(template),
                        label.map(|label| format!(" {{{label}}}")).unwrap_or_default()
                    )
                }
                _ => line.to_string(),
            },
        };
        out += &new;
        out.push('\n');
    }
    ensure!(problems.is_empty(), "{}", problems.join("\n"));
    Ok(out)
}

/// A piece of a wording: words that stand there, or something in the place of any words.
#[derive(Debug, PartialEq, Eq)]
enum Piece<'a> {
    Words(&'a str),
    Any(&'a str),
}

/// The pieces of a wording.
fn pieces(template: &str) -> Vec<Piece<'_>> {
    let mut out = Vec::new();
    let mut from = 0;
    let mut at = 0;
    while at < template.len() {
        let rest = &template[at..];
        let len = match rest.strip_prefix('$') {
            Some(after) if after.starts_with(|c: char| c.is_ascii_alphabetic()) => {
                1 + phrase::hole_len(after)
            }
            _ if rest.starts_with("a(n) ") => "a(n)".len(),
            _ => 0,
        };
        if len == 0 {
            at += rest.chars().next().map_or(1, char::len_utf8);
            continue;
        }
        if from < at {
            out.push(Piece::Words(&template[from..at]));
        }
        out.push(Piece::Any(&template[at..at + len]));
        at += len;
        from = at;
    }
    if from < at {
        out.push(Piece::Words(&template[from..at]));
    }
    out
}

/// Where the pieces stand in a line from a byte on: where each piece in the place of any words begins and ends.
fn stand(pieces: &[Piece<'_>], line: &str, from: usize) -> Option<(usize, Vec<(usize, usize)>)> {
    match pieces {
        [] => Some((from, vec![])),
        [Piece::Words(words), rest @ ..] => {
            let end = from + line[from..].starts_with(words).then_some(words.len())?;
            stand(rest, line, end)
        }
        [Piece::Any(_)] => {
            // The next word, without what ends the sentence.
            let word =
                line[from..].split(' ').next().unwrap_or_default().trim_end_matches(['.', ',', ':', ';']);
            (!word.is_empty()).then_some((from + word.len(), vec![(from, from + word.len())]))
        }
        [Piece::Any(_), rest @ ..] => {
            let ends = line[from..].char_indices().skip(1).map(|(at, _)| from + at).chain([line.len()]);
            ends.filter(|end| *end > from).find_map(|end| {
                let (last, mut found) = stand(rest, line, end)?;
                found.insert(0, (from, end));
                Some((last, found))
            })
        }
    }
}

/// The lines of a text, one by one and then several as one, each with its clause and its numbers there.
struct Lines<'a>(Vec<(&'a str, RangeInclusive<usize>, String)>);

impl<'a> Lines<'a> {
    /// No wording goes on over more lines than this.
    const MOST: usize = 12;

    fn of(spec: &'a Spec) -> Lines<'a> {
        let mut out = Vec::new();
        for count in 1..=Self::MOST {
            for clause in spec.all() {
                let is_own =
                    |i: usize| !clause.children.iter().any(|c: &Clause| (c.start..c.end).contains(&i));
                let number = |i: usize| line_of(spec, clause, i);
                for i in clause.start..clause.end.saturating_sub(count - 1) {
                    let Some((first, last)) = number(i).zip(number(i + count - 1)) else { continue };
                    if (i..i + count).all(is_own) {
                        let words = spec.lines[i..i + count].iter().map(|line| line.trim());
                        let words = words.collect::<Vec<_>>().join(" ");
                        out.push((clause.id.as_str(), first..=last, words));
                    }
                }
            }
        }
        Lines(out)
    }

    /// A wording that only stands at the beginning of a sentence.
    fn find_capital(&self, template: &str) -> Option<Place> {
        let first = template.chars().next().filter(|c| c.is_ascii_lowercase())?;
        let mut place = self.find(&phrase::capitalize(template))?;
        let start = *place.characters.start();
        place.instead.insert(0, (first.to_string(), start..=start));
        Some(place)
    }

    fn find(&self, template: &str) -> Option<Place> {
        let mut pieces = pieces(template);
        // Nothing says where a wording begins that begins with any words: a word before the first ones that stand there.
        let begins = matches!(pieces.first(), Some(Piece::Any(_))).then(|| pieces.remove(0));
        for (clause, lines, line) in &self.0 {
            let mut starts = line.char_indices().map(|(at, _)| at);
            let found = starts.find_map(|start| {
                let (end, mut found) = stand(&pieces, line, start)?;
                match &begins {
                    None => Some((start, end, found)),
                    Some(_) => {
                        let first = line[..start].rfind(' ').map_or(0, |space| space + 1);
                        found.insert(0, (first, start));
                        (first < start).then_some((first, end, found))
                    }
                }
            });
            let Some((start, end, found)) = found else { continue };
            let count = |byte: usize| line[..byte].chars().count();
            let of = |from: usize, to: usize| count(from) + 1..=count(to);
            let any = begins.iter().chain(&pieces).filter_map(|piece| match piece {
                Piece::Any(what) => Some(what.to_string()),
                Piece::Words(_) => None,
            });
            return Some(Place {
                clause: clause.to_string(),
                lines: lines.clone(),
                characters: of(start, end),
                instead: any.zip(found.iter().map(|(from, to)| of(*from, *to))).collect(),
                number: number_of(&line[start..end]),
            });
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
<emu-clause id=\"sec-a\">
  <h1>A</h1>
  <p>Something else.</p>
  <emu-clause id=\"sec-b\">
    <h1>B</h1>
    <emu-alg>
      1. Let _r1_ be the hat of _x_, and an umbrella.
      1. Assert: Either _x_ is dry, or
        _y_ is.
    </emu-alg>
  </emu-clause>
</emu-clause>
";

    fn spec() -> Spec {
        Spec::parse(TEXT).expect("it has clauses")
    }

    /// The words of a phrasebook in every section that has some, and other lines that stay as they are.
    const WORDS: &str = "\
# A comment.
[claims]
Something else.

[asides]
\" _y_ is.\"

[typenames]
hat = String
umbrella = \"a\" | \"b\"
rain | the hat | - | String

[single]
$a - @msPerDay
  the hat of $a, and a(n) $b:title
  either $x is dry, or $y is {either}
#floor($q)
  Let _$x_ be the hat

[captions]
fields Hat | the hat

[operations]
clause sec-b

  operation Two(): integer
    return 2
";

    /// spec 010 FR10: a phrasebook can have words by their place in a text, and with what stands there it has the words themselves. Nothing of
    /// the text is in it, and what has none of its words is as it was.
    #[test]
    fn words_are_named_by_their_place() {
        let by_place = places(WORDS, &spec()).expect("the text has them");
        let expected = "\
# A comment.
[claims]
@sec-a:3.4-18 #NUMBER

[asides]
\"@sec-b:5-6.33-40 #NUMBER\"

[typenames]
hat = String
umbrella = \"a\" | \"b\"
rain | @sec-b:4.16-22 #NUMBER | - | String

[single]
$a - @msPerDay
  @sec-b:4.16-46 $a=27-29 a(n)=36-37 $b:title=39-46 #NUMBER
  @sec-b:5-6.12-39 e=12 $x=19-21 $y=34-36 #NUMBER {either}
#floor($q)
  @sec-b:4.4-22 $x=9-10 #NUMBER

[captions]
fields Hat | @sec-b:4.16-22 #NUMBER

[operations]
clause sec-b

  operation Two(): integer
    return 2
";
        let mut shown = String::new();
        for (i, part) in by_place.split(" #").enumerate() {
            let len = part.bytes().take_while(u8::is_ascii_hexdigit).count();
            let is_number = i > 0 && len == 16;
            shown += if i > 0 { " #" } else { "" };
            shown += if is_number { "NUMBER" } else { "" };
            shown += if is_number { &part[len..] } else { part };
        }
        assert_eq!(shown, expected);
        assert_eq!(words(&by_place, &spec()).expect("it has them there"), WORDS);
    }

    /// spec 010 FR10, spec 003 FR7: in another version of the text, a meaning is not read into other words.
    #[test]
    fn other_words_at_a_place_are_refused() {
        let by_place = places("[claims]\nSomething else.\n", &spec()).expect("the text has it");
        let of = |text: &str| {
            let spec = Spec::parse(text).expect("it has clauses");
            words(&by_place, &spec).map_err(|e| format!("{e:#}"))
        };
        assert!(of(TEXT).is_ok());
        let error = of(&TEXT.replace("Something else.", "Something odd.. ")).unwrap_err();
        assert!(
            error.contains("line 2: @sec-a:3.4-18") && error.contains("the words there have the number"),
            "{error}"
        );
        let error = of(&TEXT.replace("Something else.", "Some")).unwrap_err();
        assert!(error.contains("no characters 4 to 18"), "{error}");
        let error = of(&TEXT.replace("sec-a", "sec-c")).unwrap_err();
        assert!(error.contains("the text has no sec-a"), "{error}");
        let error = places("[claims]\nSomething new.\n", &spec()).unwrap_err().to_string();
        assert_eq!(error, "line 2: the text has no `Something new.`");
    }

    /// spec 010 FR10: an `@` that no place follows is a constant or a constructor of the notation.
    #[test]
    fn a_constant_is_no_place() {
        for text in
            ["@msPerDay\n", "@child($n, 1)\n", "a @sec-a:3 b\n", "@sec-a:3.4-18\n", "@sec-a:3.4-18 $a = $b\n"]
        {
            assert_eq!(words(text, &spec()).expect("it stays"), text);
        }
    }

    /// spec 010 FR10: the lines of a clause are counted in the file that its opening tag is in. What is imported in the middle of one has no
    /// place there, and a clause that begins in the imported file has its own lines.
    #[test]
    fn the_lines_of_an_imported_file_are_its_own() {
        let text = "\n\n\n\n<emu-clause id=\"sec-a\">\n<p>First.</p>\n<emu-import href=\"b.html\"></emu-import>\n<p>Last.</p>\n</emu-clause>";
        let import = |_: &str| {
            Ok("<p>Second.</p>\n<emu-clause id=\"sec-b\">\n<p>Third.</p>\n</emu-clause>".to_string())
        };
        let spec = Spec::cut(text, &import, crate::spec::Changes::None).expect("it has clauses");
        let of = |words: &str| places(&format!("[claims]\n{words}\n"), &spec).map_err(|e| e.to_string());
        for (said, place) in
            [("First.", "@sec-a:2.4-9 "), ("Last.", "@sec-a:4.4-8 "), ("Third.", "@sec-b:2.4-9 ")]
        {
            let by_place = of(said).expect("it has a place");
            assert!(by_place.contains(place), "{by_place}");
            assert_eq!(words(&by_place, &spec).expect("they are there"), format!("[claims]\n{said}\n"));
        }
        assert_eq!(of("Second."), Err("line 2: the text has no `Second.`".to_string()));
    }
}
