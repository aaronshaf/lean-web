//! What a passage of a text says that binds: what must, should or may be. And which of it is quoted somewhere.

use std::ops::Range;

use crate::citations::{Citation, citations};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Binding {
    Must,
    Should,
    /// Only in capitals: `may` is an ordinary word.
    May,
}

impl Binding {
    /// What a unit waits for while such a sentence of it is neither quoted nor an open point.
    pub fn waits(self) -> &'static str {
        match self {
            Binding::Must => "a sentence that says what must be",
            Binding::Should => "a sentence that says what should be",
            Binding::May => "a sentence that says what may be",
        }
    }
}

/// What a paragraph is made of. It says which words bind in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Prose,
    /// A table, a figure, or a notation with its comments: `-- the version must be v2`. `OPTIONAL` is one of ASN.1's words.
    Notation,
    /// Code that shows how to do something, with its comments. Only capitals bind.
    Code,
}

/// A passage: paragraphs, and what is no prose between them.
#[derive(Clone, Debug, Default)]
pub struct Passage {
    /// Everything, in one line for each paragraph.
    text: String,
    words: Vec<Word>,
    /// The words that bind, by their numbers.
    bindings: Vec<(usize, Binding)>,
    /// Whether the text says that such words bind only in capitals, as RFC 8174 has it.
    only_capitals: bool,
}

#[derive(Clone, Debug)]
struct Word {
    /// Letters and digits, in small letters.
    text: String,
    place: Range<usize>,
}

/// The words of a text, without what is between them, so that a hyphen at the end of a line or another kind of quotation
/// mark makes no difference.
fn words(text: &str, start: usize) -> Vec<Word> {
    let mut words: Vec<Word> = Vec::new();
    let mut open: Option<usize> = None;
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        match (c.is_alphanumeric(), open) {
            (true, None) => open = Some(i),
            (false, Some(from)) => {
                words.push(Word { text: text[from..i].to_lowercase(), place: start + from..start + i });
                open = None;
            }
            _ => {}
        }
    }
    words
}

/// Marks around a word that is mentioned and not used: `"MUST"`.
const QUOTES: [char; 6] = ['"', '“', '”', '\'', '’', '‘'];

impl Passage {
    /// A passage of a text that says that words bind "when, and only when, they appear in all capitals".
    pub fn of_capitals() -> Passage {
        Passage { only_capitals: true, ..Passage::default() }
    }

    pub fn push(&mut self, paragraph: &str, form: Form) {
        let start = self.text.len();
        let line = paragraph.split_whitespace().collect::<Vec<_>>().join(" ");
        self.text += &line;
        self.text.push('\n');
        let first = self.words.len();
        self.words.extend(words(&line, start));
        for i in first..self.words.len() {
            if let Some(binding) = self.binding(first, i, form)
                && !self.is_mentioned(i)
            {
                self.bindings.push((i, binding));
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    fn written(&self, i: usize) -> &str {
        &self.text[self.words[i].place.clone()]
    }

    /// What the word number `i` says, in the paragraph that begins with the word `first`.
    fn binding(&self, first: usize, i: usize, form: Form) -> Option<Binding> {
        let word = self.written(i);
        let word_before = |n: usize| (i >= first + n).then(|| self.written(i - n));
        let is_said = || {
            // `is required`, `are not required`, `be always required`. ASN.1 has `ARE required`.
            const BE: [&str; 7] = ["is", "are", "be", "was", "were", "been", "being"];
            [1, 2].iter().any(|n| word_before(*n).is_some_and(|word| BE.contains(&word)))
        };
        match word {
            "MUST" | "SHALL" | "REQUIRED" => Some(Binding::Must),
            "SHOULD" | "RECOMMENDED" | "OUGHT" => Some(Binding::Should),
            "MAY" => Some(Binding::May),
            "OPTIONAL" if form == Form::Prose => Some(Binding::May),
            _ if form == Form::Code || self.only_capitals => None,
            "must" | "Must" | "shall" | "Shall" | "forbidden" | "prohibited" | "disallowed" => {
                Some(Binding::Must)
            }
            "allowed" | "permitted" if word_before(1) == Some("not") => Some(Binding::Must),
            "allowed" | "permitted" if word_before(1) == Some("be") && word_before(2) == Some("not") => {
                Some(Binding::Must)
            }
            "required" if is_said() => Some(Binding::Must),
            "should" | "Should" | "ought" => Some(Binding::Should),
            // `We recommend that …`, and not `it is not for this document to recommend one`.
            "recommend" | "recommends" if word_before(1) != Some("to") => Some(Binding::Should),
            "recommended" | "encouraged" | "discouraged" | "advised" if is_said() => Some(Binding::Should),
            _ => None,
        }
    }

    /// Whether a word is mentioned and not used: in quotation marks, or in the sentence that says how such words are to be
    /// read, "The key words "MUST", …".
    fn is_mentioned(&self, i: usize) -> bool {
        let place = &self.words[i].place;
        let before = self.text[..place.start].chars().next_back();
        let after = self.text[place.end..].chars().next();
        if [before, after].iter().any(|c| c.is_some_and(|c| QUOTES.contains(&c))) {
            return true;
        }
        let sentence = self.sentence(i).to_lowercase();
        sentence.contains("key word") && sentence.contains("interpreted")
    }

    /// The sentence with the word number `i`.
    fn sentence(&self, i: usize) -> &str {
        &self.text[self.sentence_at(self.words[i].place.start)]
    }

    /// Where the sentence is that has this place.
    pub fn sentence_at(&self, at: usize) -> Range<usize> {
        let from = self.text[..at].rfind('\n').map_or(0, |n| n + 1);
        let to = self.text[at..].find('\n').map_or(self.text.len(), |n| at + n);
        let line = &self.text[from..to];
        let ends = sentence_ends(line);
        let start = ends.iter().copied().filter(|end| from + end <= at).max().unwrap_or(0);
        let end = ends.iter().copied().find(|end| from + end > at).unwrap_or(line.len());
        let own = &line[start..end];
        let start = from + start + (own.len() - own.trim_start().len());
        start..start + own.trim().len()
    }

    /// Every sentence that binds, with all that it says.
    pub fn sentences(&self) -> Vec<(Binding, &str)> {
        self.open(&vec![false; self.words.len()])
    }

    /// The sentences of which a word that binds is in none of the quotations.
    pub fn not_quoted(&self, quotations: &[Quotation]) -> Vec<(Binding, &str)> {
        if self.bindings.is_empty() {
            return Vec::new();
        }
        self.open(&self.quoted(quotations))
    }

    /// The sentences of which something is in none of the quotations and in none of these parts of the text: everything that nobody accounts
    /// for, whether it binds or not. A quotation has every sign as the text has it: `>=` is not `>`.
    pub fn not_said(&self, quotations: &[&Quotation], said: &[Range<usize>]) -> Vec<&str> {
        let places = self.places_not_said(quotations, said);
        let mut found: Vec<&str> = places.into_iter().map(|place| &self.text[place]).collect();
        found.dedup();
        found
    }

    /// Where these sentences are, also of those with the same words.
    pub fn places_not_said(&self, quotations: &[&Quotation], said: &[Range<usize>]) -> Vec<Range<usize>> {
        let mut found: Vec<Range<usize>> = Vec::new();
        for (token, is_quoted) in self.tokens_quoted(quotations) {
            if !is_quoted && token.says_something(&self.text) && !said.iter().any(|part| token.is_in(part)) {
                let place = self.sentence_at(token.place.start);
                if found.last() != Some(&place) {
                    found.push(place);
                }
            }
        }
        found
    }

    /// Where the words and signs are that are in the quotations.
    pub fn places_quoted(&self, quotations: &[&Quotation]) -> Vec<Range<usize>> {
        let all = self.tokens_quoted(quotations).into_iter().filter(|(_, is_quoted)| *is_quoted);
        all.map(|(token, _)| token.place).collect()
    }

    /// Whether a part of the text is in the quotations and in these other parts of it, all of it.
    pub fn is_said(&self, quotations: &[&Quotation], said: &[Range<usize>], part: &Range<usize>) -> bool {
        let own = self.tokens_quoted(quotations).into_iter().filter(|(token, _)| token.is_in(part));
        let mut own = own.filter(|(token, _)| token.says_something(&self.text));
        own.all(|(token, is_quoted)| is_quoted || said.iter().any(|of| token.is_in(of)))
    }

    /// Whether the text has a quotation, word for word and sign for sign, but for what `…` leaves out and for words with brackets, `[a]s`,
    /// which are not the text's. What is around these stands in the text in the same order, one part behind the other.
    pub fn has(&self, quotation: &str) -> bool {
        let line = line_of(&self.text);
        // `[…]` is another way to write `…`.
        let whole = quotation.replace("[…]", "…").replace("[...]", "…");
        // The ways to read it, by what can also be the text's own: brackets and three points.
        let with_points: Vec<&str> = whole.split('…').collect();
        let with_brackets: Vec<&str> = with_points.iter().flat_map(|part| part.split("...")).collect();
        let without: Vec<String> = with_brackets.iter().flat_map(|part| without_brackets(part)).collect();
        let brackets_only: Vec<String> = with_points.iter().flat_map(|part| without_brackets(part)).collect();
        let of = |parts: &[&str]| parts.iter().map(|part| part.to_string()).collect::<Vec<_>>();
        [vec![quotation.to_string()], of(&with_points), of(&with_brackets), brackets_only, without]
            .iter()
            .any(|parts| has_in_order(&line, parts))
    }

    /// The words and signs, and whether they are in one of the quotations.
    fn tokens_quoted(&self, quotations: &[&Quotation]) -> Vec<(Token, bool)> {
        let tokens = tokens(&self.text);
        let line = line_of(&self.text);
        let mut starts = Vec::new();
        let mut at = 0;
        for token in &tokens {
            starts.push(at);
            at += token.place.len() + 1;
        }
        let mut is_quoted = vec![false; tokens.len()];
        for piece in quotations.iter().flat_map(|quotation| &quotation.exact) {
            let places: Vec<usize> = line.match_indices(piece.as_str()).map(|(at, _)| at).collect();
            if count_words(piece) < LONG && places.len() > 1 {
                continue;
            }
            for at in places {
                let first = starts.partition_point(|start| *start < at);
                let end = starts.partition_point(|start| *start < at + piece.len() - 1);
                is_quoted[first..end].fill(true);
            }
        }
        tokens.into_iter().zip(is_quoted).collect()
    }

    /// Which words are in one of the quotations.
    fn quoted(&self, quotations: &[Quotation]) -> Vec<bool> {
        let mut is_quoted = vec![false; self.words.len()];
        let line: String = self.words.iter().map(|word| format!(" {}", word.text)).collect::<String>() + " ";
        // Where each word starts in that line.
        let starts: Vec<usize> = self
            .words
            .iter()
            .scan(0, |at, word| {
                let start = *at;
                *at += word.text.len() + 1;
                Some(start)
            })
            .collect();
        for quotation in quotations {
            for piece in &quotation.pieces {
                let places: Vec<usize> = line.match_indices(piece.as_str()).map(|(at, _)| at).collect();
                // Few words say which sentence they are from only where they are nowhere else.
                if piece.split_whitespace().count() < LONG && places.len() > 1 {
                    continue;
                }
                for at in places {
                    let first = starts.partition_point(|start| *start < at);
                    let end = starts.partition_point(|start| *start < at + piece.len() - 1);
                    is_quoted[first..end].fill(true);
                }
            }
        }
        is_quoted
    }

    fn open(&self, is_quoted: &[bool]) -> Vec<(Binding, &str)> {
        let mut found: Vec<(Binding, &str)> = Vec::new();
        for (i, binding) in self.bindings.iter().filter(|(i, _)| !is_quoted[*i]) {
            let sentence = self.sentence(*i);
            if !found.contains(&(*binding, sentence)) {
                found.push((*binding, sentence));
            }
        }
        found
    }
}

/// So many words of a quotation are from every place where they stand.
const LONG: usize = 8;

/// How many words a quotation has at least, for one or two are in every text.
const LEAST: usize = 3;

/// The fewest words of a quotation that say anything.
const SHORT: usize = 4;

/// What stands between quotation marks: its pieces, for `…` leaves something out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quotation {
    /// The words of each, as `Passage::not_quoted` looks for them.
    pieces: Vec<String>,
    /// The words and signs of each, as `Passage::not_said` looks for them.
    exact: Vec<String>,
    /// The places that are named right behind it, `"…" (§2.1)`, or behind several in a row.
    places: Vec<Citation>,
}

impl Quotation {
    /// Whether it can be from a section of a text, by the places that it names. One that names none can be from everywhere.
    pub fn is_from(&self, text: &str, section: &str) -> bool {
        let is_it = |place: &Citation| {
            place.text == text && place.section.as_deref().is_none_or(|own| own == section)
        };
        self.places.is_empty() || self.places.iter().any(is_it)
    }
}

/// A word, or a sign.
struct Token {
    place: Range<usize>,
}

impl Token {
    fn is_in(&self, part: &Range<usize>) -> bool {
        part.start <= self.place.start && self.place.end <= part.end
    }

    /// Whether it is a word or a sign of a formula, and not one that only ends or divides a sentence.
    fn says_something(&self, text: &str) -> bool {
        let is_apart = || text[..self.place.start].ends_with(' ') && text[self.place.end..].starts_with(' ');
        match &text[self.place.clone()] {
            "=" | "<" | ">" | "+" | "*" | "/" | "&" | "|" | "^" | "%" | "~" => true,
            "-" => is_apart(),
            own => own.starts_with(char::is_alphanumeric),
        }
    }
}

/// The words and signs of a text, whatever is between them. The mark of an item, a star behind `:`, `;` or `.`, is none.
fn tokens(text: &str) -> Vec<Token> {
    let mut found: Vec<Token> = Vec::new();
    let mut is_word = false;
    for (at, c) in text.char_indices() {
        if c.is_alphanumeric()
            && is_word
            && let Some(last) = found.last_mut()
        {
            last.place.end = at + c.len_utf8();
        } else if !c.is_whitespace() {
            let is_behind = found.last().is_none_or(|last| {
                text[last.place.end..at].contains('\n')
                    || matches!(&text[last.place.clone()], ":" | ";" | ".")
            });
            if c != '*' || !is_behind {
                found.push(Token { place: at..at + c.len_utf8() });
            }
        }
        is_word = c.is_alphanumeric();
    }
    found
}

/// The words and signs of a text with one space around each.
fn line_of(text: &str) -> String {
    let all = tokens(text).into_iter().map(|token| format!(" {}", &text[token.place]));
    all.collect::<String>() + " "
}

/// The parts of a quotation around its words with brackets.
fn without_brackets(part: &str) -> Vec<String> {
    let mut pieces = vec![String::new()];
    let mut is_inside = false;
    for word in part.split_whitespace() {
        if word.contains('[') || is_inside {
            is_inside = !word.contains(']');
            pieces.push(String::new());
        } else if let Some(piece) = pieces.last_mut() {
            *piece += &format!("{word} ");
        }
    }
    pieces
}

/// Whether a line of words and signs has these parts one behind the other, and whether they say enough to be from there.
fn has_in_order(line: &str, parts: &[String]) -> bool {
    let mut from = 0;
    let mut words = 0;
    for part in parts.iter().map(|part| line_of(part)).filter(|part| !part.trim().is_empty()) {
        // The space behind a part is also the one before the next.
        let Some(at) = line[from..].find(&part) else { return false };
        from += at + part.len() - 1;
        words += count_words(&part);
    }
    words >= LEAST
}

fn count_words(piece: &str) -> usize {
    piece.split_whitespace().filter(|token| token.starts_with(char::is_alphanumeric)).count()
}

/// Where the quotation marks of a comment are.
fn marks(comment: &str) -> Vec<usize> {
    comment.char_indices().filter(|(_, c)| matches!(c, '"' | '“' | '”')).map(|(i, _)| i).collect()
}

/// The quotations of a comment, each from its first mark to its last one, with the places in the parenthesis right behind it: `"…" (§2.1)`.
/// Several in a row can have one for all of them, `"…", "…" and "…" (§2.1)`. `of` is the text of a section that comes without one.
fn with_places(comment: &str, of: Option<&str>) -> Vec<(Range<usize>, Vec<Citation>)> {
    // A mark opens a quotation at the beginning of a word, also inside of another one.
    let mut found: Vec<Range<usize>> = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for at in marks(comment) {
        let before = comment[..at].chars().next_back();
        if before.is_none_or(|c| c.is_whitespace() || matches!(c, '(' | '[')) {
            start = if depth == 0 { at } else { start };
            depth += 1;
        } else if depth > 0 {
            depth -= 1;
            if depth == 0 {
                found.push(start..at + comment[at..].chars().next().map_or(0, char::len_utf8));
            }
        }
    }
    let mut all: Vec<(Range<usize>, Vec<Citation>)> = Vec::new();
    for (n, own) in found.iter().enumerate().rev() {
        let rest = comment[own.end..].trim_start_matches(|c: char| c.is_whitespace() || ",;:".contains(c));
        let rest = ["and", "or"].iter().find_map(|word| rest.strip_prefix(word)).unwrap_or(rest).trim_start();
        let at = comment.len() - rest.len();
        let places = match rest.strip_prefix('(').and_then(|inside| inside.find(')')) {
            Some(length) => {
                let before = citations(&comment[..at], of).places.len();
                citations(&comment[..at + length + 2], of).places.split_off(before)
            }
            // The next one of a row.
            None if found.get(n + 1).is_some_and(|next| next.start == at) => {
                all.last().map_or_else(Vec::new, |(_, places)| places.clone())
            }
            None => vec![],
        };
        all.push((own.clone(), places));
    }
    all
}

/// The quotations of a comment that name a place right behind them, each without its marks.
pub fn placed(comment: &str, of: Option<&str>) -> Vec<(String, Vec<Citation>)> {
    let all = with_places(comment, of).into_iter().rev().filter(|(_, places)| !places.is_empty());
    let inside = |own: Range<usize>| {
        let text = comment[own].split_whitespace().collect::<Vec<_>>().join(" ");
        let mut inside = text.chars();
        let _marks = (inside.next(), inside.next_back());
        inside.as_str().to_string()
    };
    all.map(|(own, places)| (inside(own), places)).collect()
}

/// What a comment quotes. A quotation can have marks inside of it, so that each two marks may be its ends; one that is no
/// quotation has words that no text has. `of` is the text of a section that comes without one.
pub fn quotations(comment: &str, of: Option<&str>) -> Vec<Quotation> {
    let marks = marks(comment);
    let places = with_places(comment, of);
    let mut found = Vec::new();
    for (n, from) in marks.iter().enumerate() {
        // Between marks that are far apart there is more than one quotation.
        for to in marks[n + 1..].iter().take(8) {
            let inside = &comment[*from..*to];
            let pieces: Vec<String> = inside
                .split('…')
                .flat_map(|piece| piece.split("..."))
                .map(|piece| words(piece, 0).iter().map(|word| format!(" {}", word.text)).collect::<String>())
                .filter(|piece| piece.split_whitespace().count() >= SHORT)
                .map(|piece| piece + " ")
                .collect();
            // With its signs a quotation can have the points of the text itself: `CMODE[0], ..., CMODE[NBLTYPESL - 1]`. And of several
            // sentences, another text can have one.
            let whole = inside.trim_start_matches(['"', '“', '”']);
            let parts = [whole].into_iter().chain(whole.split('…').flat_map(|piece| piece.split("...")));
            let mut exact: Vec<String> = parts
                .flat_map(|part| [part].into_iter().chain(sentences_of(part)))
                .map(line_of)
                .filter(|piece| count_words(piece) >= SHORT)
                .collect();
            exact.sort_unstable();
            exact.dedup();
            if !pieces.is_empty() || !exact.is_empty() {
                let own = places.iter().find(|(place, _)| place.start <= *from && *to < place.end);
                let places = own.map_or_else(Vec::new, |(_, places)| places.clone());
                found.push(Quotation { pieces, exact, places });
            }
        }
    }
    found
}

/// The sentences of a quotation.
fn sentences_of(part: &str) -> Vec<&str> {
    let mut ends = sentence_ends(part);
    ends.push(part.len());
    let starts = [0].into_iter().chain(ends.clone());
    starts.zip(ends).map(|(start, end)| part[start..end].trim()).collect()
}

/// Words with a full stop that ends no sentence.
const ABBREVIATIONS: [&str; 24] = [
    "e.g", "i.e", "etc", "cf", "vs", "sec", "sect", "fig", "al", "no", "nos", "inc", "dr", "mr", "mrs", "st",
    "approx", "resp", "eq", "pp", "vol", "ed", "eds", "viz",
];

/// Where the sentences of a paragraph end.
fn sentence_ends(line: &str) -> Vec<usize> {
    let mut ends = Vec::new();
    for (at, c) in line.char_indices().filter(|(_, c)| matches!(c, '.' | '?' | '!')) {
        let rest = &line[at + 1..];
        let closing = rest.len() - rest.trim_start_matches(['"', '”', ')', '\'', '’', ']']).len();
        let after = &rest[closing..];
        let Some(next) = after.strip_prefix(' ').and_then(|after| after.chars().next()) else { continue };
        if next.is_lowercase() {
            continue;
        }
        let word = line[..at].rsplit([' ', '(', '"', '“', '[']).next().unwrap_or_default().to_lowercase();
        // `e.g.`, and the letter of a name, `J. Doe`.
        let is_short = ABBREVIATIONS.contains(&word.as_str())
            || word.chars().count() == 1 && word.chars().all(char::is_alphabetic) && next.is_uppercase();
        if c != '.' || !is_short {
            ends.push(at + 1 + closing);
        }
    }
    ends
}

#[cfg(test)]
mod tests {
    use super::*;

    fn passage(paragraph: &str) -> Passage {
        let mut passage = Passage::default();
        passage.push(paragraph, Form::Prose);
        passage
    }

    fn bindings(paragraph: &str) -> Vec<Binding> {
        passage(paragraph).sentences().into_iter().map(|(binding, _)| binding).collect()
    }

    /// spec 004 FR25: which sentences say what must, should or may be.
    #[test]
    fn sentences_that_bind() {
        use Binding::{May, Must, Should};
        for (sentence, expected) in [
            ("The label MUST be empty.", vec![Must]),
            ("The salt shall have 16 bytes.", vec![Must]),
            ("Salt values are REQUIRED.", vec![Must]),
            ("A seed is always required.", vec![Must]),
            ("The seed is not allowed to repeat, and must not be sent.", vec![Must]),
            ("Two keys may not be\n   permitted; it is forbidden.", vec![Must]),
            ("The bytes required to hold the modulus follow.", vec![]),
            ("Senders SHOULD pad.", vec![Should]),
            ("A longer key is not recommended.", vec![Should]),
            ("We recommend 16 bytes.", vec![Should]),
            ("Clients are strongly encouraged to check it.", vec![Should]),
            ("It is not for this document to recommend one of the recommended curves.", vec![]),
            ("Receivers MAY ignore it, and may do so twice.", vec![May]),
            ("The field is OPTIONAL but MUST be zero.", vec![May, Must]),
            ("The word \"MUST\" is a word.", vec![]),
            (
                "The key words \"MUST\", \"MAY\" and \"SHOULD\" in this document are to be interpreted as in BCP 14, and MUST be.",
                vec![],
            ),
            ("Keys can be of any length.", vec![]),
        ] {
            assert_eq!(bindings(sentence), expected, "{sentence}");
        }
        // Notations have their own words, and comments that bind; in code only capitals do.
        let of = |paragraph: &str, form: Form| {
            let mut passage = Passage::default();
            passage.push(paragraph, form);
            passage.sentences().into_iter().map(|(binding, _)| binding).collect::<Vec<_>>()
        };
        let comment = "parameters ANY DEFINED BY algorithm OPTIONAL -- must be NULL";
        assert_eq!((of(comment, Form::Notation), of(comment, Form::Code)), (vec![Must], vec![]));
        assert_eq!(of("PARAMS TYPE NULL ARE required", Form::Notation), []);
        assert_eq!(of("nonce | MUST be 12 bytes", Form::Code), [Must]);
        // A text can say that only capitals bind.
        let mut capitals = Passage::of_capitals();
        capitals.push("Keys must be secret, and MUST be long. Nonces should be new.", Form::Prose);
        assert_eq!(capitals.sentences(), [(Must, "Keys must be secret, and MUST be long.")]);
    }

    /// spec 004 FR25: a sentence ends at its full stop, and not at that of an abbreviation, a number or a section.
    #[test]
    fn sentences_end() {
        let text = "See e.g. Section 5.1.7. A key MUST have 2.5 parts (cf. J. Doe et al. and Sec. 3). It is\n   short.";
        let passage = passage(text);
        let found = passage.sentences();
        assert_eq!(found, [(Binding::Must, "A key MUST have 2.5 parts (cf. J. Doe et al. and Sec. 3).")]);
        assert_eq!(passage.text().lines().count(), 1);
    }

    /// spec 004 FR25: what is quoted of a sentence accounts for the words that bind in it, and for no others.
    #[test]
    fn quotations_account_for_sentences() {
        let text = "The nonce MUST be 12 octets long, and it MUST NOT be used again. The tag MUST be checked. A tag MUST be \
            checked in constant time.";
        let passage = passage(text);
        let left = |comment: &str| {
            passage
                .not_quoted(&quotations(comment, None))
                .into_iter()
                .map(|(_, sentence)| sentence)
                .collect::<Vec<_>>()
        };
        let [first, second, third] = [
            "The nonce MUST be 12 octets long, and it MUST NOT be used again.",
            "The tag MUST be checked.",
            "A tag MUST be checked in constant time.",
        ];
        assert_eq!(left("nothing"), [first, second, third]);
        // One of the two words of the first is quoted only.
        assert_eq!(left("\"The nonce MUST be 12 octets long\""), [first, second, third]);
        assert_eq!(
            left("“The nonce must be 12 octets\n   long, and it must not be used again”"),
            [second, third]
        );
        assert_eq!(left("\"The nonce MUST be 12 … it MUST NOT be used again\""), [second, third]);
        // Few words that stand in two places say nothing, and so do three words.
        assert_eq!(left("\"tag MUST be checked\", \"the nonce MUST\""), [first, second, third]);
        assert_eq!(left("\"The tag MUST be checked\""), [first, third]);
        // Marks inside of marks.
        assert_eq!(left("\"a \"tag\" is x\", \"A tag MUST be checked in constant time\""), [first, second]);
        assert_eq!(left("The tag MUST be checked."), [first, second, third]);
    }

    /// spec 003 FR8: a sentence is said when each of its words and signs is quoted, or in a part of the text that is accounted for. Only the
    /// sign at its end may be missing.
    #[test]
    fn quotations_have_every_sign() {
        let text = "If the length >= 4, then x = (a << 2) + 1. The tag is empty. The key is long, and secret. The key is long.";
        let passage = passage(text);
        let left = |comment: &str, said: &[Range<usize>]| -> Vec<String> {
            let quoted = quotations(comment, None);
            let quoted: Vec<&Quotation> = quoted.iter().collect();
            passage.not_said(&quoted, said).into_iter().map(str::to_string).collect()
        };
        let [first, second, third, fourth] = [
            "If the length >= 4, then x = (a << 2) + 1.",
            "The tag is empty.",
            "The key is long, and secret.",
            "The key is long.",
        ];
        assert_eq!(left("nothing", &[]), [first, second, third, fourth]);
        assert_eq!(left("\"If the length >= 4, then x = (a << 2) + 1\"", &[]), [second, third, fourth]);
        // Another sign, another word, a word in capitals, and no comma.
        for wrong in [
            "If the length > 4, then x = (a << 2) + 1.",
            "If the length >= 4, then x = (a >> 2) + 1.",
            "If the length >= 4, then x = a << 2 + 1.",
            "If the length >= 5, then x = (a << 2) + 1.",
            "If the Length >= 4, then x = (a << 2) + 1.",
            "If the length >= 4 then x = (a << 2) + 1.",
        ] {
            assert_eq!(left(&format!("\"{wrong}\""), &[]).len(), 4, "{wrong}");
        }
        // Each sentence of a quotation counts, also where the text does not have all of them in a row.
        assert_eq!(
            left("\"The tag is empty. If the length >= 4, then x = (a << 2) + 1.\"", &[]),
            [third, fourth]
        );
        assert_eq!(left("\"The tag is … then x = (a << 2) + 1\"", &[]), [first, second, third, fourth]);
        // Four words that stand in two places are from neither.
        assert_eq!(left("\"The key is long\"", &[]), [first, second, third, fourth]);
        assert_eq!(left("\"The key is long, and secret\"", &[]), [first, second, fourth]);
        // A part that is accounted for in another way.
        let place = text.find("The tag").unwrap();
        let part = place..place + "The tag is empty.".len();
        assert_eq!(left("nothing", std::slice::from_ref(&part)), [first, third, fourth]);
        let most = part.start..part.end - 3;
        assert_eq!(left("nothing", std::slice::from_ref(&most)), [first, second, third, fourth]);
        let is_quoted = |comment: &str| {
            passage.is_said(&quotations(comment, None).iter().collect::<Vec<_>>(), &[], &part)
        };
        assert!(is_quoted("\"The tag is empty\"") && !is_quoted("\"The tag is\""));
        assert!(
            passage.is_said(&[], std::slice::from_ref(&part), &part) && !passage.is_said(&[], &[], &part)
        );
    }

    /// spec 003 FR8: a quotation is from the place that is named right behind it, or behind the last one of a row, and one that names none can
    /// be from everywhere.
    #[test]
    fn quotations_have_their_places() {
        let is_from = |comment: &str, words: &str, places: &[(&str, &str)]| {
            let all = quotations(comment, Some("rfc1951"));
            let mut own = all.iter().filter(|one| one.exact.iter().any(|exact| exact.trim() == words));
            let own = own.next().unwrap_or_else(|| panic!("nothing quotes `{words}`"));
            places.iter().map(|(text, section)| own.is_from(text, section)).collect::<Vec<_>>()
        };
        let places = [("rfc1951", "2"), ("rfc1951", "2.1"), ("rfc1950", "2.1"), ("rfc1951", "3")];
        let comment = "\"The first of four words\", \"the \"second\" of four words\" and \"the third of four words\" (§2.1). \"The \
                       fourth of four words\" is alone, \"the fifth of four words\"\n(RFC 1950 §2.1), \"the sixth of four words\" (a \
                       remark), “the last of four words” (§2 and §3)";
        for (words, expected) in [
            ("The first of four words", [false, true, false, false]),
            ("the \" second \" of four words", [false, true, false, false]),
            ("the third of four words", [false, true, false, false]),
            ("The fourth of four words", [true; 4]),
            ("the fifth of four words", [false, false, true, false]),
            ("the sixth of four words", [true; 4]),
            // Without a text it is the one named last.
            ("the last of four words", [false; 4]),
        ] {
            assert_eq!(is_from(comment, words, &places), expected, "{words}");
        }
        let shown: Vec<String> = placed(comment, None).into_iter().map(|(quotation, _)| quotation).collect();
        assert_eq!(shown[..2], ["the fifth of four words", "the last of four words"]);
        assert_eq!(placed(comment, Some("rfc1951")).len(), 5);
        let comment = "\"The last of four words\" (§2 and §3), \"all of these four words\" (RFC 1951)";
        assert_eq!(is_from(comment, "The last of four words", &places), [true, false, false, true]);
        assert_eq!(is_from(comment, "all of these four words", &places), [true, true, false, true]);
    }

    /// spec 003 FR8: a text has a quotation whose words and signs it has in this order, but for what is left out or in brackets.
    #[test]
    fn texts_have_quotations() {
        let passage = passage(
            "A length >= 4: * is allowed; * asks for (more) than CMODE[0], ..., CMODE[3]. As long as it is there.",
        );
        for is_there in [
            "A length >= 4: is allowed",
            "[a] length >= 4: is allowed",
            "length … asks for (more)",
            "than CMODE[0], ..., CMODE[3]",
            "[a]s long as it is",
            "A length […] is allowed; asks [for something] than CMODE",
            "A length […] than CMODE[0], ..., CMODE[3]",
        ] {
            assert!(passage.has(is_there), "{is_there}");
        }
        for is_not in [
            "a length >= 4",
            "A length > 4",
            "A length >= 4 is",
            "as long as it is",
            "[A] width >= 4",
            "A … width",
            // In another order, too short, or nothing at all.
            "as it is there … A length >= 4",
            "than CMODE [and] is allowed for",
            "A length […] of",
            "A length",
            "… than …",
            "[anything at all]",
            "…",
        ] {
            assert!(!passage.has(is_not), "{is_not}");
        }
    }

    /// spec 003 FR8: the words and signs of a text. The star of an item is none, and one between two words is.
    #[test]
    fn signs_are_tokens() {
        let shown = |text: &str| {
            tokens(text).iter().map(|token| text[token.place.clone()].to_string()).collect::<Vec<_>>()
        };
        assert_eq!(shown("a_1 >= 2*b."), ["a", "_", "1", ">", "=", "2", "*", "b", "."]);
        assert_eq!(shown("* two: * three"), ["two", ":", "three"]);
        let says =
            |text: &str| tokens(text).iter().map(|token| token.says_something(text)).collect::<Vec<_>>();
        assert_eq!(says("a - b, c-d"), [true, true, true, false, true, false, true]);
    }
}
