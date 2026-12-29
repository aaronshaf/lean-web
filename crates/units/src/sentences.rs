//! What a passage of a text says that binds: what must, should or may be. And which of it is quoted somewhere.

use std::ops::Range;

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
        let at = self.words[i].place.start;
        let from = self.text[..at].rfind('\n').map_or(0, |n| n + 1);
        let to = self.text[at..].find('\n').map_or(self.text.len(), |n| at + n);
        let line = &self.text[from..to];
        let ends = sentence_ends(line);
        let start = ends.iter().copied().filter(|end| from + end <= at).max().unwrap_or(0);
        let end = ends.iter().copied().find(|end| from + end > at).unwrap_or(line.len());
        line[start..end].trim()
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
        self.open(&is_quoted)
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

/// The fewest words of a quotation that say anything.
const SHORT: usize = 4;

/// What stands between quotation marks: its pieces, for `…` leaves something out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quotation {
    /// The words of each, as `Passage::not_quoted` looks for them.
    pieces: Vec<String>,
}

/// What a comment quotes. A quotation can have marks inside of it, so that each two marks may be its ends; one that is no
/// quotation has words that no text has.
pub fn quotations(comment: &str) -> Vec<Quotation> {
    let marks: Vec<usize> =
        comment.char_indices().filter(|(_, c)| matches!(c, '"' | '“' | '”')).map(|(i, _)| i).collect();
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
            if !pieces.is_empty() {
                found.push(Quotation { pieces });
            }
        }
    }
    found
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
                .not_quoted(&quotations(comment))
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
}
