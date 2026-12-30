//! Words of the text, with the signs between them as words of their own.

use pdf_text::structure::Letter;

/// A word, or a sign between two.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Word {
    pub text: String,
    /// So the text writes keys and the names of dictionaries.
    pub is_bold: bool,
    /// So it writes values.
    pub is_italic: bool,
    /// Whether a space comes before it.
    pub is_apart: bool,
}

const BEFORE: [char; 7] = ['(', '[', '"', '“', '‘', '<', '{'];
const BEHIND: [char; 12] = [')', ']', '"', '”', '’', ',', ';', ':', '.', '>', '}', '?'];

/// What has a point at its end and ends no sentence.
const SHORT: [&str; 4] = ["e.g.", "i.e.", "etc.", "vs."];

/// The words of some letters. A line that ends without a space ends a word all the same, but behind a hyphen or a slash.
pub fn words(letters: &[Letter]) -> Vec<Word> {
    let mut found = Vec::new();
    let mut open: Vec<&Letter> = Vec::new();
    for letter in letters {
        if letter.text.chars().all(char::is_whitespace) {
            split(&open, &mut found);
            open.clear();
            continue;
        }
        let is_whole = open.last().is_some_and(|last| !last.text.ends_with(['-', '/']));
        // A name in italics can stand right before the sentence that says what it means. A letter or two are a variable.
        let is_name = |last: &&Letter| last.is_italic && last.text.ends_with(char::is_lowercase);
        let begins = !letter.is_italic && !letter.is_bold && letter.text.starts_with(char::is_uppercase);
        let is_sentence = begins && open.len() > 2 && open.last().is_some_and(is_name);
        if letter.is_first && is_whole || is_sentence {
            split(&open, &mut found);
            open.clear();
        }
        open.push(letter);
    }
    split(&open, &mut found);
    found
}

/// A piece without spaces: the signs at its ends are words of their own.
fn split(piece: &[&Letter], found: &mut Vec<Word>) {
    let text = |letters: &[&Letter]| letters.iter().map(|letter| letter.text.as_str()).collect::<String>();
    let is_one =
        |letter: &&Letter, of: &[char]| letter.text.chars().count() == 1 && letter.text.starts_with(of);
    let mut is_apart = true;
    let mut push = |letters: &[&Letter]| {
        let first = letters[0];
        found.push(Word {
            text: text(letters),
            is_bold: first.is_bold,
            is_italic: first.is_italic,
            is_apart,
        });
        is_apart = false;
    };
    let mut from = 0;
    while from < piece.len() && is_one(&piece[from], &BEFORE) {
        push(&piece[from..=from]);
        from += 1;
    }
    let mut to = piece.len();
    while to > from && is_one(&piece[to - 1], &BEHIND) && !SHORT.contains(&text(&piece[from..to]).as_str()) {
        to -= 1;
    }
    if from < to {
        push(&piece[from..to]);
    }
    for at in to..piece.len() {
        push(&piece[at..=at]);
    }
}

/// The words with their spaces.
pub fn print(words: &[Word]) -> String {
    let mut out = String::new();
    for word in words {
        if word.is_apart && !out.is_empty() {
            out.push(' ');
        }
        out.push_str(&word.text);
    }
    out
}

/// A number for some words, by which one names them without writing them down: 32 bits of their hash by FNV-1a in 64.
pub fn number(words: &[Word]) -> u32 {
    const START: u64 = 0xcbf2_9ce4_8422_2325;
    let step = |hash: u64, b: u8| (hash ^ u64::from(b)).wrapping_mul(0x100_0000_01b3);
    let hash = words.iter().fold(START, |hash, word| step(word.text.bytes().fold(hash, step), b' '));
    (hash >> 32) as u32
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use pdf_text::structure::Script;

    /// Letters of a text in which `*` begins and ends bold ones, `_` italic ones, and `|` begins a new line.
    pub fn letters(text: &str) -> Vec<Letter> {
        let (mut is_bold, mut is_italic, mut is_first) = (false, false, true);
        let mut found = Vec::new();
        for c in text.chars() {
            match c {
                '*' => is_bold = !is_bold,
                '_' => is_italic = !is_italic,
                '|' => is_first = true,
                _ => {
                    found.push(Letter {
                        text: c.to_string(),
                        page: 0,
                        glyph: 0,
                        is_bold,
                        is_italic,
                        is_fixed: false,
                        script: Script::No,
                        is_first,
                        edit: None,
                    });
                    is_first = false;
                }
            }
        }
        found
    }

    /// spec 070 FR3: signs at the ends of a word are words of their own, a line ends a word but behind a hyphen, and a name in italics ends
    /// where its sentence begins.
    #[test]
    fn letters_are_words() {
        let shown = |text: &str| {
            let words = words(&letters(text));
            (words.iter().map(|word| word.text.clone()).collect::<Vec<_>>().join("·"), print(&words))
        };
        assert_eq!(
            shown("(see *Ab*, 1.5), or [0 1]."),
            ("(·see·Ab·,·1.5·)·,·or·[·0·1·]·.".into(), "(see Ab, 1.5), or [0 1].".into())
        );
        assert_eq!(shown("one|two-|three"), ("one·two-three".into(), "one two-three".into()));
        assert_eq!(
            shown("_Left_The side, e.g. that; _x_B"),
            ("Left·The·side·,·e.g.·that·;·xB".into(), "Left The side, e.g. that; xB".into())
        );
        let words = words(&letters("*Key* _value_ x"));
        assert_eq!(
            words.iter().map(|word| (word.is_bold, word.is_italic)).collect::<Vec<_>>(),
            [(true, false), (false, true), (false, false)]
        );
    }

    /// spec 003 FR14: words get a number by which one finds them again without writing them down.
    #[test]
    fn words_have_a_number() {
        let of = |text: &str| number(&words(&letters(text)));
        assert_eq!(of("one two three"), of("one  *two* three"));
        assert_ne!(of("one two three"), of("one twot hree"));
    }
}
