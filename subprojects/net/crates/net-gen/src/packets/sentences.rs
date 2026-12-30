//! What sentences say of the fields that the notation draws: `sentences.txt`, whose beginning says how it is written.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::phrases::number;

const FILE: &str = include_str!("sentences.txt");

/// What a sentence says of a field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Says {
    /// How many bytes this field has, less this many.
    Bytes(String, u64),
    /// How many bytes there are behind this field.
    Behind(String),
    /// How often this field is there.
    Times(String),
    ToTheEnd,
    Known,
    /// It has so many bytes together with this field.
    With(String),
    /// It is the field with its name of this structure.
    Like(String),
    /// It is there when this one is set.
    Flag(String),
    /// Whether it is there in a frame of this type, or in the others.
    Type(bool),
    /// It has a bit that is called so, and that says whether this field is there.
    Bit(String, Option<String>),
    /// The number that this name stands for.
    Name(String),
    /// How many bytes there are, those of this field and of all before it included.
    All,
    /// Its value is this number, which the drawing does not say.
    Is,
    /// It has this many bits, whatever a drawing shows.
    Bits,
    /// It is there when there are bytes for it.
    More,
    /// It is one structure or frame with this name, or several of them, and as long, whatever a drawing shows.
    One(String, Padding),
    Several(String, Padding),
    Mask,
    Shortest,
    Free,
    Zero,
    AreBytes,
    Means,
}

/// Whether a structure has bytes behind it up to a multiple of a number that a sentence says, and whether these can be missing at the end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Padding {
    No,
    Always,
    ButTheLast,
}

/// The number of a section, and its text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub text: String,
    pub section: String,
}

/// A sentence, and what it says of a field.
#[derive(Debug)]
pub struct Sentence {
    pub place: Place,
    /// The sections with the structures that have the field.
    pub of: Vec<Place>,
    pub field: String,
    pub says: Says,
    pub words: String,
}

impl Place {
    fn read(own: &str) -> Result<Place> {
        let (text, section) =
            own.split_once(' ').with_context(|| format!("`{own}` is no section of a text"))?;
        Ok(Place { text: text.into(), section: section.into() })
    }

    /// Whether a section is this one, or inside of it.
    pub fn has(&self, text: &str, section: &str) -> bool {
        let rest = section.strip_prefix(&self.section);
        self.text == text && rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    }
}

pub fn all() -> Result<Vec<Sentence>> {
    read(FILE)
}

pub(super) fn read(file: &str) -> Result<Vec<Sentence>> {
    let mut found: Vec<Sentence> = Vec::new();
    let mut of: Vec<Place> = Vec::new();
    for line in file.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        if let Some(words) = line.strip_prefix("    ") {
            let last = found.last_mut().filter(|last| last.words.is_empty());
            last.with_context(|| format!("`{words}` is behind no field"))?.words = words.into();
        } else if let Some(line) = line.strip_prefix("  ") {
            let (field, says) = line.split_once(": ").with_context(|| format!("`{line}` says nothing"))?;
            let says = Says::read(says).with_context(|| format!("`{line}`"))?;
            let place = of.first().with_context(|| format!("`{line}` is in no section"))?.clone();
            let words = String::new();
            found.push(Sentence { place, of: of.clone(), field: field.into(), says, words });
        } else {
            let (own, others) = line.split_once(", also ").unwrap_or((line, ""));
            let others = others.split(", ").filter(|other| !other.is_empty());
            of = [own].into_iter().chain(others).map(Place::read).collect::<Result<_>>()?;
        }
    }
    ensure!(found.iter().all(|own| !own.words.is_empty()), "a field has no sentence");
    Ok(found)
}

impl Padding {
    /// `Chunk`, `Chunk, padded to {n} bytes` and `Parameter, padded to {n} bytes but for the last`.
    fn read(text: &str) -> (&str, Padding) {
        match text.split_once(", padded to {n} bytes") {
            Some((name, "")) => (name, Padding::Always),
            Some((name, " but for the last")) => (name, Padding::ButTheLast),
            _ => (text, Padding::No),
        }
    }
}

impl Says {
    fn read(text: &str) -> Result<Says> {
        Ok(match text {
            "to the end" => Says::ToTheEnd,
            "of known length" => Says::Known,
            "with type {n}" => Says::Type(true),
            "without type {n}" => Says::Type(false),
            "bit {n}" => Says::Mask,
            "shortest" => Says::Shortest,
            "free" => Says::Free,
            "zero" => Says::Zero,
            "bytes of all" => Says::All,
            "is {n}" => Says::Is,
            "{n} bits" => Says::Bits,
            "if there is more" => Says::More,
            "bytes" => Says::AreBytes,
            "means" => Says::Means,
            _ => {
                let begins = |beginning: &str| text.strip_prefix(beginning).map(str::to_string);
                if let Some(field) = begins("bytes behind ") {
                    Says::Behind(field)
                } else if let Some(field) = begins("bytes of ") {
                    let (field, less) = field.split_once(", less ").unwrap_or((&field, "0"));
                    Says::Bytes(field.into(), number(less)?)
                } else if let Some(field) = begins("times ") {
                    Says::Times(field)
                } else if let Some(of) = begins("as in ") {
                    Says::Like(of)
                } else if let Some(name) = begins("one ") {
                    let (name, padding) = Padding::read(&name);
                    Says::One(name.into(), padding)
                } else if let Some(name) = begins("several ") {
                    let (name, padding) = Padding::read(&name);
                    Says::Several(name.into(), padding)
                } else if let Some(name) = text.strip_suffix(" is {n}") {
                    Says::Name(name.into())
                } else if let Some(field) = begins("{n} bytes with ") {
                    Says::With(field)
                } else if let Some(field) = begins("with ") {
                    Says::Flag(field)
                } else if let Some((bit, field)) =
                    begins("bit ").as_deref().and_then(|bit| bit.split_once(" {n}"))
                {
                    Says::Bit(bit.into(), field.strip_prefix(" for ").map(str::to_string))
                } else {
                    bail!("nobody knows what `{text}` is")
                }
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR1: what is said of a field stands above the sentence that says it, and is about the structures of the sections that are
    /// named.
    #[test]
    fn sentences_say_what_a_field_is() {
        let file = "# A comment\nrfc1 17.2, also rfc2 4\n  Length: bytes of Data, less 1\n    One less.\n  Type: bit LEN {n} for Length\n    \
                    The LEN bit ({n}).\n";
        let found = read(file).unwrap();
        let shown: Vec<_> =
            found.iter().map(|own| (own.field.as_str(), own.says.clone(), own.words.as_str())).collect();
        assert_eq!(
            shown,
            [
                ("Length", Says::Bytes("Data".into(), 1), "One less."),
                ("Type", Says::Bit("LEN".into(), Some("Length".into())), "The LEN bit ({n})."),
            ]
        );
        let is_about = |text: &str, section: &str| found[0].of.iter().any(|place| place.has(text, section));
        assert!(is_about("rfc1", "17.2") && is_about("rfc1", "17.2.3") && is_about("rfc2", "4.1"));
        assert!(!is_about("rfc1", "17.20") && !is_about("rfc1", "17") && !is_about("rfc2", "17.2"));
        for (file, why) in [
            ("rfc1 1\n  Length: long\n    It is long.\n", "nobody knows what `long` is"),
            ("  Length: zero\n    It is zero.\n", "is in no section"),
            ("rfc1 1\n    It is zero.\n", "is behind no field"),
            ("rfc1 1\n  Length: zero\n", "a field has no sentence"),
        ] {
            let found = format!("{:#}", read(file).unwrap_err());
            assert!(found.contains(why), "{file}: {found}");
        }
        assert!(!all().unwrap().is_empty());
    }
}
