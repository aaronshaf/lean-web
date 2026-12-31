//! The words of a text and what each of them means here: its dictionary (spec 010 FR3, spec 020 FR1).
//!
//! The notation of a step says less than its words: “Append _x_ to _y_.” and “Append _x_ to the end of _y_.” can be one step. So a text of the web
//! has a dictionary beside its transcription, `dictionary.txt`: every wording that its steps have, once, under what it means. A wording is the
//! words of one part of a sentence, with a place for each part in it, and it has the links of these words:
//!
//! ```text
//! [line]
//! perform AppendANode($a, $b)
//!   ⟦Append⟧(#concept-node-append) $a to $b.
//! ```
//!
//! With the wordings the notation is printed back, and what is printed has to be the published sentence, word for word and link for link. A name
//! in its mark, a string and a number say what they are, and have no line. `{$c is not named}` is behind words that leave out what they are
//! about: “its ⟦size⟧” says the size of something that stands elsewhere in the sentence.
//!
//! A sentence that only explains something is a note in the steps, and stands in the dictionary under `[notes]`.
//!
//! Whoever has read each line of a dictionary has read all that the steps of its text say: no word can be passed over there without a line that
//! has the word and a meaning without it.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use notation::prose::{Kind, LinkFrom, Mark, Text, Token};

use crate::phrase::{ROWS, read_pattern};
use crate::print;
use crate::term::Term;
use units::marks::number_of;

/// What some words mean: the term with a place for each of its parts, and the words with them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Wording {
    /// What the words are, by the widest category of phrases that they can stand for: `line`, `expr`, `cond`.
    pub category: &'static str,
    pub meaning: Term,
    /// A place is a token `$a`, or a mark around it for a name: `_$a_`.
    pub words: Vec<Token>,
    /// The places of the meaning that the words do not name.
    pub unnamed: Vec<String>,
}

/// One part of a sentence as it was read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Said {
    /// A name in its mark, a string or a number.
    Name,
    /// Its wording, and what stands in the places of it.
    Words(Wording, BTreeMap<String, Said>),
}

/// The words of what a name in its mark, a string or a number is.
pub fn name(term: &Term) -> Option<Kind> {
    let Term::Node(head, parts) = term else { return None };
    let [Term::Word(text)] = parts.as_slice() else { return None };
    Some(match *head {
        "var" => Kind::Marked(Mark::Alias, text.clone()),
        "string" => Kind::Marked(Mark::Str, text.clone()),
        "math" => Kind::Plain(text.clone()),
        _ => return None,
    })
}

/// The place that a token of a wording is, and the mark around it.
pub fn place(token: &Token) -> Option<(&str, Option<Mark>)> {
    let (text, mark) = match &token.kind {
        Kind::Plain(text) => (text, None),
        Kind::Marked(mark, text) => (text, Some(*mark)),
    };
    let letters = text.strip_prefix('$')?;
    (!letters.is_empty() && letters.chars().all(|c| c.is_ascii_lowercase())).then_some((letters, mark))
}

/// The name of the `nth` place: `a`, `b`, … `z`, `aa`, `ab`.
pub fn letters(nth: usize) -> String {
    let letter = |n: usize| char::from(b'a' + u8::try_from(n).expect("a letter"));
    match nth.checked_sub(26) {
        None => letter(nth).to_string(),
        Some(more) => [letter(more / 26), letter(more % 26)].iter().collect(),
    }
}

/// Some words with their links, as a phrasebook writes them: `⟦Append⟧(#list-append) $a to $b.`
pub fn show_words(words: &[Token]) -> String {
    let mut out = String::new();
    let mut open: Vec<(usize, &str)> = Vec::new();
    for (i, token) in words.iter().enumerate() {
        if token.space && i > 0 {
            out.push(' ');
        }
        if let Some(link) = &token.link {
            out.push('⟦');
            open.push((i + link.len, &link.target));
        }
        // “the _i_th byte”, “the _x_-associated element”: the place ends where a word goes on behind it.
        let is_near = |at: usize, starts: &dyn Fn(char) -> bool| {
            words.get(at).is_some_and(|next| !next.space && next.text().starts_with(starts))
        };
        let is_letter = |c: char| c.is_alphanumeric() || c == '_';
        let goes_on = is_near(i + 1, &is_letter)
            || is_near(i + 1, &|c| matches!(c, '-' | '\'' | '’' | ':'))
                && is_near(i + 2, &|c| is_letter(c) || c == ':');
        match place(token) {
            Some((letters, None)) if goes_on => out.push_str(&format!("${{{letters}}}")),
            _ => out.push_str(&token.text()),
        }
        while let Some((_, target)) = open.pop_if(|(end, _)| *end <= i + 1) {
            out.push_str(&format!("⟧({target})"));
        }
    }
    while let Some((_, target)) = open.pop() {
        out.push_str(&format!("⟧({target})"));
    }
    out
}

/// The tokens of a line of a dictionary. `${a}th` is the place `$a` with a word right behind it.
fn read_words(line: &str) -> Vec<Token> {
    let tokens = Text::marked(line).tokens();
    let is = |at: usize, text: &str| {
        tokens.get(at).is_some_and(|token| !token.space && token.kind == Kind::Plain(text.to_string()))
    };
    let mut out: Vec<Token> = Vec::new();
    // Which of the words each token is in, for the ends of the links.
    let mut places = Vec::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        let name = tokens
            .get(at + 2)
            .map(Token::text)
            .filter(|_| token.kind == Kind::Plain("$".to_string()) && is(at + 1, "{") && is(at + 3, "}"));
        let len = if name.is_some() { 4 } else { 1 };
        let link = token.link.clone().map(|link| LinkFrom { len: at + link.len, ..link });
        places.extend(vec![out.len(); len]);
        out.push(Token {
            kind: name.map_or(token.kind.clone(), |name| Kind::Plain(format!("${name}"))),
            space: token.space,
            link,
        });
        at += len;
    }
    places.push(out.len());
    for (i, token) in out.iter_mut().enumerate() {
        if let Some(link) = &mut token.link {
            link.len = places[link.len] - i;
        }
    }
    out
}

/// What a dictionary says of some words, for whoever reads it.
#[derive(Clone, Debug)]
pub struct Claim {
    pub number: u64,
    pub meaning: String,
    pub words: String,
    /// Whether the meaning names something that the words do not.
    pub names_more: bool,
}

/// The aliases that words name without their marks: the object that a method is called on, and the value that an attribute is set to.
const NAMED: &[(&str, &[&str])] = &[("thisObject", &["this"]), ("givenValue", &["given", "value"])];

impl Wording {
    /// Whether the meaning has an alias of the algorithm that the words do not name. “Otherwise, the Number value is the one …” is `return value`: that
    /// _value_ is the right one is not said by the words, but by the steps before them.
    fn names_more(&self) -> bool {
        let words: Vec<&str> = self
            .words
            .iter()
            .map(|token| match &token.kind {
                Kind::Plain(text) | Kind::Marked(_, text) => text.as_str(),
            })
            .collect();
        let is_named = |alias: &String| {
            let marked = Kind::Marked(Mark::Alias, alias.clone());
            let named = NAMED.iter().find(|(name, _)| name == alias);
            self.words.iter().any(|token| token.kind == marked)
                || named.is_some_and(|(_, said)| words.windows(said.len()).any(|own| own == *said))
        };
        !crate::aliases::used(&self.meaning).iter().all(is_named)
    }

    /// Words that mean something as a whole.
    pub fn of_words(category: &str, meaning: Term, words: &[Token]) -> Wording {
        let category =
            ROWS.iter().map(|row| row[0]).find(|name| *name == category).expect("one of the categories");
        let mut words = words.to_vec();
        if let Some(first) = words.first_mut() {
            first.space = false;
        }
        Wording { category, meaning, words, unnamed: vec![] }
    }

    /// The words as the dictionary has them.
    fn line(&self) -> String {
        let unnamed: Vec<String> =
            self.unnamed.iter().map(|name| format!(" {{${name} is not named}}")).collect();
        format!("{}{}", show_words(&self.words), unnamed.join(""))
    }

    /// The meaning as the dictionary has it.
    fn meant(&self) -> String {
        print::any(&self.meaning)
    }

    /// A wording from its two lines.
    fn parse(category: &str, meaning: &str, line: &str) -> Result<Wording> {
        let category = ROWS
            .iter()
            .map(|row| row[0])
            .find(|name| *name == category)
            .with_context(|| format!("no category `{category}`"))?;
        let meaning = read_pattern(category, meaning).with_context(|| format!("the meaning `{meaning}`"))?;
        let mut unnamed = Vec::new();
        let mut rest = line;
        while let Some((before, name)) =
            rest.strip_suffix(" is not named}").and_then(|rest| rest.rsplit_once(" {$"))
        {
            unnamed.insert(0, name.to_string());
            rest = before;
        }
        Ok(Wording { category, meaning, words: read_words(rest), unnamed })
    }
}

/// The words that stand between “is” and what something is.
const BEFORE_A_KIND: &[&str] =
    &["a", "an", "the", "not", "also", "either", "neither", "itself", "still", "now", "currently"];

/// Whether the link at a place of some words asks whether something is so: “_x_ is a ⟦slot⟧”, “_x_ ⟦equals⟧ _y_”. In “the ⟦slot⟧'s name” and “a list of ⟦slots⟧” the word only says what
/// something is, and nothing has to ask.
fn asks(words: &[Token], at: usize) -> bool {
    let text = |i: usize| words[i].text().to_lowercase();
    let before = (0..at).rev().map(text).find(|word| !BEFORE_A_KIND.contains(&word.as_str()));
    let is_behind_is =
        before.is_some_and(|word| ["is", "are", "be", "isn't", "aren't"].contains(&word.as_str()));
    is_behind_is
        || ["equals", "contains", "has", "supports", "includes", "matches", "allows"]
            .contains(&text(at).as_str())
}

/// A wording that passes over what one of its links leads to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassedOver {
    pub operation: String,
    pub meaning: String,
    pub words: String,
    /// Whether the meaning calls an operation that nobody has written yet, of which nobody can say what it does.
    pub waits: bool,
}

/// The wordings of a text.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dictionary {
    /// By the place of their category among those of the phrases, their meaning and their words.
    wordings: BTreeMap<(usize, String, String), Wording>,
    /// The sentences that only explain something.
    notes: BTreeSet<String>,
}

impl Dictionary {
    const HEAD: &str = "\
# What the words of this text's steps mean here: under each meaning the wordings that say it, with a place for each part ($a) and
# with the links of the words. The steps are printed back with them, and what is printed is the published text (docs/notation.md,
# \"The dictionary of a text\"). `notation web lists` writes this file, and `gen --check` compares it.
#
# In a web standard these words of the notation call what the Infra Standard defines (spec-data/infra/): x[i] is ItemAt, set x[i] = v is
# SetItemAt, x contains i is IsAnItemOf, #isEmpty(x) is HasNoItems, #listLength(x) is SizeOf, #copy(x) is CloneOf, #remove(i, x) is
# RemoveItem, and for each (k, v) in x goes through PairsOf(x).
";

    pub fn add(&mut self, wording: &Wording) -> Result<()> {
        let at = ROWS.iter().position(|row| row[0] == wording.category).expect("a category is one of them");
        let (meaning, line) = (wording.meant(), wording.line());
        if let Entry::Vacant(place) = self.wordings.entry((at, meaning.clone(), line.clone())) {
            let again = Wording::parse(wording.category, &meaning, &line)?;
            ensure!(
                again == *wording,
                "it reads back differently: {meaning}: {line}\n  {wording:?}\n  {again:?}"
            );
            place.insert(wording.clone());
        }
        Ok(())
    }

    /// Add a sentence that only explains something.
    pub fn note(&mut self, words: &str) {
        self.notes.insert(words.to_string());
    }

    pub fn extend(&mut self, other: Dictionary) {
        self.notes.extend(other.notes);
        self.wordings.extend(other.wordings);
    }

    pub fn has(&self, wording: &Wording) -> bool {
        let at = ROWS.iter().position(|row| row[0] == wording.category).expect("a category is one of them");
        self.wordings.contains_key(&(at, wording.meant(), wording.line()))
    }

    /// Every wording of a text as a claim that these words mean that, wherever they stand, and every sentence that only explains something, which has no
    /// meaning. The number is for the category, the meaning and the words, and for the text too when a link of the words is to a definition of its own.
    pub fn claims(&self, text: &str) -> Vec<Claim> {
        let wordings = self.wordings.iter().map(|((at, meaning, line), wording)| {
            let text = if line.contains("⟧(#") { text } else { "" };
            Claim {
                number: number_of(&format!("{text}\n{}\n{meaning}\n{line}", ROWS[*at][0])),
                meaning: meaning.clone(),
                words: line.clone(),
                names_more: wording.names_more(),
            }
        });
        let notes = self.notes.iter().map(|note| Claim {
            number: number_of(&format!("note\n{note}")),
            meaning: String::new(),
            words: note.clone(),
            names_more: false,
        });
        wordings.chain(notes).collect()
    }

    /// What each words of a file mean there, in the order of the file. A meaning can begin with a primitive, `#listLength($a)`, which is no comment, or be
    /// the name of a slot, `[[$a]]`, which is no header.
    pub fn meanings(file: &str) -> impl Iterator<Item = (&str, &str)> {
        let mut meaning = "";
        let is_one = |line: &&str| {
            let is_a_comment = *line == "#" || line.starts_with("# ");
            let is_a_header = line.starts_with('[') && !line.starts_with("[[");
            !line.is_empty() && !is_a_comment && !is_a_header
        };
        file.split("\n[notes]\n").next().unwrap_or_default().lines().filter(is_one).filter_map(move |line| {
            match line.strip_prefix("  ") {
                Some(words) => Some((words, meaning)),
                None => {
                    meaning = line;
                    None
                }
            }
        })
    }

    pub fn len(&self) -> usize {
        self.wordings.len()
    }

    /// The wordings with a link that leads to an operation which nothing in their meaning calls: `called` gives the name of what a link leads to and whether it is a condition, by the target
    /// and the words of the link, and `comes_to` says whether the calls of a meaning come to it. A word that is linked and says nothing in the meaning is one that whoever wrote the phrase
    /// passed over: “push a ⟦copy of⟧ _x_” that pushes _x_. `waits` says whether a meaning calls what nobody has written yet.
    pub fn passed_over(
        &self,
        called: impl Fn(&str, &str) -> Option<(String, bool)>,
        comes_to: impl Fn(&Term, &str) -> bool,
        waits: impl Fn(&Term) -> bool,
    ) -> Vec<PassedOver> {
        let mut out = Vec::new();
        for ((_, meaning, line), wording) in &self.wordings {
            let mut seen = BTreeSet::new();
            for (at, link) in
                wording.words.iter().enumerate().filter_map(|(i, t)| Some((i, t.link.as_ref()?)))
            {
                let end = (at + link.len).min(wording.words.len());
                let linked: Vec<Token> = wording.words[at..end]
                    .iter()
                    .map(|token| Token { link: None, ..token.clone() })
                    .collect();
                let linked = show_words(&linked);
                let Some((operation, is_a_condition)) = called(&link.target, linked.trim_matches('`')) else {
                    continue;
                };
                let is_asked = !is_a_condition || wording.category != "holds" && asks(&wording.words, at);
                if is_asked && !comes_to(&wording.meaning, &operation) && seen.insert(operation.clone()) {
                    let (meaning, words, waits) = (meaning.clone(), line.clone(), waits(&wording.meaning));
                    out.push(PassedOver { operation, meaning, words, waits });
                }
            }
        }
        out
    }

    /// The file.
    pub fn show(&self) -> String {
        let mut out = Dictionary::HEAD.to_string();
        let mut before: Option<(usize, &str)> = None;
        for (at, meaning, line) in self.wordings.keys() {
            if before.is_none_or(|(category, _)| category != *at) {
                out.push_str(&format!("\n[{}]\n", ROWS[*at][0]));
            }
            if before != Some((*at, meaning)) {
                out.push_str(&format!("{meaning}\n"));
            }
            out.push_str(&format!("  {line}\n"));
            before = Some((*at, meaning));
        }
        if !self.notes.is_empty() {
            out.push_str("\n[notes]\n");
            self.notes.iter().for_each(|note| out.push_str(&format!("{note}\n")));
        }
        out
    }
}

/// The parts of a term that a meaning takes apart, by the names of its places. A place that comes twice has the same part both times.
fn taken<'t>(meaning: &Term, term: &'t Term, out: &mut BTreeMap<String, &'t Term>) -> bool {
    match (meaning, term) {
        (Term::Meta(name), _) => match out.get(name) {
            Some(known) => *known == term,
            None => {
                out.insert(name.clone(), term);
                true
            }
        },
        (Term::Word(a), Term::Word(b)) => a == b,
        (Term::Node(a, xs), Term::Node(b, ys)) if a != b || xs.len() != ys.len() => false,
        (Term::List(xs), Term::List(ys)) if xs.len() != ys.len() => false,
        (Term::Node(_, xs) | Term::List(xs), Term::Node(_, ys) | Term::List(ys)) => {
            std::mem::discriminant(meaning) == std::mem::discriminant(term)
                && xs.iter().zip(ys).all(|(x, y)| taken(x, y, out))
        }
        _ => false,
    }
}

/// The words of a term, in the way in which a sentence says it. The wordings are those of the dictionary.
pub fn print(dictionary: &Dictionary, said: &Said, term: &Term) -> Result<Vec<Token>> {
    let Said::Words(wording, inner) = said else {
        let kind = name(term).with_context(|| format!("`{}` is no name", print::any(term)))?;
        return Ok(vec![Token { kind, space: false, link: None }]);
    };
    ensure!(
        dictionary.has(wording),
        "the dictionary has no `{}` for `{}`",
        show_words(&wording.words),
        print::any(&wording.meaning)
    );
    let mut parts = BTreeMap::new();
    if !taken(&wording.meaning, term, &mut parts) {
        // “⟦Remove⟧ _x_ and append the result to _y_”: what a call gives, said as a step.
        let step = Term::node("perform", vec![term.clone()]);
        if wording.category == "step" && !term.is("perform") {
            return print(dictionary, said, &step);
        }
        bail!("`{}` is not `{}`", print::any(term), print::any(&wording.meaning));
    }
    let mut out: Vec<Token> = Vec::new();
    // Where each token of the wording starts in what is printed, for the ends of its links.
    let mut starts = Vec::new();
    for token in &wording.words {
        starts.push(out.len());
        let Some((letters, mark)) = place(token) else {
            out.push(Token { link: None, ..token.clone() });
            continue;
        };
        let part = parts.get(letters).with_context(|| format!("the meaning has no ${letters}"))?;
        match (inner.get(letters), mark) {
            (Some(inner), None) => {
                let words = print(dictionary, inner, part)?;
                out.extend(
                    words
                        .into_iter()
                        .enumerate()
                        .map(|(i, word)| if i == 0 { Token { space: token.space, ..word } } else { word }),
                );
            }
            (None, Some(mark)) => out.push(Token {
                kind: Kind::Marked(mark, part.text().to_string()),
                space: token.space,
                link: None,
            }),
            _ => bail!("${letters} is a part or a name, and not both"),
        }
    }
    starts.push(out.len());
    for (i, token) in wording.words.iter().enumerate() {
        let Some(link) = &token.link else { continue };
        let end = starts[(i + link.len).min(wording.words.len())];
        let at = &mut out[starts[i]];
        ensure!(at.link.is_none(), "two links start at one word: {}", show_words(&wording.words));
        at.link = Some(LinkFrom { target: link.target.clone(), len: end - starts[i] });
    }
    Ok(out)
}

#[cfg(test)]
mod claims {
    use super::*;

    /// spec 004 FR25: whoever reads a wording is told when its meaning has a name that the words do not have, and one with a link to a definition of
    /// its own text is a claim about that text alone.
    #[test]
    fn a_wording_says_what_it_cannot() {
        let mut dictionary = Dictionary::default();
        for (category, meaning, line) in [
            ("line", "return value", "Otherwise, the Number value is the one."),
            ("line", "return value", "Return _value_."),
            ("line", "let item = $a", "Let _item_ be $a."),
            ("line", "return thisObject.[[a]]", "Return this's ⟦a⟧(#a)."),
            ("cond", "some x in $a satisfies (x is null)", "$a has null"),
        ] {
            dictionary
                .add(&Wording::parse(category, meaning, line).expect("it reads"))
                .expect("it reads back");
        }
        let names_more = |claim: &Claim| claim.names_more.then(|| claim.words.clone());
        let claims = dictionary.claims("a");
        assert_eq!(
            claims.iter().filter_map(names_more).collect::<Vec<_>>(),
            ["Otherwise, the Number value is the one."]
        );
        let numbers = |text: &str| {
            dictionary
                .claims(text)
                .into_iter()
                .map(|claim| (claim.words, claim.number))
                .collect::<BTreeSet<_>>()
        };
        let (a, b) = (numbers("a"), numbers("b"));
        let other: Vec<&str> = a.difference(&b).map(|(words, _)| words.as_str()).collect();
        assert_eq!(other, ["Return this's ⟦a⟧(#a)."]);
        let file = dictionary.show();
        let several: Vec<_> = Dictionary::meanings(&file)
            .filter(|(_, meaning)| *meaning == "return value")
            .map(|(words, _)| words)
            .collect();
        assert_eq!(several, ["Otherwise, the Number value is the one.", "Return _value_."]);
        // A primitive in front of a meaning makes no comment of it, and the name of a slot no header, whose words would then be those of the meaning before.
        let file = "# What they mean.\n#\n[expr]\n\"quota\"\n  “quota”\n#listLength($a)\n  $a's size\n#max($a, $b)\n  max($a, $b)\n[[$a]]\n  the slot $a\n\n[line]\nreturn\n  Return.\n";
        let all: Vec<_> = Dictionary::meanings(file).collect();
        assert_eq!(
            all,
            [
                ("“quota”", "\"quota\""),
                ("$a's size", "#listLength($a)"),
                ("max($a, $b)", "#max($a, $b)"),
                ("the slot $a", "[[$a]]"),
                ("Return.", "return"),
            ]
        );
    }

    /// spec 020 FR1: a word that links to an operation is passed over when nothing in the meaning comes to it, one that links to a condition only where the words ask it.
    #[test]
    fn a_link_that_says_nothing_is_passed_over() {
        let passed = |category: &str, meaning: &str, line: &str| {
            let mut dictionary = Dictionary::default();
            let wording = Wording::parse(category, meaning, line).expect("it reads");
            dictionary.add(&wording).expect("it reads back");
            let called = |target: &str, linked: &str| match target {
                "a#copy" => Some(("CopyOf".to_string(), false)),
                "a#slot" => Some(("IsSlot".to_string(), true)),
                "a#section" if linked != "Box" => Some(("OpenABox".to_string(), false)),
                _ => None,
            };
            let comes_to = |meaning: &Term, operation: &str| print::any(meaning).contains(operation);
            let found = dictionary.passed_over(called, comes_to, |_| false);
            found.into_iter().map(|one| one.operation).collect::<Vec<_>>()
        };
        assert_eq!(
            passed("line", "#append($a, queue)", "Push a ⟦copy of⟧(a#copy) $a to _queue_."),
            ["CopyOf"]
        );
        assert!(
            passed("line", "#append(CopyOf($a), queue)", "Push a ⟦copy of⟧(a#copy) $a to _queue_.")
                .is_empty()
        );
        // What the words ask, and what they only say of a value.
        assert_eq!(passed("cond", "$a is null", "$a is a ⟦slot⟧(a#slot)"), ["IsSlot"]);
        assert_eq!(passed("cond", "$a is null", "$a is not a ⟦slot⟧(a#slot)"), ["IsSlot"]);
        assert!(passed("line", "return $a.[[name]]", "Return the ⟦slot⟧(a#slot) $a's name.").is_empty());
        // Whoever asks what a link means gets its words too: “a ⟦Box⟧ object” is about the interface, and not about the steps in its section.
        assert_eq!(passed("line", "return $a", "Return $a, ⟦opened⟧(a#section)."), ["OpenABox"]);
        assert!(passed("line", "return $a", "Return the ⟦Box⟧(a#section) $a.").is_empty());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wording(category: &str, meaning: &str, line: &str) -> Wording {
        Wording::parse(category, meaning, line).expect("it reads")
    }

    fn said(wording: &Wording, parts: &[(&str, Said)]) -> Said {
        Said::Words(
            wording.clone(),
            parts.iter().map(|(name, said)| (name.to_string(), said.clone())).collect(),
        )
    }

    /// spec 010 FR3, spec 020 FR1: a term is printed with the wordings of its parts, each link on the words that have it.
    #[test]
    fn a_term_is_printed_with_its_wordings() {
        let append = wording("line", "#append($a, $b)", "⟦Append⟧(infra#list-append) $a to $b.");
        let root = wording("expr", "RootOf($a)", "$a's ⟦root⟧(dom#concept-tree-root)");
        let mut dictionary = Dictionary::default();
        dictionary.add(&append).expect("it reads back");
        let term = read_pattern("line", "#append(RootOf(x), list)").expect("it reads");
        let how = said(&append, &[("a", said(&root, &[("a", Said::Name)])), ("b", Said::Name)]);
        // One that the dictionary does not have is an error.
        assert!(print(&dictionary, &how, &term).expect_err("no root").to_string().contains("root"));
        dictionary.add(&root).expect("it reads back");
        let words = print(&dictionary, &how, &term).expect("it is printed");
        let text = "⟦Append⟧(infra#list-append) _x_'s ⟦root⟧(dom#concept-tree-root) to _list_.";
        assert_eq!(show_words(&words), text);
        assert_eq!(words, Text::marked(text).tokens());
        // So is one that means something else.
        let other = read_pattern("line", "#prepend(RootOf(x), list)").expect("it reads");
        assert!(print(&dictionary, &how, &other).is_err());
    }

    /// spec 020 FR1, spec 010 FR3: a line of a dictionary reads back as the wording that it shows, and one that does not is refused.
    #[test]
    fn a_wording_reads_back() {
        for (category, meaning, line) in [
            ("expr", "CodePointWithIndex($a, $b)", "the ${b}th ⟦code point⟧(#code-point) of $a"),
            ("cond", "$a is $b", "the ${a}-associated element is $b"),
            ("line", "let $b = $a", "Let _$b_ be $a."),
            ("expr", "$b.[[$a]]", "its ⟦$a⟧(#x-(y)) {$b is not named}"),
            ("line", "in parts", "Switch on _x_:"),
        ] {
            let read = wording(category, meaning, line);
            assert_eq!((read.meant().as_str(), read.line().as_str()), (meaning, line));
            assert_eq!(wording(category, meaning, &read.line()), read);
        }
        let mut wrong = wording("cond", "$a is $b", "$a is $b");
        wrong.words[2].kind = Kind::Plain("$b, $a".to_string());
        assert!(Dictionary::default().add(&wrong).is_err());
    }

    /// spec 010 FR3: a place that a meaning has twice is the same part both times.
    #[test]
    fn a_place_is_one_part() {
        let mut dictionary = Dictionary::default();
        let line = wording("line", "set $a = $a + $b", "Increase $a by $b.");
        dictionary.add(&line).expect("it reads back");
        let how = said(&line, &[("a", Said::Name), ("b", Said::Name)]);
        let printed = |term: &str| print(&dictionary, &how, &read_pattern("line", term).expect("it reads"));
        assert_eq!(show_words(&printed("set x = x + 2").expect("it is printed")), "Increase _x_ by 2.");
        assert!(printed("set x = y + 2").is_err());
    }
}
