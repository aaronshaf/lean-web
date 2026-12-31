//! The tokens of the standard's own text, as `spec.html` writes it: words, and the marks ecmarkup
//! gives names (`_x_`), values (`*true*`), enums (`~normal~`), nonterminals (`|Identifier|`).
//!
//! The same tokens make up the templates of the phrasebook, where `$x` can stand inside a mark.

use std::sync::Arc;

/// What a mark says its text is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mark {
    /// `_x_`
    Alias,
    /// `*"text"*`
    Str,
    /// `*1*<sub>𝔽</sub>`
    Number,
    /// `*1*<sub>ℤ</sub>`
    BigInt,
    /// `*true*`, `*TypeError*`
    Bold,
    /// `~normal~`
    Enum,
    /// `%Array.prototype%`
    Intrinsic,
    /// `[[Value]]`
    Field,
    /// `[[&lt;_name_>]]`: the field that the value of an alias names (ECMA-402 §5).
    FieldOf,
    /// The same with its `>` written as an entity.
    FieldOfEntity,
    /// `|Identifier|`
    Nonterminal,
    /// `` `typeof` ``
    Code,
    /// ` ``GET`` `: a byte sequence by the characters with the values of its bytes (Infra §4.5).
    Bytes,
    /// `` `&gt;&gt;` ``: the same with `>` written as an entity, as in headings and tables.
    Entity,
    /// `*"&"*`: a String value with an `&` that is not written as an entity.
    Raw,
    /// `<emu-grammar>…</emu-grammar>`
    Grammar,
    /// `<emu-xref href="#…"></emu-xref>`, a reference shown by the number of its clause.
    Clause,
    /// `<emu-xref href="#…" title></emu-xref>`, a reference shown by the clause's title.
    Title,
}

/// The marks, longest opening first, with how they open and close.
pub const MARKS: &[(Mark, &str, &str)] = &[
    (Mark::Grammar, "<emu-grammar>", "</emu-grammar>"),
    (Mark::Clause, "<emu-xref href=\"#", "\"></emu-xref>"),
    (Mark::Title, "<emu-xref href=\"#", "\" title></emu-xref>"),
    (Mark::Str, "*\"", "\"*"),
    (Mark::FieldOf, "[[&lt;_", "_>]]"),
    (Mark::FieldOfEntity, "[[&lt;_", "_&gt;]]"),
    (Mark::Alias, "_", "_"),
    (Mark::Bold, "*", "*"),
    (Mark::Enum, "~", "~"),
    (Mark::Intrinsic, "%", "%"),
    (Mark::Field, "[[", "]]"),
    (Mark::Nonterminal, "|", "|"),
    (Mark::Bytes, "``", "``"),
    (Mark::Code, "`", "`"),
];

/// Characters that `spec.html` escapes in String values and in code, and how.
const ESCAPES: &[(char, &str, &str)] =
    &[('\\', "\\\\", "\\"), ('*', "\\*", "*"), ('<', "&lt;", "&lt;"), ('&', "&amp;", "&amp;")];

/// Characters that `spec.html` also escapes in code, in headings and tables.
const ENTITIES: &[(char, &str)] = &[('<', "&lt;"), ('>', "&gt;"), ('&', "&amp;")];

/// The alias `_this_` in the notation, where `this` is the *this* value.
const OWN_THIS: &str = "this_";

impl Mark {
    /// The text with what the mark needs escaped.
    fn escape(self, text: &str) -> String {
        let escaped = |c: char| {
            let row = ESCAPES.iter().find(|(plain, ..)| *plain == c)?;
            Some(if self == Mark::Str { row.1 } else { row.2 })
        };
        match self {
            Mark::Entity => text.chars().fold(String::new(), |mut out, c| {
                match ENTITIES.iter().find(|(plain, _)| *plain == c) {
                    Some((_, entity)) => out.push_str(entity),
                    None => out.push(c),
                }
                out
            }),
            Mark::Str | Mark::Code => text.chars().fold(String::new(), |mut out, c| {
                match escaped(c) {
                    Some(escape) => out.push_str(escape),
                    None => out.push(c),
                }
                out
            }),
            // Only the `&` is as it is.
            Mark::Raw => Mark::Str.escape(text).replace("&amp;", "&"),
            Mark::Alias | Mark::FieldOf | Mark::FieldOfEntity if text == OWN_THIS => "this".to_string(),
            _ => text.to_string(),
        }
    }

    /// The text without the escapes.
    fn unescape(self, text: &str) -> String {
        if self == Mark::Entity {
            return text.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&");
        }
        if matches!(self, Mark::Alias | Mark::FieldOf | Mark::FieldOfEntity) && text == "this" {
            return OWN_THIS.to_string();
        }
        if !matches!(self, Mark::Str | Mark::Code) {
            return text.to_string();
        }
        let mut out = String::new();
        let mut rest = text;
        while let Some(c) = rest.chars().next() {
            let escape =
                |row: &(char, &'static str, &'static str)| if self == Mark::Str { row.1 } else { row.2 };
            let found = ESCAPES.iter().find(|row| escape(row).len() > 1 && rest.starts_with(escape(row)));
            match found {
                Some(row) => {
                    out.push(row.0);
                    rest = &rest[escape(row).len()..];
                }
                None => {
                    out.push(c);
                    rest = &rest[c.len_utf8()..];
                }
            }
        }
        out
    }

    /// A text in this mark.
    pub fn wrap(self, text: &str) -> String {
        let text = &self.escape(text);
        match self {
            Mark::Entity => format!("`{text}`"),
            Mark::Raw => format!("*\"{text}\"*"),
            Mark::Number => format!("*{text}*<sub>𝔽</sub>"),
            Mark::BigInt => format!("*{text}*<sub>ℤ</sub>"),
            _ => {
                let (_, open, close) = MARKS.iter().find(|(m, ..)| *m == self).expect("every mark is listed");
                format!("{open}{text}{close}")
            }
        }
    }
}

/// One token of prose.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// A word, a number, a tag or a punctuation mark, as it stands.
    Plain(String),
    /// A text in a mark.
    Marked(Mark, String),
}

/// A token, and whether a space stands before it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Token {
    pub kind: Kind,
    pub space: bool,
    /// The link that starts here.
    pub link: Option<LinkFrom>,
}

/// A link in some tokens: where it leads, and how many tokens it has.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinkFrom {
    pub target: String,
    pub len: usize,
}

/// The tokens of a line of prose.
pub fn tokens(text: &str) -> Vec<Token> {
    placed(text).into_iter().map(|(_, token)| token).collect()
}

/// The first token of a text that does not start with a space, and the length of what it takes.
pub fn first_token(text: &str) -> (Token, usize) {
    let (kind, len) = token(text);
    (Token { kind, space: false, link: None }, len)
}

/// The tokens of a line of prose, each with the place where it starts.
fn placed(text: &str) -> Vec<(usize, Token)> {
    let mut out = Vec::new();
    let mut rest = text;
    let mut space = false;
    while let Some(first) = rest.chars().next() {
        if first.is_whitespace() {
            rest = &rest[first.len_utf8()..];
            space = true;
            continue;
        }
        let (kind, len) = token(rest);
        out.push((text.len() - rest.len(), Token { kind, space, link: None }));
        space = false;
        rest = &rest[len..];
    }
    out
}

/// A line of prose, and where its links lead. The web standards link a word to its definition, which says what the word means there:
/// “append” is one thing for a list and another for a node.
#[derive(Clone, Debug, Default)]
pub struct Text {
    words: String,
    links: Vec<Link>,
    /// Which of its words were published, and where.
    runs: Vec<Run>,
}

/// A paragraph as it was published, and the numbers of the pieces of its page that its words are from.
#[derive(Debug)]
pub struct Paragraph {
    pub text: Text,
    pub from: Vec<usize>,
}

/// A part of a text that stands in a paragraph as it was published. What a standard's lists of steps are made into is put together from such
/// parts and from words of ours, and this is how each word is found again. It can be empty: that only says that the text is about the paragraph.
#[derive(Clone, Debug)]
pub struct Run {
    pub start: usize,
    pub end: usize,
    /// The paragraph, and where the part starts there.
    pub of: Arc<Paragraph>,
    pub at: usize,
}

/// Two texts are the same when their words and their links are.
impl PartialEq for Text {
    fn eq(&self, other: &Text) -> bool {
        self.words == other.words && self.links == other.links
    }
}

impl Eq for Text {}

/// A link, by its place in the line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Link {
    pub start: usize,
    pub end: usize,
    pub target: String,
}

impl std::ops::Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        &self.words
    }
}

impl std::fmt::Display for Text {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.words)
    }
}

/// The words are the same, wherever the links lead.
impl PartialEq<&str> for Text {
    fn eq(&self, other: &&str) -> bool {
        self.words == *other
    }
}

impl From<&str> for Text {
    fn from(words: &str) -> Text {
        Text { words: words.to_string(), ..Text::default() }
    }
}

impl From<String> for Text {
    fn from(words: String) -> Text {
        Text { words, ..Text::default() }
    }
}

impl Text {
    pub fn new(words: String, links: Vec<Link>) -> Text {
        Text { words, links, runs: vec![] }
    }

    /// The text as one that is published like this, in some pieces of a page.
    pub fn published(self, from: Vec<usize>) -> Text {
        let run = Run {
            start: 0,
            end: self.words.len(),
            of: Arc::new(Paragraph { text: self.clone(), from }),
            at: 0,
        };
        Text { runs: vec![run], ..self }
    }

    /// The text with marks for what it is on its page (“↪ a case”, “• a point”) as one published paragraph, in the pieces that its parts are in.
    pub fn into_published(self) -> Text {
        let mut from: Vec<usize> = self.runs.iter().flat_map(|run| run.of.from.iter().copied()).collect();
        from.sort_unstable();
        from.dedup();
        Text { runs: vec![], ..self }.published(from)
    }

    /// The words and the links, said again somewhere else: nobody published them there.
    pub fn again(&self) -> Text {
        Text { runs: vec![], ..self.clone() }
    }

    pub fn runs(&self) -> &[Run] {
        &self.runs
    }

    /// No words, and that they are about what this text is about.
    pub fn nothing(&self) -> Text {
        let runs = self.runs.iter().map(|run| Run { start: 0, end: 0, ..run.clone() }).collect();
        Text { runs, ..Text::default() }
    }

    /// The words with those links that are asked for, as a phrasebook writes them.
    pub fn with_links(&self, is_asked: &dyn Fn(&str) -> bool) -> String {
        let (mut out, mut at) = (String::new(), 0);
        for link in self.links.iter().filter(|link| is_asked(&link.target)) {
            out += &self.words[at..link.start];
            out += &format!("⟦{}⟧({})", &self.words[link.start..link.end], link.target);
            at = link.end;
        }
        out + &self.words[at..]
    }

    /// Words with their links as a phrasebook writes them: “is an ⟦ASCII digit⟧(infra#ascii-digit)”.
    pub fn marked(text: &str) -> Text {
        let (mut words, mut links, mut rest) = (String::new(), Vec::new(), text);
        // `#location-(url)`: a target can have parentheses of its own.
        let end = |target: &str| {
            let mut open = 0;
            target.find(|c: char| {
                open += i32::from(c == '(') - i32::from(c == ')');
                open < 0
            })
        };
        while let Some((before, more)) = rest.split_once('⟦')
            && let Some((linked, more)) = more.split_once("⟧(")
            && let Some((target, more)) = end(more).map(|end| (&more[..end], &more[end + 1..]))
        {
            words += before;
            links.push(Link {
                start: words.len(),
                end: words.len() + linked.len(),
                target: target.to_string(),
            });
            words += linked;
            rest = more;
        }
        Text::new(words + rest, links)
    }

    pub fn links(&self) -> &[Link] {
        &self.links
    }

    /// The text from one place to another, with the links that are whole in it.
    pub fn slice(&self, from: usize, to: usize) -> Text {
        let inside = self.links.iter().filter(|link| link.start >= from && link.end <= to);
        let links = inside.map(|link| Link {
            start: link.start - from,
            end: link.end - from,
            target: link.target.clone(),
        });
        let runs = self.runs.iter().filter(|run| run.start <= to && from <= run.end).map(|run| {
            let (start, end) = (run.start.max(from), run.end.min(to));
            Run { start: start - from, end: end - from, of: run.of.clone(), at: run.at + start - run.start }
        });
        // One of which nothing is left says nothing, unless it had no words before.
        let is_something = |run: &Run| {
            run.start < run.end
                || self.runs.iter().any(|own| own.start == own.end && Arc::ptr_eq(&own.of, &run.of))
        };
        Text {
            links: links.collect(),
            words: self.words[from..to].to_string(),
            runs: runs.filter(is_something).collect(),
        }
    }

    /// This text and another one after it.
    pub fn push(&mut self, more: &Text) {
        let at = self.words.len();
        self.words.push_str(&more.words);
        self.links.extend(more.links.iter().map(|link| Link {
            start: at + link.start,
            end: at + link.end,
            target: link.target.clone(),
        }));
        self.runs.extend(more.runs.iter().map(|run| Run {
            start: at + run.start,
            end: at + run.end,
            ..run.clone()
        }));
    }

    /// Texts after each other, with something between them.
    pub fn join(parts: &[Text], between: &str) -> Text {
        let mut out = Text::default();
        for (i, part) in parts.iter().enumerate() {
            if i > 0 {
                out.words.push_str(between);
            }
            out.push(part);
        }
        out
    }

    /// Texts and words after each other.
    pub fn of(parts: &[&dyn Part]) -> Text {
        let mut out = Text::default();
        for part in parts {
            part.add_to(&mut out);
        }
        out
    }

    pub fn trimmed(&self) -> Text {
        let start = self.words.len() - self.words.trim_start().len();
        let end = self.words.trim_end().len().max(start);
        self.slice(start, end)
    }

    /// The text with a capital first letter.
    pub fn capital(&self) -> Text {
        self.with_first(|first| first.to_uppercase().collect())
    }

    /// The text with a small first letter.
    pub fn small(&self) -> Text {
        self.with_first(|first| first.to_lowercase().collect())
    }

    fn with_first(&self, change: impl Fn(char) -> String) -> Text {
        let mut chars = self.words.chars();
        let Some(first) = chars.next() else { return self.clone() };
        let changed = change(first);
        if changed.len() != first.len_utf8() {
            return Text::from(changed + chars.as_str());
        }
        Text { words: changed + chars.as_str(), links: self.links.clone(), runs: self.runs.clone() }
    }

    /// The text from the place where one of its slices starts.
    pub fn piece(&self, slice: &str) -> Text {
        let start = slice.as_ptr() as usize - self.words.as_ptr() as usize;
        self.slice(start, start + slice.len())
    }

    /// Where each of its tokens starts.
    pub fn places(&self) -> Vec<usize> {
        placed(&self.words).into_iter().map(|(start, _)| start).collect()
    }

    /// The tokens, each link at its first one.
    pub fn tokens(&self) -> Vec<Token> {
        let mut out = placed(&self.words);
        for link in &self.links {
            let len = |place: usize| out.get(place + 1).map_or(self.words.len(), |(start, _)| *start);
            let Some(first) = (0..out.len()).find(|&i| link.start < len(i)) else { continue };
            let count = out[first..].iter().take_while(|(start, _)| *start < link.end).count().max(1);
            out[first].1.link = Some(LinkFrom { target: link.target.clone(), len: count });
        }
        out.into_iter().map(|(_, token)| token).collect()
    }
}

/// What a text can be put together from.
pub trait Part {
    fn add_to(&self, out: &mut Text);
}

impl Part for Text {
    fn add_to(&self, out: &mut Text) {
        out.push(self);
    }
}

impl Part for str {
    fn add_to(&self, out: &mut Text) {
        out.words.push_str(self);
    }
}

impl Part for &str {
    fn add_to(&self, out: &mut Text) {
        out.words.push_str(self);
    }
}

/// Whether a mark can hold this text: a text that is no name means the mark's character stands for
/// itself.
fn fits(mark: Mark, text: &str) -> bool {
    let named = |extra: &str| {
        !text.is_empty() && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '$' || extra.contains(c))
    };
    match mark {
        Mark::Grammar | Mark::Str | Mark::Code => true,
        // The grammar of templates has `` ``` ``.
        Mark::Bytes => !text.is_empty() && !text.contains('`'),
        Mark::Clause | Mark::Title => !text.contains(['"', '<', ' ']),
        Mark::Alias | Mark::FieldOf | Mark::FieldOfEntity => named(""),
        // `[[internal state]]` and `[[pending_map]]` (WebGPU §5) have two words.
        Mark::Field => named("%.@ _") && !text.starts_with([' ', '_']) && !text.ends_with([' ', '_']),
        // Between the bars of a table there is a space on each side.
        Mark::Nonterminal => named("[],?~+ _") && !text.starts_with(' '),
        Mark::Enum => named("-+ "),
        Mark::Intrinsic => named("._[] "),
        Mark::Bold => {
            !text.is_empty() && !text.starts_with([' ', '"']) && text.len() < 60 && !text.contains(['<', '|'])
        }
        Mark::Number | Mark::BigInt | Mark::Entity | Mark::Raw => false,
    }
}

fn token(rest: &str) -> (Kind, usize) {
    for (mark, open, close) in MARKS {
        let Some(inner) = rest.strip_prefix(open) else { continue };
        let Some(end) = closing(inner, *mark, close) else { continue };
        let text = &inner[..end];
        if !fits(*mark, text) {
            continue;
        }
        let len = open.len() + end + close.len();
        if *mark == Mark::Code && text.contains("&gt;") {
            return (Kind::Marked(Mark::Entity, Mark::Entity.unescape(text)), len);
        }
        let text = &mark.unescape(text);
        if *mark == Mark::Str && Mark::Str.wrap(text) != rest[..len] && Mark::Raw.wrap(text) == rest[..len] {
            return (Kind::Marked(Mark::Raw, text.to_string()), len);
        }
        if *mark == Mark::Bold {
            for (suffix, numeric) in [("<sub>𝔽</sub>", Mark::Number), ("<sub>ℤ</sub>", Mark::BigInt)] {
                if rest[len..].starts_with(suffix) {
                    return (Kind::Marked(numeric, text.to_string()), len + suffix.len());
                }
            }
        }
        return (Kind::Marked(*mark, text.to_string()), len);
    }
    let plain = |len: usize| (Kind::Plain(rest[..len].to_string()), len);
    // A reference to another clause is one token with what it holds.
    if rest.starts_with("<emu-xref")
        && let Some(end) = rest.find("</emu-xref>")
    {
        return plain(end + "</emu-xref>".len());
    }
    if rest.starts_with('<')
        && rest[1..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '/')
        && let Some(end) = rest.find('>')
    {
        return plain(end + 1);
    }
    if rest.starts_with('&')
        && let Some(end) = rest.find(';')
        && rest[1..end].chars().all(|c| c.is_ascii_alphanumeric())
    {
        return plain(end + 1);
    }
    let first = rest.chars().next().expect("a token starts here");
    if first.is_ascii_digit() {
        let mut len = rest.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(rest.len());
        if let Some(fraction) = rest[len..].strip_prefix('.')
            && fraction.starts_with(|c: char| c.is_ascii_digit())
        {
            len += 1 + fraction.find(|c: char| !c.is_ascii_digit()).unwrap_or(fraction.len());
        }
        return plain(len);
    }
    if first.is_alphabetic() || first == '$' {
        return plain(word_length(rest));
    }
    if rest.starts_with("'s") && !rest[2..].starts_with(|c: char| c.is_alphanumeric()) {
        return plain(2);
    }
    if rest.starts_with("...") {
        return plain(3);
    }
    plain(first.len_utf8())
}

/// The length of a word: letters and digits, with `-`, `'` and `::` inside, and with a `.` in a name such as `Temporal.PlainDate`. In
/// `this.name` and `$x.width` the dot is a token, and so is a `'s` at the end.
fn word_length(rest: &str) -> usize {
    let mut len = 0;
    loop {
        let part = &rest[len..];
        let start = usize::from(part.starts_with('$'));
        len += start
            + part[start..].find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(part.len() - start);
        let after = &rest[len..];
        let joins = |mark: &str| {
            after.strip_prefix(mark).is_some_and(|more| more.starts_with(|c: char| c.is_alphabetic()))
        };
        if after.starts_with("'s") && !after[2..].starts_with(|c: char| c.is_alphanumeric()) {
            return len;
        }
        let is_name = rest.starts_with(|c: char| c.is_uppercase());
        // `Date-Time`, `doesn't`, `Temporal.PlainDate`
        if joins("-") || joins("'") || joins("’") || is_name && joins(".") {
            len += after.chars().next().expect("a mark").len_utf8();
        } else if joins("::") {
            len += 2;
        } else if after.starts_with("/Of") {
            // `ForIn/OfHeadEvaluation`
            len += 1;
        } else {
            return len;
        }
    }
}

/// Where a mark closes. A String value may hold `\"`, and a code text may hold `*`.
fn closing(inner: &str, mark: Mark, close: &str) -> Option<usize> {
    match mark {
        Mark::Str => {
            let mut from = 0;
            loop {
                let end = from + inner[from..].find(close)?;
                // `*"\"*`: the text can end in a backslash of its own (`"\\"`).
                let slashes = inner[..end].len() - inner[..end].trim_end_matches('\\').len();
                if slashes % 2 == 0 {
                    return Some(end);
                }
                from = end + 1;
            }
        }
        _ => inner.find(close),
    }
}

impl Token {
    /// The token as `spec.html` writes it, without the space before it.
    pub fn text(&self) -> String {
        match &self.kind {
            Kind::Plain(text) => text.clone(),
            Kind::Marked(mark, text) => mark.wrap(text),
        }
    }
}

/// The line the tokens came from, when it had single spaces.
pub fn untokenize(tokens: &[Token]) -> String {
    let mut out = String::new();
    for token in tokens {
        if token.space && !out.is_empty() {
            out.push(' ');
        }
        out.push_str(&token.text());
    }
    out
}

/// The words with which a text says what must be (RFC 2119).
const ASKS: &[&str] = &["must", "shall", "should", "may", "required", "recommended", "optional"];

/// Whether a sentence says what must be.
pub fn asks(sentence: &str) -> bool {
    sentence
        .split(|c: char| !c.is_ascii_alphabetic())
        .any(|word| ASKS.contains(&word.to_ascii_lowercase().as_str()))
}

/// The sentences of a step, each with a capital letter after a full stop, or after one in parentheses: “(See below.) Return.”
pub fn sentences(text: &Text) -> Vec<Text> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut quoted = false;
    let bytes = text.as_bytes();
    for (i, c) in text.char_indices() {
        quoted ^= c == '`' || c == '"';
        let end = i + 1 + usize::from(bytes.get(i + 1) == Some(&b')'));
        let ends = c == '.' && !quoted && bytes.get(end) == Some(&b' ');
        let starts = ends
            && text[end + 1..]
                .starts_with(|c: char| c.is_ascii_uppercase() || c == '_' || c == '`' || c == '(');
        // “i.e. ”, “e.g. ”, “vs. ”
        let short = text[..i].ends_with("i.e")
            || text[..i].ends_with("e.g")
            || text[..i].ends_with("vs")
            || text[..i].ends_with("etc");
        if starts && !short {
            out.push(text.slice(start, end).trimmed());
            start = end + 1;
        }
    }
    out.push(text.slice(start, text.len()).trimmed());
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(text: &str) -> Vec<Kind> {
        tokens(text).into_iter().map(|t| t.kind).collect()
    }

    /// spec 020 FR1: a sentence ends where the next one starts, in parentheses too. Code, a string and “e.g.” have full stops that end none.
    #[test]
    fn sentences_end_at_a_full_stop() {
        for (text, expected) in [
            ("Do it. _x_ is 1. Return.", &["Do it.", "_x_ is 1.", "Return."][..]),
            ("(See below.) Insert it.", &["(See below.)", "Insert it."]),
            ("Do it (see below). Return.", &["Do it (see below).", "Return."]),
            ("Take `a. B` or \"c. D\", e.g. A.", &["Take `a. B` or \"c. D\", e.g. A."]),
        ] {
            let found: Vec<String> = sentences(&text.into()).iter().map(ToString::to_string).collect();
            assert_eq!(found, expected);
        }
    }

    /// spec 010 FR3: a line of the standard is its tokens, and nothing is lost.
    #[test]
    fn tokens_put_together_give_the_line() {
        for line in [
            "If _x_ is a Number and _y_ is a String, return ! IsLooselyEqual(_x_, ! ToNumber(_y_)).",
            r#"Return « *"\*default\*"* »."#,
            "If ℝ(_len_) > 2<sup>53</sup> - 1, throw a *TypeError* exception.",
            "Return ? <emu-meta effects=\"user-code\">_O_.[[Get]](_P_, _O_)</emu-meta>.",
            "If _n_ &lt; *+0*<sub>𝔽</sub>, set _callerContext_'s Realm to 0.5 × _y_.",
            "Let _y_ be the string-concatenation of *\"-\"* and Number::toString(-_x_, _radix_).",
            "If |Statement| is <emu-grammar>Statement : LabelledStatement</emu-grammar>, return `super`.",
            "Assert: _x_ is not ~key+value~ (see <emu-xref href=\"#sec-a\"></emu-xref>).",
            "Let _this_ be _x_.[[&lt;_n_>]] or _x_.[[&lt;_this_&gt;]].",
        ] {
            assert_eq!(untokenize(&tokens(line)), line);
        }
    }

    /// spec 010 FR3, spec 020 FR1: the parts of a published paragraph are found again in what is put together from them, and words of ours are not.
    #[test]
    fn a_text_knows_where_its_words_were_published() {
        let paragraph = Text::marked("If ⟦_x_⟧(#x) is null, then return.").published(vec![7]);
        let start = paragraph.find("_x_").expect("there");
        let text = Text::of(&[&"Otherwise, if ", &paragraph.slice(start, start + "_x_ is null".len()), &":"]);
        assert_eq!((&*text, text.links().len()), ("Otherwise, if _x_ is null:", 1));
        let runs: Vec<(usize, usize, usize)> =
            text.runs().iter().map(|run| (run.start, run.end, run.at)).collect();
        assert_eq!(runs, [(14, 25, start)]);
        assert_eq!(text.runs()[0].of.from, [7]);
        assert!(text.again().runs().is_empty() && text.nothing().runs().len() == 1);
        // Two texts are the same when their words and links are, wherever they were published.
        assert_eq!(text.again(), text);
    }

    /// spec 010 FR3: marks hold names and values; everything else is plain.
    #[test]
    fn marks_and_plain_tokens() {
        let plain = |s: &str| Kind::Plain(s.to_string());
        let marked = |m: Mark, s: &str| Kind::Marked(m, s.to_string());
        assert_eq!(
            kinds("_x_'s [[Value]] is *+0*<sub>𝔽</sub>."),
            vec![
                marked(Mark::Alias, "x"),
                plain("'s"),
                marked(Mark::Field, "Value"),
                plain("is"),
                marked(Mark::Number, "+0"),
                plain("."),
            ]
        );
        assert_eq!(
            kinds("realm's (a::b)"),
            vec![plain("realm"), plain("'s"), plain("("), plain("a::b"), plain(")")]
        );
        // A name can have a dot in it. Behind a variable or a word it is a token: “set this.message to _message_” (WebGPU §10).
        assert_eq!(
            kinds("Temporal.PlainDate this.name _x_.width."),
            ["Temporal.PlainDate", "this", ".", "name", "", ".", "width", "."].map(|word| match word {
                "" => marked(Mark::Alias, "x"),
                word => plain(word),
            })
        );
        // The field that an alias names (ECMA-402 §5), and an alias that has the name of the *this* value: `this_` in the notation.
        assert_eq!(
            kinds("_x_.[[&lt;_n_>]] _this_"),
            vec![
                marked(Mark::Alias, "x"),
                plain("."),
                marked(Mark::FieldOf, "n"),
                marked(Mark::Alias, "this_")
            ]
        );
        assert_eq!(
            kinds("2<sup>32</sup> × ~a~"),
            vec![
                plain("2"),
                plain("<sup>"),
                plain("32"),
                plain("</sup>"),
                plain("×"),
                marked(Mark::Enum, "a"),
            ]
        );
    }
}
