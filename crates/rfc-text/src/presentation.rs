//! TLS's presentation language (RFC 9846, 3; RFC 5246, 4): the structures, enumerations, types and constants that an RFC defines in it.
//!
//! What is read is printed again, and that has to be the text (`Block::print`): every name, number and sign is in what was read, in its
//! place. Between them stand the spaces and the comments of the text, which are kept apart. The texts leave out a semicolon or a comma
//! here and there, where nobody can doubt what is meant; that one is missing is a part of what was read.

use std::ops::Range;

use anyhow::{Context as _, Result, bail, ensure};

use crate::pages::Paragraph;
use crate::sections::Section;

/// A number as the text writes it: `255`, `0x0303`, `2^16-1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Number {
    pub value: u64,
    written: Vec<String>,
}

/// How long something is: a number, or what the text calls it, `TLSPlaintext.length`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Size {
    Number(Number),
    Name(String),
}

/// What stands behind a name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Length {
    /// `[32]`
    Fixed(Size),
    /// `<2..2^16-2>`, and `<2^16-1>` in one place that an erratum corrects.
    Between(Option<Size>, Size),
}

/// `= 0x0303`, `= { 254, 253 }`, `= application_data`, `= "tls13 " + Label`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Number(Number),
    Numbers(Vec<Number>),
    Name(String),
    /// A string and what follows it.
    Text(String, String),
}

/// One element of an enumeration, `client_hello(1)`, a range of them, `private_use(0xFE00..0xFFFF)`, a number without a name, `(255)`, or
/// `...` for those that stand elsewhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Element {
    pub name: Option<String>,
    pub first: Option<Number>,
    /// The end of a range.
    pub last: Option<Number>,
    /// What the comments behind it and above it say.
    pub comment: Option<String>,
    pub above: Vec<String>,
    has_comma: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Named(String),
    /// `struct { … }`, and `opaque { … }` in one example.
    Structure(String, Vec<Member>),
    Enumeration(Vec<Element>),
}

/// A field of a structure; a type or a constant when it stands alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    /// `digitally-signed`, `aead-ciphered` and the like.
    pub operation: Option<String>,
    pub of: Type,
    /// None in the arm of a variant that has only a type, `case client_hello: ClientHello;`, and where nobody needs a name.
    pub name: Option<String>,
    /// The other names of `uint8 major, minor;`.
    pub more: Vec<String>,
    pub length: Option<Length>,
    pub value: Option<Value>,
    /// What the comments behind it and above it say.
    pub comment: Option<String>,
    pub above: Vec<String>,
    has_end: bool,
}

/// `select (Handshake.msg_type) { case client_hello: …; … } body;`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Select {
    pub on: String,
    pub cases: Vec<Case>,
    pub name: Option<String>,
    /// What the comments behind the last case say.
    pub below: Vec<String>,
    has_end: bool,
}

/// `case dhe_dss: case dhe_rsa: …`, `case ed25519,ed448: …`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    /// The values that it is for. Those in one list have a comma between them.
    labels: Vec<Vec<Label>>,
    pub members: Vec<Member>,
    /// What the comments before it and behind its labels say.
    pub comments: Vec<String>,
}

/// A value of the selector, by its name or its number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Label {
    Name(String),
    Number(Number),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Member {
    Field(Field),
    Select(Select),
    /// `...`: others stand elsewhere.
    Others(String),
}

impl Number {
    /// As the text writes it.
    pub fn shown(&self) -> String {
        self.written.concat()
    }
}

impl Case {
    pub fn labels(&self) -> impl Iterator<Item = &Label> {
        self.labels.iter().flatten()
    }

    /// The case for some of its values, if there are any.
    pub fn only(&self, is: impl Fn(&Label) -> bool) -> Option<Case> {
        let kept = |labels: &Vec<Label>| labels.iter().filter(|label| is(label)).cloned().collect::<Vec<_>>();
        let labels: Vec<Vec<Label>> =
            self.labels.iter().map(kept).filter(|labels| !labels.is_empty()).collect();
        (!labels.is_empty()).then(|| Case { labels, ..self.clone() })
    }
}

impl Member {
    /// What it defines.
    pub fn name(&self) -> Option<&str> {
        match self {
            Member::Field(field) => field.name.as_deref(),
            Member::Select(select) => select.name.as_deref(),
            Member::Others(_) => None,
        }
    }
}

/// Definitions that stand together in a text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub members: Vec<Member>,
    /// What stands behind them and is not in this language.
    pub rest: String,
    /// The spaces and comments before each sign, and those at the end.
    between: Vec<String>,
}

/// A word, a number or a sign, with what stands before it.
#[derive(Clone, Debug)]
struct Token {
    text: String,
    before: String,
    place: Range<usize>,
}

const SIGNS: &str = "{}()[]<>,;:=^-+";

/// What the text does with the bytes of a part of a structure (RFC 5246, 4.7).
const OPERATIONS: [&str; 5] =
    ["digitally-signed", "stream-ciphered", "block-ciphered", "aead-ciphered", "public-key-encrypted"];

/// The words and signs of a text up to one that is none of this language, and where that is.
fn tokens(text: &str) -> (Vec<Token>, usize) {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let (mut at, mut start) = (0, 0);
    while at < bytes.len() {
        let rest = &text[at..];
        if rest.starts_with(|c: char| c.is_ascii_whitespace()) {
            at += 1;
            continue;
        }
        if rest.starts_with("/*") {
            let Some(end) = rest.find("*/") else { break };
            at += end + 2;
            continue;
        }
        if rest.starts_with("//") {
            at += rest.find('\n').unwrap_or(rest.len());
            continue;
        }
        let Some(length) = token(rest) else { break };
        let place = at..at + length;
        found.push(Token {
            text: text[place.clone()].to_string(),
            before: text[start..at].to_string(),
            place,
        });
        at += length;
        start = at;
    }
    (found, start)
}

/// How long the token is that a text begins with.
fn token(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let first = *bytes.first()?;
    let count = |from: usize, is: fn(&u8) -> bool| bytes[from..].iter().take_while(|b| is(b)).count();
    if first == b'.' {
        return Some(count(0, |b| *b == b'.')).filter(|dots| *dots > 1);
    }
    if first == b'"' {
        return text[1..].find('"').map(|end| end + 2);
    }
    if SIGNS.as_bytes().contains(&first) {
        return Some(1);
    }
    if !first.is_ascii_alphanumeric() {
        return None;
    }
    let is_of_word = |b: &u8| b.is_ascii_alphanumeric() || *b == b'_';
    let mut length = count(0, is_of_word);
    if bytes[..length].iter().all(u8::is_ascii_digit) || text.starts_with("0x") {
        return Some(length);
    }
    // `ASN.1Cert`, `Handshake.msg_type`, `digitally-signed`.
    while let Some(sign) = bytes.get(length).filter(|b| matches!(b, b'.' | b'-')) {
        let more = count(length + 1, is_of_word);
        let is_operation = || OPERATIONS.iter().any(|name| name.starts_with(&text[..length + 1 + more]));
        if more == 0 || *sign == b'-' && !is_operation() {
            break;
        }
        length += 1 + more;
    }
    Some(length)
}

/// What the comments in some space say: the one that stands behind something, in its line or further to the right than what follows, and those in
/// the lines below it.
fn comments(space: &str) -> (Option<String>, Vec<String>) {
    let (mut behind, mut above) = (None, Vec::new());
    // At the end of a text nothing follows.
    let next = space.rsplit('\n').next().filter(|next| next.trim().is_empty()).map_or(0, str::len);
    let mut rest = space;
    let mut is_same_line = true;
    while let Some(at) = rest.find(['/', '\n']) {
        let start = &rest[at..];
        let end = if start.starts_with("/*") {
            start.find("*/").map_or(start.len(), |end| end + 2)
        } else if start.starts_with("//") {
            start.find('\n').unwrap_or(start.len())
        } else {
            1
        };
        let said = start[..end].trim_start_matches("/*").trim_start_matches("//").trim_end_matches("*/");
        let said = said.split_whitespace().collect::<Vec<_>>().join(" ");
        if start.starts_with('\n') {
            is_same_line = false;
        } else if behind.is_none() && above.is_empty() && (is_same_line || at > next) {
            behind = Some(said).filter(|said| !said.is_empty());
        } else if !said.is_empty() {
            above.push(said);
        }
        rest = &start[end..];
    }
    (behind, above)
}

struct Reader<'a> {
    tokens: &'a [Token],
    at: usize,
    /// What stands behind the last token.
    end: &'a str,
}

impl Reader<'_> {
    fn peek(&self, ahead: usize) -> &str {
        self.tokens.get(self.at + ahead).map_or("", |token| token.text.as_str())
    }

    fn next(&mut self) -> Result<String> {
        let token = self.tokens.get(self.at).context("it ends too early")?;
        self.at += 1;
        Ok(token.text.clone())
    }

    /// Whether the next token is this one, which is read then.
    fn has(&mut self, sign: &str) -> bool {
        let is_it = self.peek(0) == sign;
        self.at += usize::from(is_it);
        is_it
    }

    fn expect(&mut self, sign: &str) -> Result<()> {
        let found = self.next()?;
        ensure!(found == sign, "`{found}` where `{sign}` should be");
        Ok(())
    }

    fn is_name(text: &str) -> bool {
        text.starts_with(|c: char| c.is_ascii_alphanumeric()) && !Self::is_number(text)
    }

    fn is_number(text: &str) -> bool {
        !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) || text.starts_with("0x")
    }

    fn name(&mut self) -> Result<String> {
        let found = self.next()?;
        ensure!(Self::is_name(&found), "`{found}` where a name should be");
        Ok(found)
    }

    /// What is said behind the last token.
    fn comment(&self) -> Option<String> {
        comments(self.tokens.get(self.at).map_or(self.end, |token| &token.before)).0
    }

    /// Everything that is said before the next token.
    fn all_comments(&self) -> Vec<String> {
        let (behind, above) = comments(self.tokens.get(self.at).map_or(self.end, |token| &token.before));
        behind.into_iter().chain(above).collect()
    }

    /// What is said above the next one.
    fn above(&self) -> Vec<String> {
        let (behind, above) = comments(self.tokens.get(self.at).map_or(self.end, |token| &token.before));
        // At the beginning nothing is before it.
        behind.filter(|_| self.at == 0).into_iter().chain(above).collect()
    }

    fn number(&mut self) -> Result<Number> {
        let mut written = vec![self.next()?];
        let mut value = plain(&written[0])?;
        if self.peek(0) == "^" {
            written.push(self.next()?);
            written.push(self.next()?);
            let power = u32::try_from(plain(&written[2])?)?;
            value = value.checked_pow(power).context("a number with more than 64 bits")?;
            if self.peek(0) == "-" {
                written.push(self.next()?);
                written.push(self.next()?);
                value = value.checked_sub(plain(&written[4])?).context("a number below 0")?;
            }
        }
        Ok(Number { value, written })
    }

    fn size(&mut self) -> Result<Size> {
        if Self::is_name(self.peek(0)) {
            Ok(Size::Name(self.name()?))
        } else {
            Ok(Size::Number(self.number()?))
        }
    }

    fn length(&mut self) -> Result<Option<Length>> {
        if self.has("[") {
            let size = self.size()?;
            self.expect("]")?;
            return Ok(Some(Length::Fixed(size)));
        }
        if !self.has("<") {
            return Ok(None);
        }
        let first = self.size()?;
        let length = if self.has("..") {
            Length::Between(Some(first), self.size()?)
        } else {
            Length::Between(None, first)
        };
        self.expect(">")?;
        Ok(Some(length))
    }

    fn value(&mut self) -> Result<Option<Value>> {
        if !self.has("=") {
            return Ok(None);
        }
        if self.has("{") {
            let mut numbers = vec![self.number()?];
            while self.has(",") {
                numbers.push(self.number()?);
            }
            self.expect("}")?;
            return Ok(Some(Value::Numbers(numbers)));
        }
        if self.peek(0).starts_with('"') {
            let text = self.next()?;
            self.expect("+")?;
            return Ok(Some(Value::Text(text, self.name()?)));
        }
        let is_name = Self::is_name(self.peek(0));
        Ok(Some(if is_name { Value::Name(self.name()?) } else { Value::Number(self.number()?) }))
    }

    /// The elements of an enumeration, behind its first brace and with the last one.
    fn elements(&mut self) -> Result<Vec<Element>> {
        let mut found = Vec::new();
        while !self.has("}") {
            let above = self.above();
            let mut element =
                Element { name: None, first: None, last: None, comment: None, above, has_comma: false };
            if self.peek(0) != "(" {
                // `2^9(1)` has a name that is a number.
                let is_number = Self::is_number(self.peek(0));
                element.name = Some(if is_number { self.number()?.written.concat() } else { self.next()? });
                let name = element.name.as_deref().unwrap_or_default();
                let is_one = is_number || Self::is_name(name) || name.bytes().all(|b| b == b'.');
                ensure!(is_one, "`{name}` where an element should be");
            }
            if self.has("(") {
                element.first = Some(self.number()?);
                if self.has("..") {
                    element.last = Some(self.number()?);
                }
                self.expect(")")?;
            }
            element.has_comma = self.has(",");
            element.comment = self.comment();
            found.push(element);
        }
        // What is said below the last one.
        if let (Some(last), Some(brace)) = (found.last_mut(), self.tokens.get(self.at - 1)) {
            last.above.extend(comments(&brace.before).1);
        }
        Ok(found)
    }

    fn members(&mut self) -> Result<Vec<Member>> {
        let mut found = Vec::new();
        while !matches!(self.peek(0), "}" | "case" | "") {
            found.push(self.member()?);
        }
        Ok(found)
    }

    fn member(&mut self) -> Result<Member> {
        if self.peek(0).starts_with("..") {
            return Ok(Member::Others(self.next()?));
        }
        if self.has("select") {
            self.expect("(")?;
            let on = self.name()?;
            self.expect(")")?;
            self.expect("{")?;
            let mut cases = Vec::new();
            let mut below = self.all_comments();
            while !self.has("}") {
                let (mut labels, mut said) = (Vec::new(), std::mem::take(&mut below));
                while self.has("case") {
                    let mut own = vec![self.label()?];
                    while self.has(",") {
                        own.push(self.label()?);
                    }
                    self.expect(":")?;
                    labels.push(own);
                    said.extend(self.comment());
                }
                ensure!(!labels.is_empty(), "`{}` where a case should be", self.peek(0));
                cases.push(Case { labels, members: self.members()?, comments: said });
                below = self.above();
            }
            let all: Vec<&Label> = cases.iter().flat_map(Case::labels).collect();
            let twice = all.iter().enumerate().find(|(i, label)| all[..*i].contains(label));
            ensure!(twice.is_none(), "two cases for {twice:?}");
            let name = Self::is_name(self.peek(0)).then(|| self.name()).transpose()?;
            let has_end = self.has(";");
            below.extend(self.comment());
            return Ok(Member::Select(Select { on, cases, name, below, has_end }));
        }
        let above = self.above();
        let operation = OPERATIONS.contains(&self.peek(0)).then(|| self.next()).transpose()?;
        let of = match (self.peek(0), self.peek(1)) {
            ("struct" | "opaque", "{") => {
                let word = self.next()?;
                self.expect("{")?;
                let members = self.members()?;
                self.expect("}")?;
                Type::Structure(word, members)
            }
            ("enum", "{") => {
                self.at += 2;
                Type::Enumeration(self.elements()?)
            }
            _ => Type::Named(self.name()?),
        };
        // `select … } body; } Handshake;` has a name behind each, and an arm of a variant can have only a type.
        let name = Self::is_name(self.peek(0)).then(|| self.name()).transpose()?;
        let mut more = Vec::new();
        while name.is_some() && self.has(",") {
            more.push(self.name()?);
        }
        let length = self.length()?;
        let value = self.value()?;
        let has_end = self.has(";");
        // The last field can be without its end, and one in the middle where a value makes it clear.
        let is_plain = matches!(of, Type::Named(_));
        let is_last = name.is_some() && (self.peek(0) == "}" || value.is_some());
        ensure!(!is_plain || has_end || is_last, "`{}` where `;` should be", self.peek(0));
        Ok(Member::Field(Field {
            operation,
            of,
            name,
            more,
            length,
            value,
            comment: self.comment(),
            above,
            has_end,
        }))
    }

    fn label(&mut self) -> Result<Label> {
        let is_name = Self::is_name(self.peek(0));
        Ok(if is_name { Label::Name(self.name()?) } else { Label::Number(self.number()?) })
    }
}

/// `255`, `0x0303`
fn plain(text: &str) -> Result<u64> {
    let read = match text.strip_prefix("0x") {
        Some(digits) => u64::from_str_radix(digits, 16),
        None => text.parse(),
    };
    read.with_context(|| format!("`{text}` where a number should be"))
}

/// Everything that was read, in the order of the text.
#[derive(Default)]
struct Printer(Vec<String>);

impl Printer {
    fn put(&mut self, text: &str) {
        self.0.push(text.to_string());
    }

    fn end(&mut self, has: bool, sign: &str) {
        if has {
            self.put(sign);
        }
    }

    fn number(&mut self, number: &Number) {
        self.0.extend(number.written.iter().cloned());
    }

    fn size(&mut self, size: &Size) {
        match size {
            Size::Number(number) => self.number(number),
            Size::Name(name) => self.put(name),
        }
    }

    fn members(&mut self, members: &[Member]) {
        members.iter().for_each(|member| self.member(member));
    }

    fn member(&mut self, member: &Member) {
        match member {
            Member::Others(dots) => self.put(dots),
            Member::Field(field) => self.field(field),
            Member::Select(select) => {
                ["select", "(", &select.on, ")", "{"].iter().for_each(|text| self.put(text));
                for case in &select.cases {
                    for labels in &case.labels {
                        self.put("case");
                        for (i, label) in labels.iter().enumerate() {
                            self.end(i > 0, ",");
                            match label {
                                Label::Name(name) => self.put(name),
                                Label::Number(number) => self.number(number),
                            }
                        }
                        self.put(":");
                    }
                    self.members(&case.members);
                }
                self.put("}");
                select.name.iter().for_each(|name| self.put(name));
                self.end(select.has_end, ";");
            }
        }
    }

    fn field(&mut self, field: &Field) {
        field.operation.iter().for_each(|operation| self.put(operation));
        match &field.of {
            Type::Named(name) => self.put(name),
            Type::Structure(word, members) => {
                self.put(word);
                self.put("{");
                self.members(members);
                self.put("}");
            }
            Type::Enumeration(elements) => {
                self.put("enum");
                self.put("{");
                elements.iter().for_each(|element| self.element(element));
                self.put("}");
            }
        }
        field.name.iter().for_each(|name| self.put(name));
        field.more.iter().for_each(|name| [",", name].iter().for_each(|text| self.put(text)));
        match &field.length {
            None => {}
            Some(Length::Fixed(size)) => {
                self.put("[");
                self.size(size);
                self.put("]");
            }
            Some(Length::Between(first, last)) => {
                self.put("<");
                if let Some(first) = first {
                    self.size(first);
                    self.put("..");
                }
                self.size(last);
                self.put(">");
            }
        }
        if let Some(value) = &field.value {
            self.put("=");
            match value {
                Value::Number(number) => self.number(number),
                Value::Name(name) => self.put(name),
                Value::Text(text, name) => [text, "+", name].iter().for_each(|text| self.put(text)),
                Value::Numbers(numbers) => {
                    self.put("{");
                    for (i, number) in numbers.iter().enumerate() {
                        self.end(i > 0, ",");
                        self.number(number);
                    }
                    self.put("}");
                }
            }
        }
        self.end(field.has_end, ";");
    }

    fn element(&mut self, element: &Element) {
        if let Some(name) = &element.name {
            // `2^9` is three signs.
            let parts = name.split_once('^');
            match parts {
                Some((base, power)) => [base, "^", power].iter().for_each(|text| self.put(text)),
                None => self.put(name),
            }
        }
        if let Some(first) = &element.first {
            self.put("(");
            self.number(first);
            if let Some(last) = &element.last {
                self.put("..");
                self.number(last);
            }
            self.put(")");
        }
        self.end(element.has_comma, ",");
    }
}

impl Block {
    /// The definitions that a text begins with, and what stands behind them.
    pub fn read(text: &str) -> Result<Block> {
        let (tokens, end) = tokens(text);
        let mut reader = Reader { tokens: &tokens, at: 0, end: &text[end..] };
        let mut members = Vec::new();
        // Behind a definition there can be something that is none.
        let mut done = 0;
        let mut stop = None;
        while done < tokens.len() {
            match reader.member() {
                Ok(member) => members.push(member),
                Err(why) => {
                    stop = Some(why);
                    break;
                }
            }
            done = reader.at;
        }
        if members.is_empty() {
            return Err(stop.unwrap_or_else(|| anyhow::anyhow!("nothing in this language")));
        }
        let last = if done < tokens.len() { tokens[done - 1].place.end } else { end };
        // The comments at the end belong to it, but for those before something else.
        let mut between: Vec<String> = tokens[..done].iter().map(|token| token.before.clone()).collect();
        let behind = &text[last..];
        let is_all = done == tokens.len() && self::tokens(behind).0.is_empty() && only_comments(behind);
        between.push(if is_all { behind.to_string() } else { String::new() });
        let rest = if is_all { String::new() } else { behind.to_string() };
        if let Some(why) = stop
            && ["struct", "enum", "select"]
                .iter()
                .any(|word| tokens[done..].iter().any(|token| token.text == *word))
        {
            return Err(why
                .context(format!("behind `{}`", text[..last].trim_end().rsplit('\n').next().unwrap_or(""))));
        }
        let block = Block { members, rest, between };
        let all = block.between.iter().flat_map(|space| {
            let (behind, above) = comments(space);
            behind.into_iter().chain(above)
        });
        let (mut all, mut kept): (Vec<String>, Vec<String>) = (all.collect(), said(&block.members));
        all.sort_unstable();
        kept.sort_unstable();
        ensure!(all == kept, "of the comments {all:?} these are read: {kept:?}");
        let printed = block.print();
        if let Some((read, line)) = printed.lines().zip(text.lines()).find(|(read, line)| read != line) {
            bail!("`{line}` was read as `{read}`");
        }
        ensure!(printed == text, "the text was read as `{printed}`");
        Ok(block)
    }

    /// The words and signs of some definitions, without the comments.
    pub fn words(members: &[Member]) -> Vec<String> {
        let mut printer = Printer::default();
        printer.members(members);
        printer.0
    }

    /// The text again, from what was read.
    pub fn print(&self) -> String {
        let mut printer = Printer::default();
        printer.members(&self.members);
        let mut out = String::new();
        for (i, before) in self.between.iter().enumerate() {
            out += before;
            out += printer.0.get(i).map_or("", String::as_str);
        }
        // What has more signs than the text shows them.
        printer.0.iter().skip(self.between.len()).for_each(|text| out += text);
        out + &self.rest
    }
}

/// What all comments of some definitions say.
pub fn said(members: &[Member]) -> Vec<String> {
    let mut found = Vec::new();
    for member in members {
        match member {
            Member::Others(_) => {}
            Member::Select(select) => {
                for case in &select.cases {
                    found.extend(case.comments.iter().cloned());
                    found.extend(said(&case.members));
                }
                found.extend(select.below.iter().cloned());
            }
            Member::Field(field) => {
                found.extend(field.above.iter().chain(&field.comment).cloned());
                match &field.of {
                    Type::Named(_) => {}
                    Type::Structure(_, members) => found.extend(said(members)),
                    Type::Enumeration(elements) => {
                        found.extend(
                            elements.iter().flat_map(|own| own.above.iter().chain(&own.comment)).cloned(),
                        );
                    }
                }
            }
        }
    }
    found
}

/// Whether a place of a text of definitions is in a comment.
pub fn is_comment(lines: &[String], line: usize, column: usize) -> bool {
    let text = lines.join("\n");
    let at = lines[..line].iter().map(|line| line.len() + 1).sum::<usize>() + column;
    let mut from = 0;
    while let Some(start) =
        [text[from..].find("/*"), text[from..].find("//")].into_iter().flatten().min().map(|n| from + n)
    {
        let is_line = text[start..].starts_with("//");
        let end =
            if is_line { text[start..].find('\n') } else { text[start + 2..].find("*/").map(|end| end + 4) };
        from = end.map_or(text.len(), |end| start + end);
        if start <= at && at < from {
            return true;
        }
    }
    false
}

/// Whether a text of definitions says the same without this line, or with it in another place: `...` only says that there are others
/// elsewhere.
pub fn is_others(line: &str) -> bool {
    let dots = line.trim().trim_end_matches(',');
    dots.len() > 1 && dots.bytes().all(|b| b == b'.')
}

/// Whether nothing depends on the order of two lines of definitions, the one with the number `n` and the next one: "the elements of the
/// enumerated are not ordered" (RFC 9846, 3.5), and neither are the cases of a variant, whole definitions, and comments.
pub fn is_unordered(lines: &[String], n: usize) -> bool {
    let is_free = |n: usize| {
        let own = tokens(&lines[n]).0;
        let (before, _) = tokens(&lines[..n].join("\n"));
        // What is open at the beginning of the line.
        let mut open = Vec::new();
        for (i, token) in before.iter().enumerate() {
            match token.text.as_str() {
                "{" => open.push(i.checked_sub(1).map_or("", |i| before[i].text.as_str())),
                "}" => drop(open.pop()),
                _ => {}
            }
        }
        let text = |i: usize| own.get(i).map_or("", |token| token.text.as_str());
        let last = text(own.len().wrapping_sub(1));
        let count = |sign: &str| own.iter().filter(|token| token.text == sign).count();
        match open.last() {
            // `uint16 ProtocolVersion;`
            None => count("{") == count("}") && text(0) != "}" && (last == ";" || last == "}"),
            // `client_hello(1), server_hello(2),`, and `(255)` at the end.
            Some(&"enum") => text(0) != "}" && matches!(last, "," | ")"),
            // `case client_hello: ClientHello;`
            Some(&")") => text(0) == "case" && last == ";",
            Some(_) => false,
        }
    };
    let is_comment = |n: usize| tokens(&lines[n]).0.is_empty();
    // `case dhe_dss:` and `case dhe_rsa:` for one and the same.
    let is_label = |n: usize| {
        let own = tokens(&lines[n]).0;
        own.first().is_some_and(|token| token.text == "case")
            && own.last().is_some_and(|token| token.text == ":")
    };
    n + 1 < lines.len()
        && (is_comment(n)
            || is_comment(n + 1)
            || is_free(n) && is_free(n + 1)
            || is_label(n) && is_label(n + 1))
}

/// Whether a text has nothing but spaces and comments.
fn only_comments(text: &str) -> bool {
    let (found, _) = tokens(text);
    let mut rest = text.trim_start();
    while let Some(inside) = rest.strip_prefix("/*") {
        let Some((_, after)) = inside.split_once("*/") else { return false };
        rest = after.trim_start();
    }
    found.is_empty() && (rest.is_empty() || rest.starts_with("//"))
}

/// Definitions with the paragraphs that they stand in, and the line of the first one with which they begin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placed {
    pub paragraphs: Range<usize>,
    pub line: usize,
    pub block: Block,
}

/// The definitions of a section, but for paragraphs that are done. What looks like one and can not be read is an error.
pub fn blocks(section: &Section, is_done: impl Fn(usize) -> bool) -> Result<Vec<Placed>> {
    let paragraphs = &section.paragraphs;
    let mut found = Vec::new();
    let mut at = 0;
    while at < paragraphs.len() {
        let line = if is_done(at) { None } else { beginning(&paragraphs[at]) };
        let Some(line) = line else {
            let text = paragraphs[at].text();
            ensure!(is_done(at) || !is_about_one(&text), "{}: nobody reads\n{text}", section.name);
            at += 1;
            continue;
        };
        // An empty line can stand inside of a definition.
        let mut whole = paragraphs[at].lines[line..].join("\n");
        let mut end = at + 1;
        while depth(&whole) > 0 && end < paragraphs.len() {
            whole += "\n\n";
            whole += &paragraphs[end].text();
            end += 1;
        }
        let block = Block::read(&whole).with_context(|| format!("{}: in\n{whole}", section.name))?;
        found.push(Placed { paragraphs: at..end, line, block });
        at = end;
    }
    Ok(found)
}

/// Whether a text has the beginning of a structure or an enumeration, and is not about how they are written: `enum { e1(v1), … [[, (n)]] } Te;`.
fn is_about_one(text: &str) -> bool {
    ["struct {", "struct{", "enum {", "enum{"].iter().any(|sign| text.contains(sign)) && !text.contains("[[")
}

/// How many braces are open at the end of a text.
fn depth(text: &str) -> usize {
    tokens(text).0.iter().fold(0_usize, |depth, token| match token.text.as_str() {
        "{" => depth + 1,
        "}" => depth.saturating_sub(1),
        _ => depth,
    })
}

/// The line of a paragraph with which definitions begin: `struct {`, `enum {`, or `opaque Random[32];` and nothing that is no definition.
fn beginning(paragraph: &Paragraph) -> Option<usize> {
    // The language says of itself how it is written.
    if paragraph.text().contains("[[") {
        return None;
    }
    let is_structure = |line: usize| {
        let (tokens, _) = tokens(&paragraph.lines[line..].join("\n"));
        let is = |i: usize, what: &str| tokens.get(i).is_some_and(|token| token.text == what);
        let from = usize::from(tokens.first().is_some_and(|token| OPERATIONS.contains(&token.text.as_str())));
        (is(from, "struct") || is(from, "enum")) && is(from + 1, "{") || is(0, "select") && is(1, "(")
    };
    if is_structure(0) || is_list(&paragraph.text()) {
        return Some(0);
    }
    (1..paragraph.lines.len()).find(|line| is_structure(*line))
}

/// Whether a text is nothing but types and constants, each with its end: `uint16 ProtocolVersion;`.
fn is_list(text: &str) -> bool {
    let is_one = |member: &Member| match member {
        // One RFC has its constants without a semicolon.
        Member::Field(field) => {
            let has_end = field.has_end || matches!(field.value, Some(Value::Numbers(_)));
            field.name.is_some() && has_end && matches!(field.of, Type::Named(_))
        }
        _ => false,
    };
    Block::read(text).is_ok_and(|block| block.rest.is_empty() && block.members.iter().all(is_one))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sections::Rfc;

    /// One of everything, with what the texts leave out here and there.
    const ALL: &str = "\
uint16 ProtocolVersion;
opaque ASN.1Cert<1..2^24-1>;   /* a certificate */
CipherSuite TLS_AES_128_GCM_SHA256 = {0x13,0x01}
enum { hello(1), secret(0x02..0x04), 2^9(5), ..., (255) } Type;
enum { implicit, explicit } Encoding;
struct {
    // the first one
    uint8 major, minor;
    ProtocolVersion version = 0x0303;    /* TLS v1.2 */
    Type type = hello;
    opaque label<7..255> = \"tls13 \" + Label;
    digitally-signed struct {
        opaque hash[Hash.length];
    } signed;
    select (Message.type) {
        case hello: struct {};
        case 2,3: case secret:
            Finished;
            /* nothing more */
    } body;
    opaque rest[length]
} Message;";

    /// spec 069 FR1, spec 003 FR8: every name, number, sign and comment is in what was read, for the text is printed again from it.
    #[test]
    fn everything_of_the_language_is_read_and_printed() {
        let block = Block::read(ALL).unwrap();
        assert_eq!(block.print(), ALL);
        let names: Vec<Option<&str>> = block.members.iter().map(Member::name).collect();
        let expected =
            ["ProtocolVersion", "ASN.1Cert", "TLS_AES_128_GCM_SHA256", "Type", "Encoding", "Message"];
        assert_eq!(names, expected.map(Some));
        assert_eq!(said(&block.members), ["a certificate", "the first one", "TLS v1.2", "nothing more"]);
        let Member::Field(Field { of: Type::Structure(_, members), .. }) = &block.members[5] else {
            panic!()
        };
        let Member::Field(major) = &members[0] else { panic!() };
        assert_eq!((major.name.as_deref(), &major.more[..]), (Some("major"), &["minor".to_string()][..]));
        let Member::Select(select) = &members[5] else { panic!() };
        assert_eq!((select.on.as_str(), select.cases[1].labels().count()), ("Message.type", 3));
        let Member::Field(Field { of: Type::Enumeration(elements), .. }) = &block.members[3] else {
            panic!()
        };
        let numbers = elements.iter().map(|one| one.first.as_ref().map(|number| number.value));
        assert_eq!(numbers.collect::<Vec<_>>(), [Some(1), Some(2), Some(5), None, Some(255)]);
    }

    /// spec 069 FR1, spec 003 FR8: what is wrong in a definition is refused, and what stands behind one is kept apart.
    #[test]
    fn what_is_not_the_language_is_refused() {
        for (text, why) in [
            ("struct { uint8 a uint8 b; } T;", "where `;` should be"),
            ("struct { uint8 a; ] } T;", "where a name should be"),
            ("struct { select (a) { case b: C; case b: D; }; } T;", "two cases"),
            ("struct { uint8 a[2; } T;", "`;` where `]` should be"),
            ("struct { uint8 a; ", "it ends too early"),
            ("select (a) { C; } T;", "where a case should be"),
        ] {
            let found = format!("{:#}", Block::read(text).unwrap_err());
            assert!(found.contains(why), "{text}: {found}");
        }
        let block = Block::read("struct {} Empty;\n   hash = SHA(a + b);").unwrap();
        assert_eq!((block.members.len(), block.rest.trim()), (1, "hash = SHA(a + b);"));
    }

    fn section(text: &str) -> Section {
        Rfc::read(&format!("\n1.  Messages\n\n{text}\n")).sections.pop().unwrap()
    }

    /// spec 069 FR1, spec 003 FR8: definitions are found with empty lines in them and behind words of the text, and nothing that looks like one is passed
    /// over but what says how the language itself is written.
    #[test]
    fn definitions_are_found_where_they_stand() {
        let own = section(
            "   A message:\n\n   struct {\n\n     uint8 a;\n   } A;\n\n   It is defined as:\n   enum { b(1) } B;\n\n   \
             enum { e1(v1), ... , en(vn) [[, (n)]] } Te;",
        );
        let found = blocks(&own, |_| false).unwrap();
        let places: Vec<_> = found.iter().map(|one| (one.paragraphs.clone(), one.line)).collect();
        assert_eq!(places, [(1..3, 0), (3..4, 1)]);
        assert_eq!(blocks(&own, |i| i == 3).unwrap().len(), 1);
        let bad = section("   This one has a type struct { uint8 a; } A; in a sentence.");
        assert!(format!("{:#}", blocks(&bad, |_| false).unwrap_err()).contains("nobody reads"));
    }

    /// spec 069 FR1, spec 003 FR8: two lines can change places where the language has no order, and nowhere else.
    #[test]
    fn some_lines_have_no_order() {
        let lines: Vec<String> = ALL.lines().map(str::to_string).collect();
        let free: Vec<&str> =
            (0..lines.len()).filter(|n| is_unordered(&lines, *n)).map(|n| lines[n].trim()).collect();
        // Whole definitions, up to the first line of the structure; and what is beside a comment.
        assert_eq!(free[..4], ALL.lines().take(4).collect::<Vec<_>>()[..]);
        assert_eq!(free[4..], ["struct {", "// the first one", "Finished;", "/* nothing more */"]);
        let own: Vec<String> =
            "enum {\n  a(1),\n  b(2),\n  (255)\n} T;".lines().map(str::to_string).collect();
        assert_eq!((0..5).filter(|n| is_unordered(&own, *n)).collect::<Vec<_>>(), [1, 2]);
        assert!(is_others("  ...") && is_others("...,") && !is_others("  a(1),") && !is_others(","));
        assert!(is_comment(&lines, 6, 8) && is_comment(&lines, 1, 31) && !is_comment(&lines, 1, 0));
    }
}
