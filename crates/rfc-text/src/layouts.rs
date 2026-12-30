//! Fields that stand one after the other in packets and frames, in QUIC's notation (RFC 9000, 1.3), which the RFCs of HTTP/2 and HTTP/3
//! use too:
//!
//! ```text
//! STREAM Frame {
//!   Type (i) = 0x08..0x0f,
//!   Stream ID (i),
//!   [Offset (i)],
//!   [Length (i)],
//!   Stream Data (..),
//! }
//! ```
//!
//! What is read is printed again, and that has to be the text. A text has these to "summarize, not define, protocol elements": which field
//! says how long another one is, and when an optional one is there, it says in sentences.

use anyhow::{Context as _, Result, ensure};

use crate::pages::Paragraph;
use crate::phrases::number;

/// How long a field is, in bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extent {
    /// `(32)`
    Bits(u64),
    /// `(i)`: "holds an integer value using the variable-length encoding".
    Variable,
    /// `(8..32)`, `(8..)`, `(..2040)` and `(..)`: "any length from A to B".
    Between(Option<u64>, Option<u64>),
}

/// `= 0x06`, and `= 0x02..0x03`: each number as the text writes it, and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value {
    pub first: u64,
    pub last: Option<u64>,
    /// `= WT_CLOSE_SESSION`: a name, whose number the text says somewhere else. Until somebody has it, `first` is 0.
    pub name: Option<String>,
    written: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub extent: Extent,
    pub value: Option<Value>,
    /// `[Offset (i)]`
    pub is_optional: bool,
    /// `ACK Range (..) ...`: "repeated zero or more times".
    pub is_repeated: bool,
    /// `# Protected`, with the spaces before it.
    pub comment: Option<(usize, String)>,
    has_comma: bool,
    /// Whether an empty line stands before it.
    is_apart: bool,
}

/// A name and its fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Structure {
    pub name: String,
    pub fields: Vec<Field>,
    /// The lines that draw it, where it is drawn below a ruler of bits (`crate::drawings`).
    pub picture: Option<Vec<String>>,
}

impl Extent {
    fn read(text: &str) -> Result<Extent> {
        let bits = |text: &str| text.parse::<u64>().with_context(|| format!("`{text}` is no number of bits"));
        let end = |text: &str| if text.is_empty() { Ok(None) } else { bits(text).map(Some) };
        Ok(match text.split_once("..") {
            _ if text == "i" => Extent::Variable,
            Some((first, last)) => Extent::Between(end(first)?, end(last)?),
            None => Extent::Bits(bits(text)?),
        })
    }

    fn print(self) -> String {
        let end = |bits: Option<u64>| bits.map_or(String::new(), |bits| bits.to_string());
        match self {
            Extent::Bits(bits) => bits.to_string(),
            Extent::Variable => "i".into(),
            Extent::Between(first, last) => format!("{}..{}", end(first), end(last)),
        }
    }
}

impl Value {
    fn read(text: &str) -> Result<Value> {
        let (first, last) = match text.split_once("..") {
            Some((first, last)) => (first, Some(last)),
            None => (text, None),
        };
        let is_name = text.starts_with(|c: char| c.is_ascii_uppercase())
            && text.chars().all(|c| c.is_ascii_uppercase() || c == '_');
        if is_name {
            return Ok(Value { first: 0, last: None, name: Some(text.into()), written: text.into() });
        }
        let last = last.map(number).transpose()?;
        let value = Value { first: number(first)?, last, name: None, written: text.to_string() };
        ensure!(value.last.is_none_or(|last| value.first < last), "`{text}` is no range");
        Ok(value)
    }

    /// One number, as the text writes it.
    pub fn is(first: u64, written: String) -> Value {
        Value { first, last: None, name: None, written }
    }

    pub fn has(&self, number: u64) -> bool {
        self.first <= number && number <= self.last.unwrap_or(self.first)
    }
}

impl Field {
    /// One of another notation.
    pub fn new(name: String, extent: Extent, value: Option<Value>, is_repeated: bool) -> Field {
        let (is_optional, comment, has_comma, is_apart) = (false, None, false, false);
        Field { name, extent, value, is_optional, is_repeated, comment, has_comma, is_apart }
    }

    /// `[Offset (i)],`
    fn read(line: &str) -> Result<Field> {
        let (line, comment) = match line.split_once('#') {
            Some((before, said)) => {
                let field = before.trim_end();
                (field, Some((before.len() - field.len(), said.trim().to_string())))
            }
            None => (line, None),
        };
        let (line, has_comma) = line.strip_suffix(',').map_or((line, false), |line| (line, true));
        let (line, is_repeated) = line.strip_suffix(" ...").map_or((line, false), |line| (line, true));
        let inside = line.strip_prefix('[').and_then(|line| line.strip_suffix(']'));
        let (line, is_optional) = (inside.unwrap_or(line), inside.is_some());
        let (line, value) = match line.split_once(" = ") {
            Some((line, value)) => (line, Some(Value::read(value)?)),
            None => (line, None),
        };
        let parts = line.strip_suffix(')').and_then(|line| line.rsplit_once(" ("));
        let (name, extent) = parts.with_context(|| format!("`{line}` is no field"))?;
        ensure!(name.split(' ').all(|word| !word.is_empty()), "`{name}` is no name");
        let extent = Extent::read(extent)?;
        let name = name.to_string();
        Ok(Field { name, extent, value, is_optional, is_repeated, comment, has_comma, is_apart: false })
    }

    /// `[Offset (i)]`, without what stands behind it.
    pub fn said(&self) -> String {
        let value = self.value.as_ref().map_or(String::new(), |value| format!(" = {}", value.written));
        let own = format!("{} ({}){value}", self.name, self.extent.print());
        let own = if self.is_optional { format!("[{own}]") } else { own };
        let repeated = if self.is_repeated { " ..." } else { "" };
        format!("{own}{repeated}")
    }

    fn print(&self) -> String {
        let comma = if self.has_comma { "," } else { "" };
        let comment = self.comment.as_ref();
        let comment = comment.map_or(String::new(), |(gap, said)| format!("{:gap$}# {said}", ""));
        format!("{}{comma}{comment}", self.said())
    }
}

impl Structure {
    /// The structure that begins with the first of these paragraphs, if one does, and how many of them it has: `ACK Frame {`.
    pub fn read(paragraphs: &[Paragraph]) -> Option<Result<(Structure, usize)>> {
        let name = paragraphs.first()?.lines[0].trim().strip_suffix(" {")?;
        // The other notations have a brace behind a word of their own, and none of them behind a name in capitals.
        let is_name = name.starts_with(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit())
            && name.chars().all(|c| c.is_ascii_alphanumeric() || " /-_".contains(c));
        is_name.then(|| Structure::of(name, paragraphs).with_context(|| name.to_string()))
    }

    fn of(name: &str, paragraphs: &[Paragraph]) -> Result<(Structure, usize)> {
        let is_end = |paragraph: &Paragraph| paragraph.lines.last().is_some_and(|line| line.trim() == "}");
        let count = 1 + paragraphs.iter().position(is_end).context("no last brace")?;
        let mut lines: Vec<&str> = Vec::new();
        for paragraph in &paragraphs[..count] {
            if !lines.is_empty() {
                lines.push("");
            }
            lines.extend(paragraph.lines.iter().map(|line| line.trim()));
        }
        let mut fields: Vec<Field> = Vec::new();
        let mut is_apart = false;
        for line in &lines[1..lines.len() - 1] {
            if line.is_empty() {
                is_apart = true;
                continue;
            }
            // Only the last one, and one before a comment, can be without a comma.
            if let Some(before) = fields.last() {
                ensure!(before.has_comma || before.comment.is_some(), "no comma behind {}", before.name);
            }
            fields.push(Field { is_apart, ..Field::read(line)? });
            is_apart = false;
        }
        let structure = Structure { name: name.to_string(), fields, picture: None };
        ensure!(structure.print() == lines, "it was read as {}", structure.print().join(" "));
        Ok((structure, count))
    }

    /// The lines of the text, without the spaces before them.
    pub fn print(&self) -> Vec<String> {
        if let Some(picture) = &self.picture {
            return picture.clone();
        }
        let mut lines = vec![format!("{} {{", self.name)];
        for field in &self.fields {
            if field.is_apart {
                lines.push(String::new());
            }
            lines.push(field.print());
        }
        lines.push("}".into());
        lines
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn paragraph(text: &str) -> Paragraph {
        Paragraph::of(text.lines().map(str::to_string).collect())
    }

    /// spec 069 FR1, spec 003 FR8: every form of a field that RFC 9000, 1.3 has is read, and printed as it was.
    #[test]
    fn fields_of_packets_are_read_and_printed() {
        let text = "   Example Structure {\n     One-bit Field (1),\n     7-bit Field with Fixed Value (7) = 61,\n     \
                    Field with Variable-Length Integer (i),\n     Arbitrary-Length Field (..),\n     \
                    Variable-Length Field (8..24),\n     Field With Minimum Length (16..),\n     \
                    Field With Maximum Length (..128),\n     [Optional Field (64)],\n     Repeated Field (8) ...,\n     \
                    Type (i) = 0x08..0x0f,\n     Reserved Bits (2),         # Protected\n     Protected Payload (..)     # Remainder\n   }";
        let (own, count) = Structure::read(&[paragraph(text)]).unwrap().unwrap();
        assert_eq!(count, 1);
        assert_eq!(own.print(), text.lines().map(str::trim).collect::<Vec<_>>());
        let of = |i: usize| &own.fields[i];
        assert_eq!(
            (of(1).extent, of(1).value.as_ref().map(|value| value.first)),
            (Extent::Bits(7), Some(61))
        );
        assert_eq!(
            [of(4), of(5), of(6)].map(|field| field.extent),
            [
                Extent::Between(Some(8), Some(24)),
                Extent::Between(Some(16), None),
                Extent::Between(None, Some(128)),
            ]
        );
        assert!(of(7).is_optional && of(8).is_repeated && !of(8).is_optional);
        let value = of(9).value.as_ref().unwrap();
        assert!(value.has(8) && value.has(15) && !value.has(16) && !value.has(7));
        assert_eq!(of(10).comment, Some((9, "Protected".to_string())));
        let named = Structure::read(&[paragraph("A Capsule {\n  Type (i) = WT_A,\n  Length (i) = 0\n}")])
            .unwrap()
            .unwrap()
            .0;
        assert_eq!(named.fields[0].value.as_ref().and_then(|value| value.name.as_deref()), Some("WT_A"));
    }

    /// spec 069 FR1, spec 003 FR8: a structure can have empty lines, and ends with its brace.
    #[test]
    fn structures_go_over_empty_lines() {
        let text =
            ["HTTP Frame {\n  Length (24),\n  Type (8),", "Flags (8),\n}", "Another {\n  Type (8),\n}"];
        let (own, count) = Structure::read(&text.map(paragraph)).unwrap().unwrap();
        assert_eq!((own.fields.len(), count), (3, 2));
        assert_eq!(own.print(), ["HTTP Frame {", "Length (24),", "Type (8),", "", "Flags (8),", "}"]);
    }

    /// spec 069 FR1, spec 003 FR8: what only looks like a field is refused, and other notations are not taken for this one.
    #[test]
    fn other_lines_are_no_fields_of_packets() {
        for (text, why) in [
            ("Frame {\n  Type (i)\n  Length (i),\n}", "no comma behind Type"),
            ("Frame {\n  Type,\n}", "`Type` is no field"),
            ("Frame {\n  Type (i) = 0x0f..0x08,\n}", "is no range"),
            ("Frame {\n  Type (i) = Wt_a,\n}", "`Wt_a` is no number"),
            ("Frame {\n  Type (x),\n}", "is no number of bits"),
            ("Frame {\n  Type  (i),\n}", "`Type ` is no name"),
            ("Frame {\n  Type (i),", "no last brace"),
            ("Frame {\n  Type (i),\n}\n}", "`}` is no field"),
        ] {
            let found = Structure::read(&[paragraph(text)]).unwrap().unwrap_err();
            assert!(format!("{found:#}").contains(why), "{text}: {found:#}");
        }
        for text in ["struct {\n  uint8 a;\n} A;", "enum {\n a(1)\n} B;", "Not one of them"] {
            assert!(Structure::read(&[paragraph(text)]).is_none(), "{text}");
        }
    }
}
