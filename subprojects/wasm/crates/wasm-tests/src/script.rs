//! The form of a script of the core suite (`interpreter/README.md` of the specification's repository): its lists, words and strings.
//!
//! Only what the scripts are made of is here. The text format of modules is Lean's to read (spec 016 FR2).

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Debug, PartialEq)]
pub enum Node {
    Word(String),
    /// A string with its escapes read, which need not be text.
    Text(Vec<u8>),
    List(Vec<Node>),
}

/// A node as it is written in a script, with every byte of a string that is no plain character in hexadecimal digits.
impl std::fmt::Display for Node {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Node::Word(word) => f.write_str(word),
            Node::Text(text) => {
                f.write_str("\"")?;
                for byte in text {
                    match byte {
                        b'"' | b'\\' => write!(f, "\\{byte:02x}")?,
                        0x20..0x7F => write!(f, "{}", char::from(*byte))?,
                        _ => write!(f, "\\{byte:02x}")?,
                    }
                }
                f.write_str("\"")
            }
            Node::List(nodes) => {
                f.write_str("(")?;
                for (i, node) in nodes.iter().enumerate() {
                    write!(f, "{}{node}", if i == 0 { "" } else { " " })?;
                }
                f.write_str(")")
            }
        }
    }
}

impl Node {
    pub fn list(&self) -> Option<&[Node]> {
        match self {
            Node::List(nodes) => Some(nodes),
            _ => None,
        }
    }

    pub fn word(&self) -> Option<&str> {
        match self {
            Node::Word(word) => Some(word),
            _ => None,
        }
    }

    pub fn text(&self) -> Option<&[u8]> {
        match self {
            Node::Text(text) => Some(text),
            _ => None,
        }
    }
}

/// The commands of a script, without its comments and annotations.
pub fn read(script: &[u8]) -> Result<Vec<Node>> {
    let mut open: Vec<Vec<Node>> = vec![Vec::new()];
    let mut at = 0;
    while let Some(&byte) = script.get(at) {
        let rest = &script[at..];
        if rest.starts_with(b";;") {
            at += rest.iter().position(|b| matches!(b, b'\n' | b'\r')).unwrap_or(rest.len());
        } else if rest.starts_with(b"(;") {
            at += comment(rest).with_context(|| format!("a comment without an end at byte {at}"))?;
        } else if byte == b'(' {
            open.push(Vec::new());
            at += 1;
        } else if byte == b')' {
            let list = open.pop().context("nothing is open")?;
            let around = open.last_mut().with_context(|| format!("nothing opens what byte {at} closes"))?;
            // An annotation, `(@name …)` or `(@"name" …)`, counts as white space.
            if !list.first().and_then(Node::word).is_some_and(|word| word.starts_with('@')) {
                around.push(Node::List(list));
            }
            at += 1;
        } else if byte == b'"' {
            let (text, length) = string(rest).with_context(|| format!("the string at byte {at}"))?;
            open.last_mut().context("a script")?.push(Node::Text(text));
            at += length;
        } else if byte.is_ascii_whitespace() {
            at += 1;
        } else {
            let is_end = |b: &u8| b.is_ascii_whitespace() || b"()\";".contains(b);
            // A `;` alone is in no script but for quoted ones.
            let length = rest.iter().position(is_end).unwrap_or(rest.len()).max(1);
            open.last_mut()
                .context("a script")?
                .push(Node::Word(String::from_utf8_lossy(&rest[..length]).into_owned()));
            at += length;
        }
    }
    ensure!(open.len() == 1, "{} lists have no end", open.len() - 1);
    open.pop().context("a script")
}

/// How long the block comment is that some bytes begin with. It can have others in it.
fn comment(bytes: &[u8]) -> Option<usize> {
    let (mut depth, mut at) = (0_usize, 0);
    while at + 1 < bytes.len() {
        match &bytes[at..at + 2] {
            b"(;" => depth += 1,
            b";)" => depth -= 1,
            _ => {
                at += 1;
                continue;
            }
        }
        at += 2;
        if depth == 0 {
            return Some(at);
        }
    }
    None
}

/// The string that some bytes begin with, and how long it is with its quotation marks.
fn string(bytes: &[u8]) -> Result<(Vec<u8>, usize)> {
    let (mut text, mut at) = (Vec::new(), 1);
    loop {
        match bytes.get(at).context("it has no end")? {
            b'"' => return Ok((text, at + 1)),
            b'\\' => at += escape(&bytes[at + 1..], &mut text)? + 1,
            &byte => {
                text.push(byte);
                at += 1;
            }
        }
    }
}

/// Read what follows a backslash, and say how long that is.
fn escape(bytes: &[u8], text: &mut Vec<u8>) -> Result<usize> {
    let simple = match bytes.first().context("a backslash at the end")? {
        b't' => b'\t',
        b'n' => b'\n',
        b'r' => b'\r',
        &sign @ (b'"' | b'\'' | b'\\') => sign,
        b'u' => {
            let end = bytes.iter().position(|b| *b == b'}').context("`\\u` without its end")?;
            let digits =
                std::str::from_utf8(&bytes[1..end])?.strip_prefix('{').context("`\\u` without `{`")?;
            let number = u32::from_str_radix(&digits.replace('_', ""), 16)?;
            let character = char::from_u32(number).with_context(|| format!("{number:x} is no character"))?;
            text.extend_from_slice(character.encode_utf8(&mut [0; 4]).as_bytes());
            return Ok(end + 1);
        }
        _ => {
            let Some(digits) = bytes.get(..2) else { bail!("half of a byte") };
            text.push(u8::from_str_radix(std::str::from_utf8(digits)?, 16)?);
            return Ok(2);
        }
    };
    text.push(simple);
    Ok(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(word: &str) -> Node {
        Node::Word(word.to_string())
    }

    /// spec 016 FR8: a script is its lists, words and strings, without its comments.
    #[test]
    fn scripts_are_lists() {
        let script =
            b"(@a (b) \"c\")((@\"a\") module $a binary \"\\00asm\" ;; )\n \"\\01\\u{e9}\\t\") (; ( (; ;) \" ;)\n(get \"x\")";
        let module = [b"\0asm".to_vec(), vec![1, 0xC3, 0xA9, 9]].map(Node::Text);
        let [first, second] = module;
        assert_eq!(
            read(script).unwrap(),
            [
                Node::List(vec![word("module"), word("$a"), word("binary"), first, second]),
                Node::List(vec![word("get"), Node::Text(b"x".to_vec())]),
            ]
        );
    }

    /// spec 016 FR8, spec 002 FR13: what is no script stops the suite, and no command is lost.
    #[test]
    fn broken_scripts_are_refused() {
        for script in
            ["(module", "module)", "(; (; ;)", "\"a", "\"\\u{d800}\"", "\"\\u12\"", "\"\\0", "\"\\zz\""]
        {
            assert!(read(script.as_bytes()).is_err(), "{script}");
        }
    }
}
