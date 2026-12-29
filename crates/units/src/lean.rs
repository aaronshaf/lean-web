//! Reading Lean source without Lean: its comments and its literals.

/// Lean source split into code, comments and literals.
pub struct Split {
    /// The source with comments and the insides of literals replaced by spaces: same length in
    /// characters, same lines.
    pub code: String,
    pub comments: Vec<Comment>,
    pub literals: Vec<Literal>,
}

/// One comment, delimiters included.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    pub text: String,
    /// The line it starts at, 1-based.
    pub line: usize,
    /// Where it ends in `Split::code`, in bytes.
    pub end: usize,
}

/// A string or a character of the code. In `s!"a{x}b"`, each part between the braces' is one, and `x` is code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Literal {
    /// What is between its quotes, as it is written.
    pub text: String,
    pub is_char: bool,
    /// Written `r"…"` or `r#"…"#`: a backslash in it is one.
    pub is_raw: bool,
    /// The line it starts at, 1-based.
    pub line: usize,
    /// Where it is in `Split::code`, in bytes, with its quotes.
    pub place: std::ops::Range<usize>,
}

pub fn split(source: &str) -> Split {
    let chars: Vec<char> = source.chars().collect();
    let mut split = Split { code: String::with_capacity(source.len()), comments: vec![], literals: vec![] };
    let mut line = 1;
    // For each string that the code is inside of, the braces that are open since its own.
    let mut braces: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let start = i;
        let is_part = chars[i] == '}' && braces.last() == Some(&0);
        // For a literal, where its text is.
        let mut inside = None;
        if chars[i..].starts_with(&['-', '-']) {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if chars[i..].starts_with(&['/', '-']) {
            i = block_comment(&chars, i);
        } else if chars[i] == '"' || is_part {
            let has_parts = is_part || i > 0 && chars[i - 1] == '!';
            i += 1;
            while i < chars.len() && chars[i] != '"' && !(has_parts && chars[i] == '{') {
                i += if chars[i] == '\\' { 2 } else { 1 };
            }
            i = i.min(chars.len());
            inside = Some(start + 1..i);
            if is_part {
                braces.pop();
            }
            if chars.get(i) == Some(&'{') {
                braces.push(0);
            }
            i = (i + 1).min(chars.len());
        } else if let Some((text, end)) = raw_string(&chars, i) {
            inside = Some(text);
            i = end;
        } else if let Some(end) = char_literal(&chars, i) {
            inside = Some(start + 1..end - 1);
            i = end;
        } else {
            match (chars[i], braces.last_mut()) {
                ('{', Some(open)) => *open += 1,
                ('}', Some(open)) => *open -= 1,
                _ => {}
            }
            line += usize::from(chars[i] == '\n');
            split.code.push(chars[i]);
            i += 1;
            continue;
        }
        let place = split.code.len();
        // A literal keeps what is around its text, so that it still separates what is around it.
        for (k, &c) in chars.iter().enumerate().take(i).skip(start) {
            let is_around = inside.as_ref().is_some_and(|inside| !inside.contains(&k));
            split.code.push(if c == '\n' || is_around { c } else { ' ' });
        }
        match inside {
            Some(inside) => split.literals.push(Literal {
                is_char: chars[start] == '\'',
                is_raw: chars[start] == 'r',
                text: chars[inside].iter().collect(),
                line,
                place: place..split.code.len(),
            }),
            None => split.comments.push(Comment {
                text: chars[start..i].iter().collect(),
                line,
                end: split.code.len(),
            }),
        }
        line += chars[start..i].iter().filter(|c| **c == '\n').count();
    }
    split
}

/// The end of the block comment that starts at `i`; block comments nest.
fn block_comment(chars: &[char], mut i: usize) -> usize {
    let mut depth = 0;
    while i < chars.len() {
        match (chars[i], chars.get(i + 1)) {
            ('/', Some('-')) => {
                depth += 1;
                i += 2;
            }
            ('-', Some('/')) => {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    break;
                }
            }
            _ => i += 1,
        }
    }
    i.min(chars.len())
}

/// The text and the end of the raw string that starts at `i`, if one does: `r"…"`, or `r#"…"#` with as many `#` as it takes.
fn raw_string(chars: &[char], i: usize) -> Option<(std::ops::Range<usize>, usize)> {
    if chars[i] != 'r' || i > 0 && is_name_char(chars[i - 1]) {
        return None;
    }
    let marks = chars[i + 1..].iter().take_while(|c| **c == '#').count();
    let open = i + 1 + marks;
    if chars.get(open) != Some(&'"') {
        return None;
    }
    let is_end = |close: &usize| {
        chars[*close] == '"' && chars[close + 1..].iter().take(marks).filter(|c| **c == '#').count() == marks
    };
    let close = (open + 1..chars.len()).find(is_end);
    Some(close.map_or((open + 1..chars.len(), chars.len()), |close| (open + 1..close, close + 1 + marks)))
}

/// The end of the character literal that starts at `i`, if one does: a quote after a letter,
/// as in `x'`, is part of a name.
fn char_literal(chars: &[char], i: usize) -> Option<usize> {
    if chars[i] != '\'' || i > 0 && is_name_char(chars[i - 1]) {
        return None;
    }
    let body = match chars.get(i + 1)? {
        '\\' => 2 + chars[i + 2..].iter().skip(1).take_while(|c| **c != '\'').count() + 1,
        '\'' | '\n' => return None,
        _ => 2,
    };
    (chars.get(i + body) == Some(&'\'')).then_some(i + body + 1)
}

fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6: comments nest, and quotes in names, characters and strings are told apart.
    #[test]
    fn comments_and_literals_are_told_apart() {
        let split = split("def x' := '\"' /- a /- b -/ \"c\n -/ ++ \"-- not a comment\" -- a comment\n");
        assert_eq!(split.code.trim_end(), "def x' := ' '                \n    ++ \"                \"");
        let comments: Vec<_> = split.comments.iter().map(|c| (c.text.as_str(), c.line)).collect();
        assert_eq!(comments, [("/- a /- b -/ \"c\n -/", 1), ("-- a comment", 2)]);
    }

    /// spec 003 FR6: a raw string ends where its marks say, whatever is in it, and what is behind it is code again. The
    /// code between the parts of a string is code, with strings of its own.
    #[test]
    fn literals_are_read() {
        let read = |source: &str| {
            let split = split(source);
            assert_eq!(split.code.chars().count(), source.chars().count());
            let literals = split.literals.iter().map(|l| (l.text.clone(), l.is_char, l.is_raw, l.line));
            (split.code.replace(' ', ""), literals.collect::<Vec<_>>())
        };
        let (code, literals) =
            read("def a := r\"\\\" ++ r#\"x\"y\"# ++ \"b\\\"\" -- \"no\"\ndef r := '\\n'\n");
        assert_eq!(code, "defa:=r\"\"++r#\"\"#++\"\"\ndefr:=''\n");
        let text = |text: &str, is_char, is_raw, line| (text.to_string(), is_char, is_raw, line);
        let expected = [
            text("\\", false, true, 1),
            text("x\"y", false, true, 1),
            text("b\\\"", false, false, 1),
            text("\\n", true, false, 2),
        ];
        assert_eq!(literals, expected);
        // `\{` is a brace, and so is one in a string that has no parts.
        let (code, literals) =
            read("s!\"a{f { x := \", \" }}b\\{{\"c\"}\" ++ \"{\" ++ s!\"{\", \".join xs}\" ++ y");
        assert_eq!(code, "s!\"{f{x:=\"\"}}{\"\"}\"++\"\"++s!\"{\"\".joinxs}\"++y");
        let texts: Vec<&str> = literals.iter().map(|(text, ..)| text.as_str()).collect();
        assert_eq!(texts, ["a", ", ", "b\\{", "c", "", "{", "", ", ", ""]);
        // None ends: the rest is its text.
        for open in ["\"a", "r#\"a\"", "s!\"{\"a", "'\\", "/- a", "s!\"{x"] {
            read(open);
        }
    }
}
