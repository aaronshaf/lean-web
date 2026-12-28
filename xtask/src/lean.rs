//! Reading Lean source without Lean: comments, imports, theorems and tests. Enough for the checks
//! that must run without a build; what needs Lean's own view of the code asks Lean (`axioms`).

/// Lean source split into code and comments.
pub struct Split {
    /// The source with comments and the insides of literals replaced by spaces: same length in
    /// characters, same lines.
    pub code: String,
    pub comments: Vec<Comment>,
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

pub fn split(source: &str) -> Split {
    let chars: Vec<char> = source.chars().collect();
    let mut code = String::with_capacity(source.len());
    let mut comments = Vec::new();
    let mut line = 1;
    let at = |i: usize| chars.get(i).copied().unwrap_or('\0');
    let mut i = 0;
    while i < chars.len() {
        let start = i;
        let mut comment = false;
        if at(i) == '-' && at(i + 1) == '-' {
            comment = true;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if at(i) == '/' && at(i + 1) == '-' {
            comment = true;
            i = block_comment(&chars, i);
        } else if at(i) == '"' {
            i += 1;
            while i < chars.len() && chars[i] != '"' {
                i += if chars[i] == '\\' { 2 } else { 1 };
            }
            i = (i + 1).min(chars.len());
        } else if let Some(end) = char_literal(&chars, i) {
            i = end;
        } else {
            line += usize::from(chars[i] == '\n');
            code.push(chars[i]);
            i += 1;
            continue;
        }
        // A literal keeps its quotes, so that it still separates what is around it.
        let text = &chars[start..i];
        for (k, &c) in text.iter().enumerate() {
            let quote = !comment && (k == 0 || k + 1 == text.len());
            code.push(if c == '\n' || quote { c } else { ' ' });
        }
        if comment {
            comments.push(Comment { text: text.iter().collect(), line, end: code.len() });
        }
        line += text.iter().filter(|c| **c == '\n').count();
    }
    Split { code, comments }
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

/// One `import` of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub module: String,
    /// 1-based.
    pub line: usize,
}

/// The header of a Lean file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Header {
    /// It starts with `module`: Lean's module system is on for the file.
    pub module: bool,
    /// It starts with `prelude`: `Init` is not imported.
    pub prelude: bool,
    pub imports: Vec<Import>,
}

/// A word of the code: text between spaces, so a name keeps its dots.
struct Word<'a> {
    text: &'a str,
    /// 1-based.
    line: usize,
    /// Where it starts, in bytes.
    at: usize,
}

fn words(code: &str) -> impl Iterator<Item = Word<'_>> {
    let mut line = 1;
    let mut rest = 0;
    std::iter::from_fn(move || {
        let start = rest + code[rest..].find(|c: char| !c.is_whitespace())?;
        line += code[rest..start].matches('\n').count();
        let end = code[start..].find(char::is_whitespace).map_or(code.len(), |n| start + n);
        rest = end;
        Some(Word { text: &code[start..end], line, at: start })
    })
}

/// Read a file's header: `[module] [prelude] ([public] [meta] import [all] M)*`.
pub fn header(source: &str) -> Header {
    let code = split(source).code;
    let mut header = Header::default();
    let mut words = words(&code).peekable();
    header.module = words.next_if(|w| w.text == "module").is_some();
    header.prelude = words.next_if(|w| w.text == "prelude").is_some();
    loop {
        while words.next_if(|w| matches!(w.text, "public" | "meta" | "private")).is_some() {}
        if words.next_if(|w| w.text == "import").is_none() {
            return header;
        }
        let _ = words.next_if(|w| matches!(w.text, "all" | "runtime"));
        if let Some(w) = words.next() {
            header.imports.push(Import { module: w.text.replace(['«', '»'], ""), line: w.line });
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Theorem,
    /// `guarded`: a `#guard` of the same file runs it by its name, so it is a named test.
    Definition {
        guarded: bool,
    },
}

/// A theorem or a definition of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub kind: Kind,
    /// Its full name, with the namespaces it is in.
    pub name: String,
    /// The comment right above it.
    pub comment: String,
}

/// The theorems and the definitions a file declares, by following its namespaces.
pub fn declarations(source: &str) -> Vec<Declaration> {
    let Split { code, comments } = split(source);
    let mut found = Vec::new();
    let mut guards = Vec::new();
    // One entry per open scope: its name for a namespace, nothing for a section or `mutual`.
    let mut scopes: Vec<Option<String>> = Vec::new();
    let mut words = words(&code).peekable();
    while let Some(Word { text: word, line, at }) = words.next() {
        // A name follows on the same line; otherwise the scope has none.
        let name = |w: Option<&Word>| w.filter(|w| w.line == line).map(|w| w.text.to_string());
        match word {
            "namespace" => {
                if let Some(name) = name(words.peek()) {
                    scopes.extend(name.split('.').map(|part| Some(part.to_string())));
                }
            }
            "section" => match name(words.peek()) {
                Some(name) => scopes.extend(name.split('.').map(|_| None)),
                None => scopes.push(None),
            },
            "mutual" => scopes.push(None),
            "end" => {
                let n = name(words.peek()).map_or(1, |name| name.split('.').count());
                scopes.truncate(scopes.len().saturating_sub(n));
            }
            "#guard" => guards.extend(name(words.peek())),
            "theorem" | "lemma" | "def" => {
                let Some(next) = words.peek() else { continue };
                let end = next.text.find(['(', '{', '[', ':', '⦃']).unwrap_or(next.text.len());
                // Universe parameters: `foo.{u, v}`.
                let own = next.text[..end].trim_end_matches('.').replace(['«', '»'], "");
                if own.is_empty() {
                    continue;
                }
                let name = match own.strip_prefix("_root_.") {
                    Some(name) => name.to_string(),
                    None => {
                        let mut parts: Vec<&str> = scopes.iter().flatten().map(String::as_str).collect();
                        parts.push(&own);
                        parts.join(".")
                    }
                };
                let above = comments.iter().rev().find(|c| c.end <= at);
                let comment = above.filter(|c| only_modifiers(&code[c.end..at])).map(|c| c.text.clone());
                let kind = if word == "def" { Kind::Definition { guarded: false } } else { Kind::Theorem };
                found.push((own, Declaration { kind, name, comment: comment.unwrap_or_default() }));
            }
            _ => {}
        }
    }
    let finish = |(own, mut declaration): (String, Declaration)| {
        if let Kind::Definition { guarded } = &mut declaration.kind {
            *guarded = guards.contains(&own);
        }
        declaration
    };
    found.into_iter().map(finish).collect()
}

/// Whether nothing but attributes and modifiers is between a comment and a declaration.
fn only_modifiers(code: &str) -> bool {
    let mut rest = code.trim_start();
    while !rest.is_empty() {
        if let Some(attributes) = rest.strip_prefix("@[") {
            let Some((_, after)) = attributes.split_once(']') else { return false };
            rest = after.trim_start();
            continue;
        }
        let word = rest.split_whitespace().next().unwrap_or_default();
        if !matches!(word, "private" | "protected" | "public" | "noncomputable" | "nonrec" | "meta" | "local")
        {
            return false;
        }
        rest = rest[word.len()..].trim_start();
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR2: the import check reads every form of import, and no comment or string.
    #[test]
    fn imports_are_read() {
        let source = "/- import No.One -/\nmodule -- import No.Two\nprelude\npublic import Init.Prelude\n\
            import Ecma.Notation.Types import all Ecma.Model\nmeta import Lean\n\ndef x := \"\nimport No.Three\"\n";
        let header = header(source);
        assert!(header.module && header.prelude);
        let imports: Vec<_> = header.imports.iter().map(|i| (i.module.as_str(), i.line)).collect();
        assert_eq!(
            imports,
            [("Init.Prelude", 4), ("Ecma.Notation.Types", 5), ("Ecma.Model", 5), ("Lean", 6)]
        );
    }

    /// spec 003 FR2: imports end where the file's declarations begin.
    #[test]
    fn the_header_ends_at_the_first_command() {
        let header = header("import A.B\n\nopen Foo\n-- import C\ndef import' := 1\n");
        assert_eq!(header.imports, [Import { module: "A.B".into(), line: 1 }]);
        assert!(!header.module && !header.prelude);
    }

    /// spec 003 FR6: comments nest, and quotes in names, characters and strings are told apart.
    #[test]
    fn comments_and_literals_are_told_apart() {
        let split = split("def x' := '\"' /- a /- b -/ \"c\n -/ ++ \"-- not a comment\" -- a comment\n");
        assert_eq!(split.code.trim_end(), "def x' := ' '                \n    ++ \"                \"");
        let comments: Vec<_> = split.comments.iter().map(|c| (c.text.as_str(), c.line)).collect();
        assert_eq!(comments, [("/- a /- b -/ \"c\n -/", 1), ("-- a comment", 2)]);
    }

    /// spec 003 FR6: a theorem is found under its full name.
    #[test]
    fn theorems_have_full_names() {
        let source = "namespace A.B\nsection\nvariable (n : Nat)\n@[simp] theorem one : n = n := rfl\nend\n\
            /-- theorem no : -/\nprivate theorem C.two.{u} (x : Sort u) : True := trivial\nmutual\n\
            theorem three: True := trivial\nend\ntheorem _root_.four : True := trivial\nend A.B\n\
            section S\ntheorem five : True := trivial\nend S\n";
        let names: Vec<_> = declarations(source).into_iter().map(|t| t.name).collect();
        assert_eq!(names, ["A.B.one", "A.B.C.two", "A.B.three", "four", "five"]);
    }

    /// spec 003 FR6: a definition is a test when a `#guard` runs it.
    #[test]
    fn guarded_definitions_are_tests() {
        let source = "namespace A\n/-- holds -/\ndef one : Bool := true\n#guard one\ndef two : Bool := true\n\
            #guard 1 + 1 = 2\nend A\n";
        let found = declarations(source);
        let kinds: Vec<_> = found.iter().map(|d| (d.name.as_str(), d.kind, d.comment.as_str())).collect();
        let [guarded, not_guarded] = [true, false].map(|guarded| Kind::Definition { guarded });
        assert_eq!(kinds, [("A.one", guarded, "/-- holds -/"), ("A.two", not_guarded, "")]);
    }

    /// spec 003 FR6: what a theorem protects is read from the comment above it, and only from it.
    #[test]
    fn theorems_have_their_comments() {
        let source = "/-- first\n\nof all -/\n@[simp, grind =]\nprotected theorem a : True := trivial\n\
            theorem b : True := trivial\n-- about x\nabbrev x := 1\ntheorem c : True := trivial\n";
        let comments: Vec<_> = declarations(source).into_iter().map(|t| t.comment).collect();
        assert_eq!(comments, ["/-- first\n\nof all -/", "", ""]);
    }
}
