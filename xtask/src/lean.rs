//! Reading Lean source without Lean: comments, imports, theorems and tests. Enough for the checks
//! that must run without a build; what needs Lean's own view of the code asks Lean (`axioms`).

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

/// A word of the code: text between spaces, so a name keeps its dots, and `«two words»` is one.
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
        let mut is_marked = false;
        let ends = |c: char| {
            is_marked = c == '«' || is_marked && c != '»' && c != '\n';
            c.is_whitespace() && !is_marked
        };
        let end = code[start..].find(ends).map_or(code.len(), |n| start + n);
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
    /// With the command of the same file that is this name and nothing else: then it is a named test.
    Definition {
        run_by: Option<Runs>,
    },
}

/// What runs a definition when the file is built, and fails the build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runs {
    /// `#guard`, when it is false.
    Guard,
    /// `run_meta`, when it throws.
    Meta,
}

/// A theorem or a definition of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub kind: Kind,
    /// Its full name, with the namespaces it is in.
    pub name: String,
    /// The comment right above it.
    pub comment: String,
    /// Where it starts in `Split::code`, in bytes.
    pub start: usize,
}

/// The theorems and the definitions a file declares, by following its namespaces.
pub fn declarations(source: &str) -> Vec<Declaration> {
    let Split { code, comments, .. } = split(source);
    let mut found = Vec::new();
    let mut run: Vec<(String, Runs)> = Vec::new();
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
            // Only one that is nothing but a name: in `#guard f 1 = 2`, `f` is what is tested, and no test.
            "#guard" | "run_meta" => {
                let Some(test) = name(words.peek()) else { continue };
                words.next();
                let is_all = words.peek().is_none_or(|next| next.at == 0 || code[..next.at].ends_with('\n'));
                let by = if word == "#guard" { Runs::Guard } else { Runs::Meta };
                run.extend(is_all.then_some((test, by)));
            }
            "theorem" | "lemma" | "def" => {
                let Some(next) = words.peek() else { continue };
                // In marks a name has everything: `«a: b»`.
                let begin = next.text.rfind('»').unwrap_or(0);
                let end =
                    next.text[begin..].find(['(', '{', '[', ':', '⦃']).map_or(next.text.len(), |n| begin + n);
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
                let kind = if word == "def" { Kind::Definition { run_by: None } } else { Kind::Theorem };
                let comment = comment.unwrap_or_default();
                found.push((own, Declaration { kind, name, comment, start: at }));
            }
            _ => {}
        }
    }
    let finish = |(own, mut declaration): (String, Declaration)| {
        if let Kind::Definition { run_by } = &mut declaration.kind {
            *run_by = run.iter().find(|(test, _)| *test == own).map(|(_, by)| *by);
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

    /// spec 003 FR6: a theorem is found under its full name.
    #[test]
    fn theorems_have_full_names() {
        let source = "namespace A.B\nsection\nvariable (n : Nat)\n@[simp] theorem one : n = n := rfl\nend\n\
            /-- theorem no : -/\nprivate theorem C.two.{u} (x : Sort u) : True := trivial\nmutual\n\
            theorem three: True := trivial\nend\ntheorem _root_.four : True := trivial\nend A.B\n\
            section S\ntheorem five : True := trivial\nend S\ntheorem «six: a b»: True := trivial\n\
            theorem N.«7».seven(n : Nat) : n = n := rfl\n-- « a list »\ntheorem eight : True := trivial\n";
        let names: Vec<_> = declarations(source).into_iter().map(|t| t.name).collect();
        let expected =
            ["A.B.one", "A.B.C.two", "A.B.three", "four", "five", "six: a b", "N.7.seven", "eight"];
        assert_eq!(names, expected);
    }

    /// spec 003 FR6: a definition is a test when a `#guard` or a `run_meta` runs it.
    #[test]
    fn guarded_definitions_are_tests() {
        let source = "namespace A\n/-- holds -/\ndef one : Bool := true\n#guard one\ndef two : Bool := true\n\
            #guard 1 + 1 = 2\ndef three (n : Nat) := n\n#guard three 1 = 1\n#guard three\n  2 = 2\nend A\n";
        let found = declarations(source);
        let kinds: Vec<_> = found.iter().map(|d| (d.name.as_str(), d.kind, d.comment.as_str())).collect();
        let [guarded, not_guarded] = [Some(Runs::Guard), None].map(|run_by| Kind::Definition { run_by });
        let expected =
            [("A.one", guarded, "/-- holds -/"), ("A.two", not_guarded, ""), ("A.three", not_guarded, "")];
        assert_eq!(kinds, expected);
        assert_eq!(declarations("def a := true\n#guard a")[0].kind, guarded);
        let run =
            "def a : MetaM Unit := throwError \"no\"\nrun_meta a\ndef b := 1\nrun_meta do\n  b\nrun_meta b 1";
        let kinds: Vec<_> = declarations(run).into_iter().map(|declaration| declaration.kind).collect();
        assert_eq!(kinds, [Kind::Definition { run_by: Some(Runs::Meta) }, not_guarded]);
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
