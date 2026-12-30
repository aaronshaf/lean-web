//! Reading Lean source without Lean: comments, imports, theorems and tests. Enough for the checks
//! that must run without a build; what needs Lean's own view of the code asks Lean (`axioms`).

pub use units::lean::{Split, split};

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

/// The words at the beginning of a file, without the comments between them, for as long as somebody asks: what a header has is no literal, and
/// the rest of a module can be long.
fn first_words(source: &str) -> impl Iterator<Item = Word<'_>> {
    let mut line = 1;
    let mut at = 0;
    std::iter::from_fn(move || {
        loop {
            let rest = &source[at..];
            let passed = match rest.find(|c: char| !c.is_whitespace())? {
                0 if rest.starts_with("--") => rest.find('\n').unwrap_or(rest.len()),
                0 if rest.starts_with("/-") => after_comment(rest),
                0 => break,
                space => space,
            };
            line += rest[..passed].matches('\n').count();
            at += passed;
        }
        let rest = &source[at..];
        let mut is_marked = false;
        let ends = |(i, c): (usize, char)| {
            is_marked = c == '«' || is_marked && c != '»' && c != '\n';
            let is_end =
                c.is_whitespace() && !is_marked || rest[i..].starts_with("--") || rest[i..].starts_with("/-");
            is_end.then_some(i)
        };
        let end = rest.char_indices().find_map(ends).unwrap_or(rest.len());
        at += end;
        Some(Word { text: &rest[..end], line, at: at - end })
    })
}

/// Where the block comment ends that this begins with. Another one can be inside of it.
fn after_comment(text: &str) -> usize {
    let mut open = 0;
    let mut at = 0;
    while at < text.len() {
        let rest = &text[at..];
        if rest.starts_with("/-") {
            open += 1;
            at += 2;
        } else if rest.starts_with("-/") {
            open -= 1;
            at += 2;
            if open == 0 {
                return at;
            }
        } else {
            at += rest.chars().next().map_or(1, char::len_utf8);
        }
    }
    text.len()
}

/// Read a file's header: `[module] [prelude] ([public] [meta] import [all] M)*`.
pub fn header(source: &str) -> Header {
    let mut header = Header::default();
    let mut words = first_words(source).peekable();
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

    /// spec 003 FR2: comments are no part of a name, stand inside of each other, and count for the line; one that does not end hides the rest.
    #[test]
    fn a_header_is_read_between_comments() {
        let of = |source: &str| -> Vec<(String, usize)> {
            header(source).imports.into_iter().map(|import| (import.module, import.line)).collect()
        };
        assert_eq!(
            of("/- a /- b\n-/ import C -/\nimport A.B-- c\nimport «x y».Z/-! é\n-/import D"),
            [("A.B".to_string(), 3), ("x y.Z".to_string(), 4), ("D".to_string(), 5)]
        );
        assert_eq!(of("-- only a comment"), []);
        assert_eq!(of("import A /- import B"), [("A".to_string(), 1)]);
        assert_eq!(of("import"), []);
        // The rest of a module is not looked at.
        assert_eq!(of("import A\n#eval \"/-\"\nimport B"), [("A".to_string(), 1)]);
    }

    /// spec 003 FR2: imports end where the file's declarations begin.
    #[test]
    fn the_header_ends_at_the_first_command() {
        let header = header("import A.B\n\nopen Foo\n-- import C\ndef import' := 1\n");
        assert_eq!(header.imports, [Import { module: "A.B".into(), line: 1 }]);
        assert!(!header.module && !header.prelude);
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
