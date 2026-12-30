//! What `typings/internalBinding/*.d.ts` says of the members of the bindings: their parameters and what they give. People wrote it for their editors, so it
//! lacks some members and has others that are gone; the list itself comes from C++.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result};

/// The declarations by what they are in, an interface or a class, and by their names.
pub type Typings = BTreeMap<String, BTreeMap<String, String>>;

/// What the functions of a namespace are found under.
const FUNCTIONS: &str = "function";

/// The longest text that is shown of a declaration.
const LONGEST: usize = 200;

/// Reads a directory of typings: for each binding what its file declares.
pub fn read(directory: &Path) -> Result<BTreeMap<String, Typings>> {
    let mut out = BTreeMap::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        if let Some(binding) = name.strip_suffix(".d.ts") {
            // The file of `process_methods` has the name of its interface.
            let binding = if binding == "process" { "process_methods" } else { binding };
            out.insert(binding.to_string(), declarations(&std::fs::read_to_string(&path)?));
        }
    }
    Ok(out)
}

/// The declaration of a member of a binding. `open: typeof InternalFSBinding.open` says where it is.
pub fn of_binding<'t>(file: &'t Typings, member: &str) -> Option<&'t str> {
    let found = file
        .iter()
        .filter(|(name, _)| name.ends_with("Binding"))
        .find_map(|(_, members)| members.get(member))?;
    let named = found
        .split_once(": typeof ")
        .and_then(|(_, path)| file.get(FUNCTIONS)?.get(path.rsplit('.').next()?));
    Some(named.unwrap_or(found))
}

/// A text without its comments.
fn without_comments(source: &str) -> String {
    let (mut out, mut rest) = (String::with_capacity(source.len()), source);
    while let Some(at) = rest.find("//").into_iter().chain(rest.find("/*")).min() {
        out.push_str(&rest[..at]);
        let is_line = rest[at..].starts_with("//");
        let end = if is_line { rest[at..].find('\n') } else { rest[at..].find("*/").map(|n| n + 2) };
        rest = end.map_or("", |n| &rest[at + n..]);
    }
    out + rest
}

/// The interfaces and classes of a file with their members.
pub fn declarations(source: &str) -> Typings {
    let source = without_comments(source);
    let mut out = Typings::new();
    let mut words = source
        .split_inclusive(|c: char| c.is_whitespace() || c == '{' || c == '<' || c == ';')
        .scan(0, |at, word| {
            let start = *at;
            *at += word.len();
            Some((
                start,
                word.trim_end_matches(|c: char| c.is_whitespace() || c == '{' || c == '<' || c == ';'),
            ))
        });
    while let Some((at, word)) = words.next() {
        // `function open(path: string): number;`, of which there can be several.
        if word == "function" {
            let rest = &source[at + word.len()..];
            if let Some((name, text)) = rest.find(';').and_then(|end| member(&rest[..end])) {
                out.entry(FUNCTIONS.to_string()).or_default().entry(name).or_insert(text);
            }
            continue;
        }
        if word != "interface" && word != "class" {
            continue;
        }
        let Some((at, name)) = words.find(|(_, w)| !w.is_empty()) else { break };
        let Some(open) = source[at..].find('{').map(|n| at + n) else { break };
        out.entry(name.to_string()).or_default().extend(members(&source[open + 1..]));
    }
    out
}

/// The members of a block, from behind its `{` to its `}`.
fn members(source: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for (i, c) in source.char_indices() {
        match c {
            '{' | '(' | '[' => depth += 1,
            '}' if depth == 0 => {
                out.extend(member(&source[start..i]));
                break;
            }
            '}' | ')' | ']' => depth -= 1,
            ';' if depth == 0 => {
                out.extend(member(&source[start..i]));
                start = i + 1;
            }
            _ => {}
        }
    }
    out
}

/// A member's name, and its declaration on one line.
fn member(text: &str) -> Option<(String, String)> {
    let mut text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    for word in ["readonly ", "static ", "get ", "set ", "public ", "private "] {
        text = text.strip_prefix(word).unwrap_or(&text).to_string();
    }
    let name: String = text.chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$').collect();
    if text.chars().count() > LONGEST {
        text = text.chars().take(LONGEST).chain("…".chars()).collect();
    }
    (!name.is_empty()).then_some((name, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR24: the declaration of each member is found by its name.
    #[test]
    fn declarations_are_read() {
        let found = declarations(
            "declare namespace X { class Handle<T> { constructor(fd: number); // no\n close(): Promise<void>; } }
             export interface FsBinding { access(path: string,\n mode: { a: 1; }): void; /* a; */ readonly kX: 1; Handle: typeof X.Handle; }",
        );
        assert_eq!(found["Handle"]["close"], "close(): Promise<void>");
        assert_eq!(found["Handle"]["constructor"], "constructor(fd: number)");
        assert_eq!(found["FsBinding"]["access"], "access(path: string, mode: { a: 1; }): void");
        assert_eq!(found["FsBinding"]["kX"], "kX: 1");
        assert_eq!(found["FsBinding"].len(), 3);
        let found = declarations(
            "declare namespace X { function f(a: number): void; function f(): 1; } interface XBinding { f: typeof X.f; g(): 2 }",
        );
        assert_eq!(
            (of_binding(&found, "f"), of_binding(&found, "g")),
            (Some("f(a: number): void"), Some("g(): 2"))
        );
    }
}
