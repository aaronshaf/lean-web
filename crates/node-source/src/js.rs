//! What Node's own JavaScript asks of the bindings: every `internalBinding('x')` in `lib/`, and what is taken from it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::Result;

use crate::files;

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Ident(String),
    Str(String),
    Punct(char),
    /// Something else: a number, a template, a regular expression.
    Other,
}

/// The tokens of a file as far as names and brackets matter. What is in `${…}` counts as code.
fn tokens(source: &str) -> Vec<Tok> {
    let c: Vec<char> = source.chars().collect();
    let mut out: Vec<Tok> = Vec::new();
    // For each template that is open, how deep the brackets were when its `${` began.
    let mut templates: Vec<usize> = Vec::new();
    let (mut i, mut depth) = (0, 0usize);
    let is_name = |c: char| c.is_alphanumeric() || c == '_' || c == '$' || c == '#';
    while i < c.len() {
        let at = |n: usize| c.get(i + n).copied().unwrap_or('\0');
        match c[i] {
            ' ' | '\n' | '\t' | '\r' => i += 1,
            '/' if at(1) == '/' => {
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
            }
            '/' if at(1) == '*' => {
                i += 2;
                while i < c.len() && !(c[i] == '*' && c.get(i + 1) == Some(&'/')) {
                    i += 1;
                }
                i += 2;
            }
            quote @ ('\'' | '"') => {
                let mut text = String::new();
                i += 1;
                while i < c.len() && c[i] != quote {
                    i += usize::from(c[i] == '\\');
                    text.extend(c.get(i));
                    i += 1;
                }
                i += 1;
                out.push(Tok::Str(text));
            }
            '`' => i = template(&c, i + 1, &mut out, &mut templates, &mut depth),
            '}' if templates.last() == Some(&depth) => {
                templates.pop();
                i = template(&c, i + 1, &mut out, &mut templates, &mut depth);
            }
            '/' if !ends_value(out.last()) => {
                let mut in_class = false;
                i += 1;
                while i < c.len() && c[i] != '\n' && (in_class || c[i] != '/') {
                    in_class = (in_class || c[i] == '[') && c[i] != ']';
                    i += 1 + usize::from(c[i] == '\\');
                }
                i += 1;
                while i < c.len() && is_name(c[i]) {
                    i += 1;
                }
                out.push(Tok::Other);
            }
            d if d.is_ascii_digit() => {
                while i < c.len() && (is_name(c[i]) || c[i] == '.') {
                    i += 1;
                }
                out.push(Tok::Other);
            }
            n if is_name(n) => {
                let start = i;
                while i < c.len() && is_name(c[i]) {
                    i += 1;
                }
                out.push(Tok::Ident(c[start..i].iter().collect()));
            }
            p => {
                match p {
                    '{' => depth += 1,
                    '}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                out.push(Tok::Punct(p));
                i += 1;
            }
        }
    }
    out
}

/// Whether what stands there ends a value, so that `/` divides.
fn ends_value(before: Option<&Tok>) -> bool {
    match before {
        Some(Tok::Ident(word)) => {
            !["return", "typeof", "case", "in", "of", "delete", "void", "throw", "new", "else", "do"]
                .contains(&word.as_str())
        }
        Some(Tok::Punct(p)) => [')', ']', '}'].contains(p),
        Some(_) => true,
        None => false,
    }
}

/// Goes past the text of a template up to its end or to the next `${`.
fn template(
    c: &[char],
    mut i: usize,
    out: &mut Vec<Tok>,
    templates: &mut Vec<usize>,
    depth: &mut usize,
) -> usize {
    while i < c.len() {
        match c[i] {
            '\\' => i += 2,
            '`' => {
                out.push(Tok::Other);
                return i + 1;
            }
            '$' if c.get(i + 1) == Some(&'{') => {
                templates.push(*depth);
                return i + 2;
            }
            _ => i += 1,
        }
    }
    i
}

/// What `lib/` asks for.
#[derive(Default)]
pub struct Asked {
    /// For each binding and each path in it, `os.signals`, the files that ask for it.
    pub members: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
    /// The files that take a binding whole: `...internalBinding('types')`, or give it to a function.
    pub whole: BTreeMap<String, BTreeSet<String>>,
    /// Every name that stands behind a `.`, or is a string, with the files.
    pub names: BTreeMap<String, BTreeSet<String>>,
}

/// The paths that a pattern takes: `{ a, b: c, d: { e } }` has `a`, `b` and `d.e`. It ends at `end`, its `}`.
fn pattern(t: &[Tok], end: usize) -> Option<Vec<Vec<String>>> {
    let (mut depth, mut start) = (0, end);
    loop {
        match t[start] {
            Tok::Punct('}') => depth += 1,
            Tok::Punct('{') => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            break;
        }
        start = start.checked_sub(1)?;
    }
    Some(taken(t, &mut (start + 1)))
}

/// The paths of a pattern from behind its `{` to its `}`.
fn taken(t: &[Tok], i: &mut usize) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    while *i < t.len() && t[*i] != Tok::Punct('}') {
        let (Tok::Ident(name) | Tok::Str(name)) = &t[*i] else {
            *i += 1;
            continue;
        };
        let name = name.clone();
        *i += 1;
        if t.get(*i) == Some(&Tok::Punct(':')) {
            *i += 1;
            if t.get(*i) == Some(&Tok::Punct('{')) {
                *i += 1;
                for inner in taken(t, i) {
                    out.push([vec![name.clone()], inner].concat());
                }
                *i += 1;
                continue;
            }
        }
        out.push(vec![name]);
        // Up to the next one, past its default.
        let mut depth = 0;
        while let Some(token) = t.get(*i) {
            match token {
                Tok::Punct('{' | '(' | '[') => depth += 1,
                Tok::Punct('}') if depth == 0 => break,
                Tok::Punct('}' | ')' | ']') => depth -= 1,
                Tok::Punct(',') if depth == 0 => break,
                _ => {}
            }
            *i += 1;
        }
        if t.get(*i) == Some(&Tok::Punct(',')) {
            *i += 1;
        }
    }
    out
}

/// The names behind a place: `.a.b`, `?.a`.
fn path(t: &[Tok], mut i: usize) -> (Vec<String>, usize) {
    let mut out = Vec::new();
    loop {
        if t.get(i) == Some(&Tok::Punct('?')) && t.get(i + 1) == Some(&Tok::Punct('.')) {
            i += 1;
        }
        match (t.get(i), t.get(i + 1)) {
            (Some(Tok::Punct('.')), Some(Tok::Ident(name))) => {
                out.push(name.clone());
                i += 2;
            }
            _ => return (out, i),
        }
    }
}

impl Asked {
    /// Reads all of `lib/`.
    pub fn of(library: &Path) -> Result<Asked> {
        let mut asked = Asked::default();
        for name in files::with_ending(library, "lib", ".js")? {
            asked.read(&name, &files::text(library, &name)?);
        }
        Ok(asked)
    }

    /// How many files use a member of a binding.
    pub fn uses(&self, binding: &str, member: &str) -> usize {
        let is_it = |path: &String| {
            path.strip_prefix(member).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        let members = self.members.get(binding).into_iter().flatten();
        let named: BTreeSet<&String> =
            members.filter(|(path, _)| is_it(path)).flat_map(|(_, files)| files).collect();
        named.len() + self.whole.get(binding).map_or(0, BTreeSet::len)
    }

    /// How many files use a method or a property of this name.
    pub fn uses_name(&self, name: &str) -> usize {
        self.names.get(name).map_or(0, BTreeSet::len)
    }

    /// Reads a file of `lib/`.
    pub fn read(&mut self, file: &str, source: &str) {
        let t = tokens(source);
        for (i, token) in t.iter().enumerate() {
            let name = match token {
                Tok::Ident(name) if i > 0 && t[i - 1] == Tok::Punct('.') => name,
                Tok::Str(name) => name,
                _ => continue,
            };
            self.names.entry(name.clone()).or_default().insert(file.to_string());
        }
        // The variables that hold a binding, or a part of one.
        let mut variables: Vec<(String, String, Vec<String>)> = Vec::new();
        for i in 0..t.len() {
            let [Tok::Ident(word), Tok::Punct('('), Tok::Str(binding), Tok::Punct(')')] =
                &t[i..(i + 4).min(t.len())]
            else {
                continue;
            };
            if word != "internalBinding" {
                continue;
            }
            let (prefix, end) = path(&t, i + 4);
            self.takes(file, &t, i, end, binding, &prefix, &mut variables);
        }
        for (name, binding, prefix) in variables.clone() {
            for i in 0..t.len() {
                let is_it = t[i] == Tok::Ident(name.clone())
                    && (i == 0
                        || t[i - 1] != Tok::Punct('.')
                        || t.get(i.wrapping_sub(2)) == Some(&Tok::Punct('.')));
                // `name:` in an object or a pattern is another name.
                if !is_it || t.get(i + 1) == Some(&Tok::Punct(':')) {
                    continue;
                }
                let (more, end) = path(&t, i + 1);
                let whole = [prefix.clone(), more].concat();
                self.takes(file, &t, i, end, &binding, &whole, &mut Vec::new());
            }
        }
    }

    /// What is done with a binding, or with a part of it, that stands from `start` to `end`.
    #[allow(clippy::too_many_arguments)]
    fn takes(
        &mut self,
        file: &str,
        t: &[Tok],
        start: usize,
        end: usize,
        binding: &str,
        prefix: &[String],
        variables: &mut Vec<(String, String, Vec<String>)>,
    ) {
        let mut add = |path: &[String]| {
            let members = self.members.entry(binding.to_string()).or_default();
            members.entry(path.join(".")).or_default().insert(file.to_string());
        };
        let before = |n: usize| start.checked_sub(n).and_then(|i| t.get(i));
        // `x = internalBinding(…)` and `x ??= internalBinding(…)`
        let mut target = 2;
        if before(1) == Some(&Tok::Punct('=')) {
            while before(target) == Some(&Tok::Punct('?')) {
                target += 1;
            }
            match before(target) {
                Some(Tok::Punct('}')) => {
                    let paths = start.checked_sub(target).and_then(|end| pattern(t, end)).unwrap_or_default();
                    paths.iter().for_each(|p| add(&[prefix, p].concat()));
                    return;
                }
                Some(Tok::Ident(name)) if before(target + 1) != Some(&Tok::Punct('.')) => {
                    variables.push((name.clone(), binding.to_string(), prefix.to_vec()));
                    if !prefix.is_empty() {
                        add(prefix);
                    }
                    return;
                }
                _ => {}
            }
        }
        if !prefix.is_empty() {
            add(prefix);
            return;
        }
        let is_spread = before(1) == Some(&Tok::Punct('.')) && before(2) == Some(&Tok::Punct('.'));
        let is_given = matches!(before(1), Some(Tok::Punct('(' | ',')))
            && matches!(t.get(end), Some(Tok::Punct(',' | ')')));
        if is_spread || is_given || t.get(end) == Some(&Tok::Punct('[')) {
            self.whole.entry(binding.to_string()).or_default().insert(file.to_string());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asked(source: &str) -> Vec<String> {
        let mut asked = Asked::default();
        asked.read("x.js", source);
        let members = asked.members.iter().flat_map(|(b, m)| m.keys().map(move |k| format!("{b}: {k}")));
        members.chain(asked.whole.keys().map(|b| format!("{b}: all"))).collect()
    }

    /// spec 021 FR1: what `lib/` takes from a binding is found in each form that it has there.
    #[test]
    fn members_that_are_asked_for_are_found() {
        assert_eq!(
            asked("const { a, b: c, d: { e, f: g }, h = 1 } = internalBinding('x');"),
            ["x: a", "x: b", "x: d.e", "x: d.f", "x: h"]
        );
        assert_eq!(
            asked("if (internalBinding('config').hasIntl) y(internalBinding('os').getOSInformation());"),
            ["config: hasIntl", "os: getOSInformation"]
        );
        assert_eq!(
            asked(
                "let b; b ??= internalBinding('uv'); f(b.UV_EOF, /b.no/, `${b.errname(1)} b.no`); const { q } = b; // b.no"
            ),
            ["uv: UV_EOF", "uv: errname", "uv: q"]
        );
        assert_eq!(
            asked("const c = internalBinding('constants').os; c.signals; const { errno } = c;"),
            ["constants: os", "constants: os.errno", "constants: os.signals"]
        );
        assert_eq!(
            asked("module.exports = { ...internalBinding('types'), a: 1 / 2 / internalBinding('y').z };"),
            ["y: z", "types: all"]
        );
        assert_eq!(asked("const v = internalBinding('v8'); keys(v); x.v.no; ({ v: 1 });"), ["v8: all"]);
    }
}
