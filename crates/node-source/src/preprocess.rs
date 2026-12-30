//! What C++'s preprocessor does: the files that a file includes, conditions, and macros.
//!
//! Some macros stay as calls: `CHECK(x)` says more than what it expands to (`kept`). A file that is not in the pinned source is a header
//! of the system or of a library that is not read; its name is remembered.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use anyhow::{Context, Result, bail};

use crate::token::{Hidden, Place, Tok, Token, tokens};

/// A macro.
#[derive(Clone, Debug)]
pub struct Macro {
    /// The names of its parameters; none for one that is no function.
    pub params: Option<Vec<Rc<str>>>,
    /// Whether the last parameter takes all arguments that are left.
    pub variadic: bool,
    pub body: Rc<Vec<Token>>,
}

/// The files that have been read, by their numbers. Number 0 is what the compiler is told and no file says.
pub struct Files {
    names: Vec<String>,
    numbers: HashMap<String, u32>,
    tokens: HashMap<u32, Rc<Text>>,
}

/// The tokens of a file, and where its directives begin.
struct Text {
    tokens: Vec<Token>,
    directives: Vec<usize>,
}

impl Default for Files {
    fn default() -> Files {
        Files { names: vec!["the command line".to_string()], numbers: HashMap::new(), tokens: HashMap::new() }
    }
}

impl Files {
    pub fn name(&self, file: u32) -> &str {
        self.names.get(file as usize).map_or("?", String::as_str)
    }

    /// The place as `src/node_file.cc:12`.
    pub fn show(&self, place: Place) -> String {
        format!("{}:{}", self.name(place.file), place.line)
    }

    fn number(&mut self, name: &str) -> u32 {
        if let Some(n) = self.numbers.get(name) {
            return *n;
        }
        let n = self.names.len() as u32;
        self.names.push(name.to_string());
        self.numbers.insert(name.to_string(), n);
        n
    }
}

/// The preprocessor: what is known while a file is read.
pub struct Preprocessor<'a> {
    pub root: PathBuf,
    /// The directories that `#include` looks in, from the root.
    pub includes: Vec<String>,
    pub files: &'a mut Files,
    pub macros: HashMap<Rc<str>, Macro>,
    /// The macros that stay as calls.
    pub kept: BTreeSet<&'static str>,
    /// Those that mean here what `fix` says, whatever the source defines them as.
    fixed: BTreeSet<Rc<str>>,
    /// The files that say `#pragma once` and have been read for this file.
    once: BTreeSet<u32>,
    /// The headers whose text an earlier file has brought.
    read: BTreeSet<u32>,
    /// The macros that every file begins with.
    given: Option<HashMap<Rc<str>, Macro>>,
    /// The headers that are not there.
    pub absent: BTreeMap<String, Place>,
    depth: usize,
}

/// A piece of the result that may still hold macros.
struct Expansion<'m> {
    macros: &'m HashMap<Rc<str>, Macro>,
    kept: &'m BTreeSet<&'static str>,
    files: &'m Files,
}

fn hide(hidden: &Hidden, name: &Rc<str>) -> Hidden {
    let mut names = hidden.as_ref().map_or_else(Vec::new, |h| (**h).clone());
    if !names.contains(name) {
        names.push(name.clone());
    }
    Some(Rc::new(names))
}

fn hide_all(hidden: &Hidden, more: &Hidden) -> Hidden {
    match (hidden, more) {
        (None, h) | (h, None) => h.clone(),
        (Some(a), Some(b)) => {
            let mut names = (**a).clone();
            names.extend(b.iter().filter(|n| !a.contains(n)).cloned());
            Some(Rc::new(names))
        }
    }
}

fn is_hidden(token: &Token, name: &str) -> bool {
    token.hidden.as_ref().is_some_and(|h| h.iter().any(|n| &**n == name))
}

/// `#x`: the text of an argument as a string.
fn stringify(arg: &[Token]) -> Tok {
    let mut text = String::new();
    for (i, token) in arg.iter().enumerate() {
        if i > 0 && (token.spaced || token.first) {
            text.push(' ');
        }
        text.push_str(&token.text());
    }
    let written = format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""));
    Tok::Str(text.as_bytes().into(), written.as_str().into())
}

impl Expansion<'_> {
    /// The tokens with every macro in them expanded.
    fn expand(&self, input: &[Token]) -> Vec<Token> {
        let mut rest: Vec<Token> = input.iter().rev().cloned().collect();
        let mut out = Vec::with_capacity(input.len());
        while let Some(token) = rest.pop() {
            let Some(name) = token.ident().cloned() else {
                out.push(token);
                continue;
            };
            // Where the token stands, as the compiler was given the file.
            if &*name == "__LINE__" {
                out.push(Token { tok: Tok::Number(token.place.line.to_string().as_str().into()), ..token });
                continue;
            }
            if &*name == "__FILE__" {
                let file = format!("../{}", self.files.name(token.place.file));
                let written = format!("\"{file}\"");
                out.push(Token { tok: Tok::Str(file.as_bytes().into(), written.as_str().into()), ..token });
                continue;
            }
            let Some(found) = self.macros.get(&name) else {
                out.push(token);
                continue;
            };
            if is_hidden(&token, &name) || self.kept.contains(&*name) {
                out.push(token);
                continue;
            }
            match &found.params {
                None => {
                    let hidden = hide(&token.hidden, &name);
                    let body = self.substitute(&found.body, &[], &[], false, &hidden, &token);
                    rest.extend(body.into_iter().rev());
                }
                Some(params) => {
                    if !rest.last().is_some_and(|t| t.is("(")) {
                        out.push(token);
                        continue;
                    }
                    rest.pop();
                    let Some(args) = arguments(&mut rest, params.len(), found.variadic) else {
                        out.push(token);
                        continue;
                    };
                    let hidden = hide(&token.hidden, &name);
                    let body = self.substitute(&found.body, params, &args, found.variadic, &hidden, &token);
                    rest.extend(body.into_iter().rev());
                }
            }
        }
        out
    }

    /// The body of a macro with its arguments in it.
    fn substitute(
        &self,
        body: &[Token],
        params: &[Rc<str>],
        args: &[Vec<Token>],
        variadic: bool,
        hidden: &Hidden,
        at: &Token,
    ) -> Vec<Token> {
        let argument = |token: &Token| -> Option<&Vec<Token>> {
            let name = token.ident()?;
            let i = params
                .iter()
                .position(|p| p == name || (variadic && &**p == "..." && &**name == "__VA_ARGS__"))?;
            args.get(i)
        };
        let mut out: Vec<Token> = Vec::new();
        let put = |out: &mut Vec<Token>, token: &Token| {
            let mut token = token.clone();
            // What a macro writes is where the macro is used.
            token.place = at.place;
            token.first = false;
            token.hidden = hide_all(&token.hidden, hidden);
            out.push(token);
        };
        let mut i = 0;
        while i < body.len() {
            let token = &body[i];
            if token.is("#")
                && let Some(arg) = body.get(i + 1).and_then(argument)
            {
                put(&mut out, &Token { tok: stringify(arg), ..token.clone() });
                i += 2;
                continue;
            }
            if token.is_ident("__VA_OPT__") && body.get(i + 1).is_some_and(|t| t.is("(")) {
                let (mut depth, mut end) = (0, i + 1);
                while end < body.len() {
                    depth += i32::from(body[end].is("(")) - i32::from(body[end].is(")"));
                    if depth == 0 {
                        break;
                    }
                    end += 1;
                }
                if args.last().is_some_and(|a| !a.is_empty()) && variadic {
                    out.extend(self.substitute(&body[i + 2..end], params, args, variadic, hidden, at));
                }
                i = end + 1;
                continue;
            }
            if token.is("##") && !out.is_empty() {
                let next = body.get(i + 1);
                let right: Vec<Token> = match next.map(|t| (t, argument(t))) {
                    Some((_, Some(arg))) => arg.clone(),
                    Some((t, None)) => vec![t.clone()],
                    None => vec![],
                };
                i += 2;
                let Some((first, more)) = right.split_first() else { continue };
                let left = out.pop();
                // `, ## __VA_ARGS__` keeps the comma where there are arguments.
                if left.as_ref().is_some_and(|l| l.is(",")) {
                    out.extend(left);
                    put(&mut out, first);
                } else if let Some(left) = left {
                    let text = left.text() + &first.text();
                    for pasted in tokens(&text, at.place.file) {
                        put(&mut out, &Token { spaced: left.spaced, ..pasted });
                    }
                }
                for token in more {
                    put(&mut out, token);
                }
                continue;
            }
            if let Some(arg) = argument(token) {
                let pasted = body.get(i + 1).is_some_and(|t| t.is("##"));
                if pasted {
                    if arg.is_empty() {
                        // Nothing to paste to: what comes after stands alone. `, ## __VA_ARGS__` without arguments loses its comma.
                        i += 2;
                        if let Some(next) = body.get(i) {
                            match argument(next) {
                                Some(arg) => arg.iter().for_each(|t| put(&mut out, t)),
                                None => put(&mut out, next),
                            }
                            i += 1;
                        }
                        continue;
                    }
                    arg.iter().for_each(|t| put(&mut out, t));
                } else {
                    for (n, token) in self.expand(arg).into_iter().enumerate() {
                        let spaced = if n == 0 { body[i].spaced } else { token.spaced };
                        out.push(Token {
                            hidden: hide_all(&token.hidden, hidden),
                            first: false,
                            spaced,
                            ..token
                        });
                    }
                }
                i += 1;
                continue;
            }
            let before_no_arguments = token.is(",")
                && body.get(i + 1).is_some_and(|t| t.is("##"))
                && body.get(i + 2).and_then(argument).is_some_and(Vec::is_empty);
            if before_no_arguments {
                i += 3;
                continue;
            }
            put(&mut out, token);
            i += 1;
        }
        out
    }
}

/// The arguments of a macro up to the closing parenthesis; none when there is no such.
fn arguments(rest: &mut Vec<Token>, params: usize, variadic: bool) -> Option<Vec<Vec<Token>>> {
    let mut args: Vec<Vec<Token>> = vec![vec![]];
    let mut depth = 0;
    let mut taken = Vec::new();
    while let Some(token) = rest.pop() {
        taken.push(token.clone());
        if token.is("(") || token.is("{") || token.is("[") {
            depth += i32::from(token.is("("));
        } else if token.is(")") {
            if depth == 0 {
                while args.len() < params {
                    args.push(vec![]);
                }
                return Some(args);
            }
            depth -= 1;
        } else if token.is(",") && depth == 0 && !(variadic && args.len() == params) {
            args.push(vec![]);
            continue;
        }
        if let Some(last) = args.last_mut() {
            last.push(token);
        }
    }
    rest.extend(taken.into_iter().rev());
    None
}

impl<'a> Preprocessor<'a> {
    pub fn new(
        root: &Path,
        includes: &[&str],
        kept: &[&'static str],
        files: &'a mut Files,
    ) -> Preprocessor<'a> {
        Preprocessor {
            root: root.to_path_buf(),
            includes: includes.iter().map(ToString::to_string).collect(),
            files,
            macros: HashMap::new(),
            kept: kept.iter().copied().collect(),
            fixed: BTreeSet::new(),
            once: BTreeSet::new(),
            read: BTreeSet::new(),
            given: None,
            absent: BTreeMap::new(),
            depth: 0,
        }
    }

    /// Defines a macro as a line of a file does: `NODE_ARCH "x64"`.
    pub fn define(&mut self, line: &str) {
        let line: Vec<Token> = tokens(line, 0);
        self.define_tokens(&line);
    }

    /// Defines a macro that no file can define otherwise.
    pub fn fix(&mut self, line: &str) {
        self.define(line);
        self.fixed.extend(tokens(line, 0).first().and_then(Token::ident).cloned());
    }

    /// The tokens of a line with its macros expanded.
    pub fn line(&self, line: &str) -> Vec<Token> {
        self.expand(&tokens(line, 0))
    }

    fn define_tokens(&mut self, line: &[Token]) {
        let Some(name) = line.first().and_then(Token::ident) else { return };
        if self.fixed.contains(name) {
            return;
        }
        let is_function = line.get(1).is_some_and(|t| t.is("(") && !t.spaced);
        let (mut params, mut variadic, mut body) = (None, false, 1);
        if is_function {
            let mut names: Vec<Rc<str>> = Vec::new();
            body = 2;
            while body < line.len() && !line[body].is(")") {
                if let Some(param) = line[body].ident() {
                    names.push(param.clone());
                    if line.get(body + 1).is_some_and(|t| t.is("...")) {
                        variadic = true;
                        body += 1;
                    }
                } else if line[body].is("...") {
                    variadic = true;
                    names.push("...".into());
                }
                body += 1;
            }
            body += 1;
            params = Some(names);
        }
        let found = Macro { params, variadic, body: Rc::new(line.get(body..).unwrap_or_default().to_vec()) };
        self.macros.insert(name.clone(), found);
    }

    fn expand(&self, tokens: &[Token]) -> Vec<Token> {
        Expansion { macros: &self.macros, kept: &self.kept, files: self.files }.expand(tokens)
    }

    /// Where an included file is, from the root.
    fn find(&self, name: &str, from: u32, quoted: bool) -> Option<String> {
        let here = Path::new(self.files.name(from)).parent().map(Path::to_path_buf).unwrap_or_default();
        let beside = quoted.then(|| here.join(name));
        beside
            .into_iter()
            .chain(self.includes.iter().map(|d| Path::new(d).join(name)))
            .map(|path| normal(&path))
            .find(|path| self.root.join(path).is_file())
    }

    /// The tokens of a file and of all that it includes, with every macro expanded. Each file begins with the macros that were given at first. Of a
    /// header that an earlier file has brought, only the directives count: its text is there already.
    pub fn read(&mut self, name: &str) -> Result<Vec<Token>> {
        let given = self.given.get_or_insert_with(|| self.macros.clone()).clone();
        self.macros = given;
        self.once.clear();
        self.depth = 0;
        let mut out = Vec::new();
        self.read_into(name, &mut out)?;
        Ok(out)
    }

    fn read_into(&mut self, name: &str, out: &mut Vec<Token>) -> Result<()> {
        let number = self.files.number(name);
        if self.once.contains(&number) {
            return Ok(());
        }
        if self.depth > 100 {
            bail!("{name} is included too deep");
        }
        let text = match self.files.tokens.get(&number) {
            Some(text) => text.clone(),
            None => {
                let source =
                    std::fs::read(self.root.join(name)).with_context(|| format!("reading {name}"))?;
                let tokens = tokens(&String::from_utf8_lossy(&source), number);
                let directives =
                    (0..tokens.len()).filter(|i| tokens[*i].first && tokens[*i].is("#")).collect();
                let read = Rc::new(Text { tokens, directives });
                self.files.tokens.insert(number, read.clone());
                read
            }
        };
        let (all, is_there) = (&text.tokens, !self.read.insert(number));
        self.depth += 1;
        // For each condition that is open: whether its part is read, whether one was, and whether what is around it is read.
        let mut open: Vec<(bool, bool, bool)> = Vec::new();
        let mut text_before: Vec<Token> = Vec::new();
        let mut i = 0;
        for next in text.directives.iter().copied().chain(std::iter::once(all.len())) {
            let is_read = open.last().is_none_or(|o| o.0);
            if is_read && !is_there {
                text_before.extend_from_slice(&all[i..next]);
            }
            i = next;
            if i == all.len() {
                break;
            }
            let end = all[i + 1..].iter().position(|t| t.first).map_or(all.len(), |n| i + 1 + n);
            let (line, place) = (&all[i + 1..end], all[i].place);
            i = end;
            let Some(word) = line.first().and_then(Token::ident).cloned() else { continue };
            let line = &line[1..];
            // Macros count from where they are defined, so what stands before is expanded now.
            if is_read && !text_before.is_empty() && matches!(&*word, "define" | "undef" | "include") {
                out.extend(self.expand(&text_before));
                text_before.clear();
            }
            match &*word {
                "if" | "ifdef" | "ifndef" => {
                    let holds = is_read
                        && match &*word {
                            "if" => self.condition(line, place)?,
                            _ => {
                                let name =
                                    line.first().and_then(Token::ident).context("#ifdef without a name")?;
                                self.macros.contains_key(name) == (&*word == "ifdef")
                            }
                        };
                    open.push((holds, holds, is_read));
                }
                "elif" | "elifdef" | "elifndef" => {
                    let (_, done, around) = *open.last().context("#elif without #if")?;
                    let holds = around && !done && self.condition(line, place)?;
                    if let Some(last) = open.last_mut() {
                        *last = (holds, done || holds, around);
                    }
                }
                "else" => {
                    if let Some(last) = open.last_mut() {
                        *last = (last.2 && !last.1, true, last.2);
                    }
                }
                "endif" => {
                    open.pop();
                }
                _ if !is_read => {}
                "define" => self.define_tokens(line),
                "undef" => {
                    if let Some(name) = line.first().and_then(Token::ident) {
                        self.macros.remove(name);
                    }
                }
                "include" => self.include(line, number, place, out)?,
                "pragma" if line.first().is_some_and(|t| t.is_ident("once")) => {
                    self.once.insert(number);
                }
                "error" => bail!("{}: #error is reached", self.files.show(place)),
                _ => {}
            }
        }
        out.extend(self.expand(&text_before));
        self.depth -= 1;
        Ok(())
    }

    fn include(&mut self, line: &[Token], from: u32, place: Place, out: &mut Vec<Token>) -> Result<()> {
        let expanded;
        let line = if line.first().is_some_and(|t| t.ident().is_some()) {
            expanded = self.expand(line);
            &expanded[..]
        } else {
            line
        };
        let (name, quoted) = match line.first().map(|t| &t.tok) {
            Some(Tok::Str(bytes, _)) => (String::from_utf8_lossy(bytes).into_owned(), true),
            Some(Tok::Punct("<")) => {
                let end = line.iter().position(|t| t.is(">")).unwrap_or(line.len());
                (line[1..end].iter().map(Token::text).collect::<String>(), false)
            }
            _ => bail!("{}: an #include without a name", self.files.show(place)),
        };
        match self.find(&name, from, quoted) {
            Some(path) => self.read_into(&path, out),
            None => {
                self.absent.entry(name).or_insert(place);
                Ok(())
            }
        }
    }

    /// Whether the condition of an `#if` holds.
    fn condition(&self, line: &[Token], place: Place) -> Result<bool> {
        let mut asked: Vec<Token> = Vec::new();
        let mut i = 0;
        while i < line.len() {
            let number =
                |b: bool| Token { tok: Tok::Number(if b { "1" } else { "0" }.into()), ..line[i].clone() };
            if line[i].is_ident("defined") {
                let bare = line.get(i + 1).is_some_and(|t| t.ident().is_some());
                let name = line.get(if bare { i + 1 } else { i + 2 }).and_then(Token::ident);
                asked.push(number(name.is_some_and(|n| self.macros.contains_key(n))));
                i += if bare { 2 } else { 4 };
            } else if line[i].ident().is_some_and(|n| n.starts_with("__has_")) {
                // `__has_include(<x.h>)`, `__has_attribute(x)`: nothing that the source asks for this way is there.
                let end = line[i..].iter().position(|t| t.is(")")).map_or(line.len(), |n| i + n + 1);
                asked.push(number(false));
                i = end;
            } else {
                asked.push(line[i].clone());
                i += 1;
            }
        }
        let asked = self.expand(&asked);
        let mut reader = Condition { tokens: &asked, at: 0 };
        let value = reader.binary(0).with_context(|| format!("{}: #if", self.files.show(place)))?;
        Ok(value != 0)
    }
}

/// A path without `.` and `..` in it.
fn normal(path: &Path) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for part in path.to_str().unwrap_or_default().split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            part => parts.push(part),
        }
    }
    parts.join("/")
}

/// Reads the value of a number that is written with its suffix.
pub fn integer(text: &str) -> Option<i128> {
    let text: String = text.chars().filter(|c| *c != '\'' && *c != '_').collect();
    let text = text.trim_end_matches(['u', 'U', 'l', 'L', 'z', 'Z']);
    let lower = text.to_ascii_lowercase();
    if let Some(digits) = lower.strip_prefix("0x") {
        return i128::from_str_radix(digits, 16).ok();
    }
    if let Some(digits) = lower.strip_prefix("0b") {
        return i128::from_str_radix(digits, 2).ok();
    }
    if lower.len() > 1 && lower.starts_with('0') && lower.chars().all(|c| c.is_digit(8)) {
        return i128::from_str_radix(&lower, 8).ok();
    }
    lower.parse().ok()
}

/// The expression of an `#if`.
struct Condition<'t> {
    tokens: &'t [Token],
    at: usize,
}

const LEVELS: &[&[&str]] = &[
    &["||"],
    &["&&"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<", ">", "<=", ">="],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

impl Condition<'_> {
    fn takes(&mut self, punct: &str) -> bool {
        let found = self.tokens.get(self.at).is_some_and(|t| t.is(punct));
        self.at += usize::from(found);
        found
    }

    fn binary(&mut self, level: usize) -> Result<i128> {
        let Some(operators) = LEVELS.get(level) else { return self.unary() };
        let mut left = self.binary(level + 1)?;
        while let Some(op) = operators.iter().find(|op| self.tokens.get(self.at).is_some_and(|t| t.is(op))) {
            self.at += 1;
            let right = self.binary(level + 1)?;
            left = match *op {
                "||" => i128::from(left != 0 || right != 0),
                "&&" => i128::from(left != 0 && right != 0),
                "|" => left | right,
                "^" => left ^ right,
                "&" => left & right,
                "==" => i128::from(left == right),
                "!=" => i128::from(left != right),
                "<" => i128::from(left < right),
                ">" => i128::from(left > right),
                "<=" => i128::from(left <= right),
                ">=" => i128::from(left >= right),
                "<<" => left << right,
                ">>" => left >> right,
                "+" => left + right,
                "-" => left - right,
                "*" => left * right,
                _ if right == 0 => bail!("a division by 0"),
                "/" => left / right,
                _ => left % right,
            };
        }
        if level == 0 && self.takes("?") {
            let yes = self.binary(0)?;
            self.takes(":");
            let no = self.binary(0)?;
            return Ok(if left != 0 { yes } else { no });
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<i128> {
        if self.takes("!") {
            return Ok(i128::from(self.unary()? == 0));
        }
        if self.takes("-") {
            return Ok(-self.unary()?);
        }
        if self.takes("+") {
            return self.unary();
        }
        if self.takes("~") {
            return Ok(!self.unary()?);
        }
        if self.takes("(") {
            let value = self.binary(0)?;
            self.takes(")");
            return Ok(value);
        }
        let token = self.tokens.get(self.at).context("it ends too early")?;
        self.at += 1;
        match &token.tok {
            Tok::Number(text) => integer(text).with_context(|| format!("no number: {text}")),
            Tok::Char(c) => Ok(i128::from(*c)),
            // "all remaining identifiers … are replaced with the pp-number 0", and one that is called too.
            Tok::Ident(name) if &**name == "true" => Ok(1),
            Tok::Ident(_) => {
                if self.takes("(") {
                    let mut depth = 1;
                    while depth > 0 && self.at < self.tokens.len() {
                        depth +=
                            i32::from(self.tokens[self.at].is("(")) - i32::from(self.tokens[self.at].is(")"));
                        self.at += 1;
                    }
                }
                Ok(0)
            }
            _ => bail!("no expression at `{}`", token.text()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expanded(defines: &[&str], text: &str) -> String {
        let mut files = Files::default();
        let mut p = Preprocessor::new(Path::new("."), &[], &["CHECK"], &mut files);
        defines.iter().for_each(|d| p.define(d));
        let read = p.expand(&tokens(text, 0));
        read.iter().map(Token::text).collect::<Vec<_>>().join(" ")
    }

    /// spec 021 FR24: macros mean what they do in C++: lists of names, strings, pasted names, and no recursion.
    #[test]
    fn macros_are_expanded() {
        assert_eq!(
            expanded(&["LIST(V) V(a) V(b)", "ONE(x) f(#x, k##x);"], "LIST(ONE)"),
            "f ( \"a\" , ka ) ; f ( \"b\" , kb ) ;"
        );
        assert_eq!(expanded(&["f(x) f(x + 1)"], "f(f(2))"), "f ( f ( 2 + 1 ) + 1 )");
        assert_eq!(
            expanded(&["log(x, ...) g(x, ##__VA_ARGS__)"], "log(1) log(1, 2, 3)"),
            "g ( 1 ) g ( 1 , 2 , 3 )"
        );
        assert_eq!(expanded(&["CHECK(x) no", "A 1"], "CHECK(A)"), "CHECK ( 1 )");
        assert_eq!(expanded(&["EMPTY", "V(a, b) a b"], "V(EMPTY, x<y>(z, w))"), "x < y > ( z , w )");
    }

    /// spec 021 FR24: conditions.
    #[test]
    fn conditions_hold() {
        let mut files = Files::default();
        let mut p = Preprocessor::new(Path::new("."), &[], &[], &mut files);
        p.define("A 3");
        let holds = |text: &str| p.condition(&tokens(text, 0), Place::default()).unwrap();
        assert!(holds("defined(A) && A >= 3 && !defined B"));
        assert!(!holds("A * 1000 + 4 >= 9004 || UNKNOWN"));
        assert!(holds("!UNKNOWN(1, (2)) && (A ? 1 : 0)"));
    }
}
