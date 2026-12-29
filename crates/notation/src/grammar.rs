//! Productions: the grammar notation of ECMA-262 §5.1.5, as `<emu-grammar>` writes it.
//!
//! The notation writes grammars the way the standard's source does, with `<`, `∈` and `∉` for the
//! HTML entities, so one reader and one printer serve both.

use anyhow::{Context, Result, bail, ensure};

/// How a right-hand side sets a parameter of a nonterminal: `+P`, `~P`, `?P`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Argument {
    pub mode: char,
    pub param: String,
}

/// One symbol of a right-hand side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Symbol {
    /// `` `if` ``
    Terminal(String),
    /// `Statement[?Yield]`
    Nonterminal(String, Vec<Argument>),
    /// `<TAB>`, or `<U+0009>`
    Named(String),
    /// `U+0000 through U+001F`, by the digits
    Interval(String, String),
    /// `s?`
    Optional(Box<Symbol>),
    /// `SourceCharacter but not LineTerminator`, `… but not one of A or B`; `false` when the excluded
    /// symbols stand side by side, without “or”.
    ButNot(Box<Symbol>, Vec<Symbol>, bool),
    /// `> any Unicode code point`
    Prose(String),
    /// `[no LineTerminator here]`
    NoLineTerminator,
    /// `[lookahead != …]`: the relation as written, and what it is compared with.
    Lookahead(String, Lookahead),
    /// `[> but only if …]`
    OnlyIf(String),
    /// `[empty]`
    Empty,
}

impl Symbol {
    /// The nonterminal the symbol stands for, through `?` and `but not`.
    pub fn nonterminal(&self) -> Option<&str> {
        match self {
            Symbol::Nonterminal(name, _) => Some(name),
            Symbol::Optional(inner) | Symbol::ButNot(inner, ..) => inner.nonterminal(),
            _ => None,
        }
    }
}

/// What `lookahead` is compared with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lookahead {
    /// One sequence: `` `let` `[` ``.
    Sequence(Vec<Symbol>),
    /// `{ a, b c }`
    Set(Vec<Vec<Symbol>>),
    /// A nonterminal, for all it expands to.
    Nonterminal(String),
}

/// One alternative of a production.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alternative {
    /// `[+P]` and `[~P]` in front.
    pub guards: Vec<Argument>,
    pub symbols: Vec<Symbol>,
    /// `#parencover`, a name the standard gives the alternative.
    pub label: Option<String>,
}

/// The alternatives of a production.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Alternatives {
    /// One per line.
    Lines(Vec<Alternative>),
    /// `one of`: terminals, in the lines the standard gives them.
    OneOf(Vec<Vec<Symbol>>),
}

/// A production.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    pub name: String,
    pub params: Vec<String>,
    /// `:`, `::` or `:::`.
    pub colons: String,
    pub alternatives: Alternatives,
}

impl Production {
    /// The alternatives, one by one.
    pub fn each(&self) -> Vec<Alternative> {
        match &self.alternatives {
            Alternatives::Lines(lines) => lines.clone(),
            Alternatives::OneOf(rows) => rows
                .iter()
                .flatten()
                .map(|s| Alternative { guards: vec![], symbols: vec![s.clone()], label: None })
                .collect(),
        }
    }
}

impl Production {
    /// One production for each alternative.
    pub fn apart(self) -> Vec<Production> {
        match &self.alternatives {
            Alternatives::Lines(lines) if lines.len() > 1 => {
                let one = |line: &Alternative| Alternatives::Lines(vec![line.clone()]);
                lines.iter().map(|line| Production { alternatives: one(line), ..self.clone() }).collect()
            }
            _ => vec![self],
        }
    }
}

/// Reads the text of a grammar.
struct Reader<'a> {
    rest: &'a str,
}

impl<'a> Reader<'a> {
    fn space(&mut self) {
        self.rest = self.rest.trim_start_matches(' ');
    }

    /// Read `mark` if it is next.
    fn take(&mut self, mark: &str) -> bool {
        match self.rest.strip_prefix(mark) {
            Some(rest) => {
                self.rest = rest;
                true
            }
            None => false,
        }
    }

    fn expect(&mut self, mark: &str) -> Result<()> {
        ensure!(self.take(mark), "expected `{mark}` at `{}`", self.rest);
        Ok(())
    }

    /// The text up to `mark`, and past it.
    fn until(&mut self, mark: &str) -> Result<&'a str> {
        let (text, rest) =
            self.rest.split_once(mark).with_context(|| format!("no `{mark}` after `{}`", self.rest))?;
        self.rest = rest;
        Ok(text)
    }

    fn name(&mut self) -> Result<String> {
        let len =
            self.rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(self.rest.len());
        ensure!(len > 0, "expected a name at `{}`", self.rest);
        let (name, rest) = self.rest.split_at(len);
        self.rest = rest;
        Ok(name.to_string())
    }

    /// `[+In, ?Yield]`, after the bracket.
    fn arguments(&mut self) -> Result<Vec<Argument>> {
        let text = self.until("]")?;
        text.split(',')
            .map(|item| {
                let item = item.trim();
                let mode = item.chars().next().context("an empty argument")?;
                ensure!("+~?".contains(mode), "an argument is +P, ~P or ?P, not `{item}`");
                Ok(Argument { mode, param: item[1..].to_string() })
            })
            .collect()
    }

    fn terminal(&mut self) -> Result<Symbol> {
        self.expect("`")?;
        // `` ``` `` is the terminal `` ` ``; in a row of terminals it is written `&grave;`.
        if self.take("``") {
            return Ok(Symbol::Terminal("`".to_string()));
        }
        Ok(Symbol::Terminal(self.until("`")?.replace("&grave;", "`")))
    }

    /// A symbol, without what can follow it.
    fn simple(&mut self) -> Result<Symbol> {
        if self.rest.starts_with('`') {
            return self.terminal();
        }
        if self.take("<") {
            return Ok(Symbol::Named(self.until(">")?.to_string()));
        }
        if self.take("U+") {
            let low = self.name()?;
            self.expect(" through U+")?;
            return Ok(Symbol::Interval(low, self.name()?));
        }
        let name = self.name()?;
        let arguments = if self.take("[") { self.arguments()? } else { vec![] };
        Ok(Symbol::Nonterminal(name, arguments))
    }

    /// The symbols up to the end, or to `,` or `}` inside a lookahead set.
    fn sequence(&mut self, inside: bool) -> Result<Vec<Symbol>> {
        let mut symbols = Vec::new();
        loop {
            self.space();
            let label = !inside && self.rest.starts_with('#');
            if self.rest.is_empty() || label || (inside && self.rest.starts_with([',', '}', ']'])) {
                return Ok(symbols);
            }
            symbols.push(self.symbol()?);
        }
    }

    fn symbol(&mut self) -> Result<Symbol> {
        if self.take("[no LineTerminator here]") {
            return Ok(Symbol::NoLineTerminator);
        }
        if self.take("[empty]") {
            return Ok(Symbol::Empty);
        }
        if self.take("[> but only if ") {
            return Ok(Symbol::OnlyIf(self.until("]")?.to_string()));
        }
        if self.take("[lookahead ") {
            return self.lookahead();
        }
        if self.take("> ") {
            let text = std::mem::take(&mut self.rest);
            return Ok(Symbol::Prose(text.to_string()));
        }
        let mut symbol = self.simple()?;
        if self.take("?") {
            symbol = Symbol::Optional(Box::new(symbol));
        }
        if self.take(" but not one of ") {
            let mut excluded = vec![self.simple()?];
            let or = self.rest.starts_with(" or ");
            while self.take(if or { " or " } else { " " }) {
                excluded.push(self.simple()?);
            }
            return Ok(Symbol::ButNot(Box::new(symbol), excluded, or));
        }
        if self.take(" but not ") {
            return Ok(Symbol::ButNot(Box::new(symbol), vec![self.simple()?], true));
        }
        Ok(symbol)
    }

    fn lookahead(&mut self) -> Result<Symbol> {
        let relation = self.until(" ")?.to_string();
        let compared = if self.take("{") {
            let mut set = Vec::new();
            loop {
                set.push(self.sequence(true)?);
                if self.take("}") {
                    break;
                }
                self.expect(",")?;
            }
            Lookahead::Set(set)
        } else if matches!(relation.as_str(), "∈" | "∉") {
            Lookahead::Nonterminal(self.name()?)
        } else {
            Lookahead::Sequence(self.sequence(true)?)
        };
        self.expect("]")?;
        Ok(Symbol::Lookahead(relation, compared))
    }

    fn alternative(&mut self) -> Result<Alternative> {
        self.space();
        let mut guards = Vec::new();
        while self.rest.starts_with("[+") || self.rest.starts_with("[~") {
            self.expect("[")?;
            guards.extend(self.arguments()?);
            self.space();
        }
        let symbols = self.sequence(false)?;
        let label = if self.take("#") { Some(std::mem::take(&mut self.rest).to_string()) } else { None };
        Ok(Alternative { guards, symbols, label })
    }
}

/// One alternative, from its text.
pub fn alternative(text: &str) -> Result<Alternative> {
    let mut reader = Reader { rest: text };
    let alternative = reader.alternative().with_context(|| format!("in `{text}`"))?;
    ensure!(!alternative.symbols.is_empty(), "an alternative without symbols is `[empty]`");
    Ok(alternative)
}

/// The left-hand side of a production, from its line: name, parameters, colons, and what follows.
fn left(line: &str) -> Result<(String, Vec<String>, String, &str)> {
    let mut reader = Reader { rest: line };
    let name = reader.name()?;
    let params = match reader.take("[") {
        true => reader.until("]")?.split(',').map(|p| p.trim().to_string()).collect(),
        false => vec![],
    };
    reader.space();
    let len = reader.rest.find(|c| c != ':').unwrap_or(reader.rest.len());
    let (colons, rest) = reader.rest.split_at(len);
    ensure!((1..=3).contains(&len), "expected `:`, `::` or `:::` in `{line}`");
    Ok((name, params, colons.to_string(), rest.trim_start()))
}

/// A line in front of a production that keeps the standard's formatter from changing it.
pub const KEEP_FORMAT: &str = "// emu-format ignore";

/// Productions, from their lines without common indentation: a left-hand side, its alternatives two
/// spaces deeper, an empty line between productions.
pub fn productions(lines: &[&str]) -> Result<Vec<Production>> {
    let mut out: Vec<Production> = Vec::new();
    for line in lines {
        if line.trim().is_empty() || *line == KEEP_FORMAT {
            continue;
        }
        if !line.starts_with(' ') {
            let (name, params, colons, rest) = left(line)?;
            let alternatives = match rest {
                "" => Alternatives::Lines(vec![]),
                "one of" => Alternatives::OneOf(vec![]),
                rest if rest.starts_with("one of ") => {
                    let mut reader = Reader { rest: &rest["one of ".len()..] };
                    Alternatives::OneOf(vec![reader.sequence(false).with_context(|| format!("in `{line}`"))?])
                }
                rest => Alternatives::Lines(vec![alternative(rest)?]),
            };
            out.push(Production { name, params, colons, alternatives });
            continue;
        }
        let production = out.last_mut().with_context(|| format!("an alternative of nothing: `{line}`"))?;
        match &mut production.alternatives {
            Alternatives::Lines(lines) => lines.push(alternative(line.trim())?),
            Alternatives::OneOf(rows) => {
                let mut reader = Reader { rest: line.trim() };
                rows.push(reader.sequence(false).with_context(|| format!("in `{line}`"))?);
            }
        }
    }
    for production in &out {
        ensure!(!production.each().is_empty(), "`{}` has no alternative", production.name);
    }
    Ok(out)
}

/// A symbol as the notation writes it.
pub fn show_symbol(symbol: &Symbol) -> String {
    match symbol {
        Symbol::Terminal(text) => format!("`{text}`"),
        Symbol::Nonterminal(name, arguments) => {
            let mut text = name.clone();
            if !arguments.is_empty() {
                text += &format!("[{}]", show_arguments(arguments));
            }
            text
        }
        Symbol::Named(name) => format!("<{name}>"),
        Symbol::Interval(low, high) => format!("U+{low} through U+{high}"),
        Symbol::Optional(inner) => format!("{}?", show_symbol(inner)),
        Symbol::ButNot(inner, excluded, or) => {
            let one_of = if excluded.len() > 1 { " one of" } else { "" };
            let excluded: Vec<_> = excluded.iter().map(show_symbol).collect();
            let or = if *or { " or " } else { " " };
            format!("{} but not{one_of} {}", show_symbol(inner), excluded.join(or))
        }
        Symbol::Prose(text) => format!("> {text}"),
        Symbol::NoLineTerminator => "[no LineTerminator here]".to_string(),
        Symbol::Lookahead(relation, compared) => {
            let compared = match compared {
                Lookahead::Sequence(symbols) => show_symbols(symbols),
                Lookahead::Set(set) => {
                    format!("{{ {} }}", set.iter().map(|s| show_symbols(s)).collect::<Vec<_>>().join(", "))
                }
                Lookahead::Nonterminal(name) => name.clone(),
            };
            format!("[lookahead {relation} {compared}]")
        }
        Symbol::OnlyIf(text) => format!("[> but only if {text}]"),
        Symbol::Empty => "[empty]".to_string(),
    }
}

fn show_arguments(arguments: &[Argument]) -> String {
    arguments.iter().map(|a| format!("{}{}", a.mode, a.param)).collect::<Vec<_>>().join(", ")
}

/// Symbols, separated by spaces.
pub fn show_symbols(symbols: &[Symbol]) -> String {
    symbols.iter().map(show_symbol).collect::<Vec<_>>().join(" ")
}

/// An alternative.
pub fn show_alternative(alternative: &Alternative) -> String {
    let guards = match alternative.guards.is_empty() {
        true => String::new(),
        false => format!("[{}] ", show_arguments(&alternative.guards)),
    };
    let label = alternative.label.as_ref().map_or_else(String::new, |l| format!(" #{l}"));
    guards + &show_symbols(&alternative.symbols) + &label
}

/// The left-hand side of a production, with its colons.
pub fn show_left(production: &Production) -> String {
    let params = match production.params.is_empty() {
        true => String::new(),
        false => format!("[{}]", production.params.join(", ")),
    };
    format!("{}{params} {}", production.name, production.colons)
}

/// A row of terminals after `one of`.
fn show_row(row: &[Symbol]) -> String {
    let grave = |s: &Symbol| match s {
        Symbol::Terminal(text) => format!("`{}`", text.replace('`', "&grave;")),
        _ => show_symbol(s),
    };
    row.iter().map(grave).collect::<Vec<_>>().join(" ")
}

/// A production on one line for each of its alternatives, as a rule is written: `A : b`, or
/// `A :: one of` with its terminals.
pub fn show_lines(production: &Production) -> Vec<String> {
    let left = show_left(production);
    match &production.alternatives {
        Alternatives::Lines(lines) => {
            lines.iter().map(|a| format!("{left} {}", show_alternative(a))).collect()
        }
        Alternatives::OneOf(rows) => rows.iter().map(|r| format!("{left} one of {}", show_row(r))).collect(),
    }
}

/// Productions, each with its alternatives under it and an empty line between them.
pub fn show_productions(productions: &[Production]) -> Vec<String> {
    let mut out = Vec::new();
    for production in productions {
        if !out.is_empty() {
            out.push(String::new());
        }
        match &production.alternatives {
            Alternatives::Lines(lines) => {
                out.push(show_left(production));
                out.extend(lines.iter().map(|a| format!("  {}", show_alternative(a))));
            }
            Alternatives::OneOf(rows) => {
                out.push(format!("{} one of", show_left(production)));
                out.extend(rows.iter().map(|r| format!("  {}", show_row(r))));
            }
        }
    }
    out
}

/// The entities the standard's source uses in grammars, and the characters they stand for.
const ENTITIES: &[(&str, &str)] = &[
    ("&lt;", "<"),
    ("&gt;", ">"),
    ("&isin;", "∈"),
    ("&notin;", "∉"),
    ("&amp;", "&"),
    ("&le;", "≤"),
    ("&ldquo;", "“"),
    ("&rdquo;", "”"),
];

/// The text of a grammar with entities undone, `&grave;` aside.
pub fn from_html(text: &str) -> String {
    ENTITIES.iter().fold(text.to_string(), |text, (entity, character)| text.replace(entity, character))
}

/// The text of a grammar as the standard's source writes it.
pub fn to_html(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        // A condition keeps its `>`.
        if rest.starts_with("[> ")
            && let Some(end) = rest.find(']')
        {
            out.push_str(&rest[..=end].replace('≤', "&le;"));
            rest = &rest[end + 1..];
            continue;
        }
        if let Some(after) = rest.strip_prefix("&grave;") {
            out.push_str("&grave;");
            rest = after;
            continue;
        }
        let shown = match c {
            '&' => Some("&amp;"),
            '∈' => Some("&isin;"),
            '∉' => Some("&notin;"),
            '≤' => Some("&le;"),
            '“' => Some("&ldquo;"),
            '”' => Some("&rdquo;"),
            '<' => Some("&lt;"),
            '>' => Some("&gt;"),
            _ => None,
        };
        match shown {
            Some(entity) => out.push_str(entity),
            None => out.push(c),
        }
        rest = &rest[c.len_utf8()..];
    }
    out
}

/// The kinds of `lookahead` relation: whether the sequence must be there.
pub fn must_match(relation: &str) -> Result<bool> {
    match relation {
        "==" | "=" | "∈" => Ok(true),
        "!=" | "≠" | "∉" => Ok(false),
        _ => bail!("no lookahead relation `{relation}`"),
    }
}
