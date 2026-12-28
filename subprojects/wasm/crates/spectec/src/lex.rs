//! The lexical structure of SpecTec.

use crate::int::Z;
use crate::source::*;

/// A token. Whether an identifier in capitals is a variable depends on the variables declared
/// before it, so that the parser decides it.
#[derive(Clone, Debug, PartialEq)]
pub enum T {
    LParen,
    RParen,
    LBrack,
    RBrack,
    LBrace,
    RBrace,
    Colon,
    ColonSub,
    Semicolon,
    Comma,
    CommaNl,
    Dot,
    Dot2,
    Dot3,
    Bar,
    NlBar,
    BarBar,
    Dash,
    BigAnd,
    BigOr,
    BigForall,
    BigExists,
    BigAdd,
    BigMul,
    BigCat,
    NlNl,
    NlNlNl,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    Approx,
    Sim,
    Equiv,
    Assign,
    Sub,
    Sup,
    EqCat,
    EqSub,
    EquivSub,
    ApproxSub,
    SimSub,
    And,
    Or,
    Impl,
    Dimpl,
    Quest,
    Plus,
    Minus,
    Star,
    Slash,
    Backslash,
    Up,
    Cat,
    PlusMinus,
    MinusPlus,
    Arrow,
    Arrow2,
    ArrowSub,
    Arrow2Sub,
    SqArrow,
    SqArrowSub,
    SqArrowStar,
    SqArrowStarSub,
    Mem,
    NotMem,
    Prec,
    Succ,
    PrecSub,
    SuccSub,
    Turnstile,
    Tilesturn,
    TurnstileSub,
    TilesturnSub,
    Dollar,
    Tick,
    Bot,
    Top,
    Hole,
    HoleN(usize),
    MultiHole,
    Nothing,
    Fuse,
    FuseFuse,
    Latex,
    KBool,
    KNat,
    KInt,
    KRat,
    KReal,
    KText,
    KSyntax,
    KGrammar,
    KRelation,
    KRule,
    KVar,
    KDef,
    KIf,
    KOtherwise,
    HintLParen,
    KEps,
    KInfinity,
    BoolLit(bool),
    NatLit(Z),
    HexLit(Z),
    CharLit(Z),
    TextLit(Bytes),
    Id(IdTok),
    DotId(Name),
    DotIdSub(Name),
    Eof,
}

/// An identifier: `upper` when it starts with a capital or an underscore, `tick` when a
/// backquote turns a variable into an atom and an atom into a variable, `sub` when it ends with
/// an underscore, `lparen` when a parenthesis follows immediately (the token includes it).
#[derive(Clone, Debug, PartialEq)]
pub struct IdTok {
    pub name: Name,
    pub upper: bool,
    pub tick: bool,
    pub sub: bool,
    pub lparen: bool,
}

#[derive(Clone, Debug)]
pub struct Tok {
    pub t: T,
    pub at: Region,
}

/// The operators, longest first where one is the start of another.
const SYMBOLS: &[(&str, T)] = &[
    ("(/\\)", T::BigAnd),
    ("(\\/)", T::BigOr),
    ("(++)", T::BigCat),
    ("(!)", T::BigForall),
    ("(?)", T::BigExists),
    ("(+)", T::BigAdd),
    ("(*)", T::BigMul),
    ("~>*_", T::SqArrowStarSub),
    ("~>*", T::SqArrowStar),
    ("~>_", T::SqArrowSub),
    ("~>", T::SqArrow),
    ("~~_", T::ApproxSub),
    ("~~", T::Approx),
    ("~_", T::SimSub),
    ("~", T::Sim),
    ("=/=", T::Ne),
    ("==>", T::Impl),
    ("==_", T::EquivSub),
    ("==", T::Equiv),
    ("=++", T::EqCat),
    ("=>_", T::Arrow2Sub),
    ("=>", T::Arrow2),
    ("=_", T::EqSub),
    ("=", T::Eq),
    ("<=>", T::Dimpl),
    ("<=", T::Le),
    ("<<_", T::PrecSub),
    ("<<", T::Prec),
    ("<:", T::Sub),
    ("<-", T::Mem),
    ("</-", T::NotMem),
    ("<", T::Lt),
    (">>_", T::SuccSub),
    (">>", T::Succ),
    (">=", T::Ge),
    (">", T::Gt),
    ("->_", T::ArrowSub),
    ("->", T::Arrow),
    ("--", T::Dash),
    ("-+", T::MinusPlus),
    ("-|_", T::TilesturnSub),
    ("-|", T::Tilesturn),
    ("-", T::Minus),
    ("|-_", T::TurnstileSub),
    ("|-", T::Turnstile),
    ("||", T::BarBar),
    ("|", T::Bar),
    (":_", T::ColonSub),
    (":>", T::Sup),
    (":=", T::Assign),
    (":", T::Colon),
    ("...", T::Dot3),
    ("..", T::Dot2),
    (".", T::Dot),
    ("++", T::Cat),
    ("+-", T::PlusMinus),
    ("+", T::Plus),
    ("/\\", T::And),
    ("/", T::Slash),
    ("\\/", T::Or),
    ("\\", T::Backslash),
    ("_|_", T::Bot),
    ("^|^", T::Top),
    ("^", T::Up),
    ("!%", T::Nothing),
    ("%%", T::MultiHole),
    ("%", T::Hole),
    ("##", T::FuseFuse),
    ("#", T::Fuse),
    ("(", T::LParen),
    (")", T::RParen),
    ("[", T::LBrack),
    ("]", T::RBrack),
    ("{", T::LBrace),
    ("}", T::RBrace),
    (";", T::Semicolon),
    ("?", T::Quest),
    ("*", T::Star),
    ("$", T::Dollar),
    ("`", T::Tick),
];

const KEYWORDS: &[(&str, T)] = &[
    ("bool", T::KBool),
    ("nat", T::KNat),
    ("int", T::KInt),
    ("rat", T::KRat),
    ("real", T::KReal),
    ("text", T::KText),
    ("syntax", T::KSyntax),
    ("grammar", T::KGrammar),
    ("relation", T::KRelation),
    ("rule", T::KRule),
    ("var", T::KVar),
    ("def", T::KDef),
    ("if", T::KIf),
    ("otherwise", T::KOtherwise),
    ("eps", T::KEps),
    ("infinity", T::KInfinity),
    ("true", T::BoolLit(true)),
    ("false", T::BoolLit(false)),
];

struct Lexer<'a> {
    s: &'a [u8],
    i: usize,
    file: u16,
    line: u32,
    bol: usize,
    out: Vec<Tok>,
}

pub fn lex(file: u16, text: &str) -> Result<Vec<Tok>, Error> {
    let mut l = Lexer { s: text.as_bytes(), i: 0, file, line: 1, bol: 0, out: Vec::new() };
    while l.token()? {}
    let end = l.pos();
    l.push(T::Eof, end);
    Ok(l.out)
}

fn is_idchar(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'\''
}

fn is_hex(c: u8) -> bool {
    c.is_ascii_digit() || (b'A'..=b'F').contains(&c)
}

impl Lexer<'_> {
    fn pos(&self) -> Pos {
        Pos { file: self.file, line: self.line, col: (self.i - self.bol) as u32 }
    }

    fn at(&self, i: usize) -> u8 {
        *self.s.get(i).unwrap_or(&0)
    }

    fn push(&mut self, t: T, start: Pos) {
        let at = Region { left: start, right: self.pos() };
        self.out.push(Tok { t, at });
    }

    fn newline(&mut self) {
        self.i += 1;
        self.line += 1;
        self.bol = self.i;
    }

    fn skip_indent(&self, mut i: usize) -> usize {
        while matches!(self.at(i), b' ' | b'\t') {
            i += 1;
        }
        i
    }

    /// The end of the comment starting at `i`, or `i` when there is none.
    fn skip_comment(&self, mut i: usize) -> usize {
        if self.s[i..].starts_with(b";;") {
            while i < self.s.len() && self.s[i] != b'\n' {
                i += 1;
            }
        }
        i
    }

    /// `|` at the start of a line begins a new alternative.
    fn nl_bar(&mut self) -> bool {
        let i = self.skip_indent(self.i);
        if self.at(i) == b'|' && matches!(self.at(i + 1), b' ' | b'\t') {
            let start = self.pos();
            self.i = i + 2;
            self.push(T::NlBar, start);
            return true;
        }
        false
    }

    /// Empty lines separate definitions.
    fn after_newline(&mut self) {
        if self.nl_bar() {
            return;
        }
        let i = self.skip_indent(self.i);
        if self.at(i) != b'\n' {
            return;
        }
        self.i = i;
        self.newline();
        loop {
            if self.nl_bar() {
                return;
            }
            let start = self.pos();
            let i = self.skip_indent(self.i);
            if self.at(i) == b'\n' {
                self.i = i;
                self.newline();
                return self.push(T::NlNlNl, start);
            }
            let j = self.skip_comment(i);
            if j >= self.s.len() {
                self.i = self.s.len();
                return;
            }
            if j == i {
                return self.push(T::NlNl, start);
            }
            self.i = j;
            self.newline();
        }
    }

    /// Reads one token or skips some space; false at the end.
    fn token(&mut self) -> Result<bool, Error> {
        let start = self.pos();
        let i = self.i;
        let Some(&c) = self.s.get(i) else { return Ok(false) };
        let here = Region { left: start, right: start };
        let bad = |msg: &str| error(here, format!("syntax error: {msg}"));
        if c == b'\n' || self.s[i..].starts_with(b";;") {
            self.i = self.skip_comment(i);
            if self.i < self.s.len() {
                self.newline();
                self.after_newline();
            }
            return Ok(true);
        }
        if matches!(c, b' ' | b'\t' | b'\r') {
            self.i += 1;
            return Ok(true);
        }
        if self.s[i..].starts_with(b"\\\n") {
            self.i += 1;
            self.newline();
            return Ok(true);
        }
        if self.s[i..].starts_with(b"(;") {
            let mut depth = 0;
            loop {
                if self.i >= self.s.len() {
                    return bad("unclosed comment");
                } else if self.s[self.i..].starts_with(b"(;") {
                    depth += 1;
                    self.i += 2;
                } else if self.s[self.i..].starts_with(b";)") {
                    depth -= 1;
                    self.i += 2;
                    if depth == 0 {
                        return Ok(true);
                    }
                } else if self.s[self.i] == b'\n' {
                    self.newline();
                } else {
                    self.i += 1;
                }
            }
        }
        if c == b',' {
            let j = self.skip_comment(self.skip_indent(i + 1));
            if self.at(j) == b'\n' {
                self.i = j;
                self.newline();
                self.push(T::CommaNl, start);
            } else {
                self.i += 1;
                self.push(T::Comma, start);
            }
            return Ok(true);
        }
        if c == b'"' {
            let text = self.text_literal()?;
            self.push(T::TextLit(text), start);
            return Ok(true);
        }
        if c.is_ascii_digit() {
            let t = if c == b'0' && self.at(i + 1) == b'x' && is_hex(self.at(i + 2)) {
                self.i += 2;
                T::HexLit(self.number(16))
            } else {
                T::NatLit(self.number(10))
            };
            self.push(t, start);
            return Ok(true);
        }
        if self.s[i..].starts_with(b"U+") && is_hex(self.at(i + 2)) {
            self.i += 2;
            let n = self.number(16);
            self.push(T::CharLit(n), start);
            return Ok(true);
        }
        if self.s[i..].starts_with(b"%latex") {
            self.i += 6;
            self.push(T::Latex, start);
            return Ok(true);
        }
        if c == b'%' && self.at(i + 1).is_ascii_digit() {
            self.i += 1;
            let n = self.number(10).to_usize().unwrap_or(usize::MAX);
            self.push(T::HoleN(n), start);
            return Ok(true);
        }
        let tick = c == b'`';
        let j = i + tick as usize;
        if tick || !self.s[i..].starts_with(b"_|_") {
            let word = self.word(j);
            if !word.is_empty() {
                return self.identifier(word, tick, start);
            }
        }
        if c == b'.' {
            let word = self.word(i + 1);
            if !word.is_empty() {
                self.i = i + 1 + word.len();
                let name: Name = word.as_str().into();
                let sub = word.len() > 1 && word.ends_with('_');
                self.push(if sub { T::DotIdSub(name) } else { T::DotId(name) }, start);
                return Ok(true);
            }
        }
        for (text, t) in SYMBOLS {
            if self.s[i..].starts_with(text.as_bytes()) {
                self.i += text.len();
                self.push(t.clone(), start);
                return Ok(true);
            }
        }
        bad("malformed token")
    }

    /// The identifier at `i`, empty if there is none.
    fn word(&self, i: usize) -> String {
        let c = self.at(i);
        if !(c.is_ascii_alphabetic() || c == b'_') {
            return String::new();
        }
        let mut j = i;
        while is_idchar(self.at(j)) {
            j += 1;
        }
        String::from_utf8(self.s[i..j].to_vec()).unwrap()
    }

    fn identifier(&mut self, word: String, tick: bool, start: Pos) -> Result<bool, Error> {
        self.i += word.len() + tick as usize;
        let lparen = self.at(self.i) == b'(';
        if !tick && word == "hint" && lparen {
            self.i += 1;
            self.push(T::HintLParen, start);
            return Ok(true);
        }
        if !tick
            && !lparen
            && let Some((_, t)) = KEYWORDS.iter().find(|(k, _)| *k == word)
        {
            self.push(t.clone(), start);
            return Ok(true);
        }
        self.i += lparen as usize;
        let first = word.as_bytes()[0];
        let t = T::Id(IdTok {
            upper: first == b'_' || first.is_ascii_uppercase(),
            sub: word.len() > 1 && word.ends_with('_'),
            name: word.into(),
            tick,
            lparen,
        });
        self.push(t, start);
        Ok(true)
    }

    /// Digits, with single underscores between them.
    fn number(&mut self, radix: u32) -> Z {
        let start = self.i;
        let digit = |c: u8| if radix == 16 { is_hex(c) } else { c.is_ascii_digit() };
        while digit(self.at(self.i)) || (self.at(self.i) == b'_' && digit(self.at(self.i + 1))) {
            self.i += 1;
        }
        Z::parse(std::str::from_utf8(&self.s[start..self.i]).unwrap(), radix)
    }

    fn text_literal(&mut self) -> Result<Bytes, Error> {
        let start = self.pos();
        let mut out = Vec::new();
        let fail = |l: &Self, msg: &str| {
            error(Region { left: start, right: l.pos() }, format!("syntax error: {msg}"))
        };
        self.i += 1;
        loop {
            match self.at(self.i) {
                0 | b'\n' => return fail(self, "unclosed text literal"),
                b'"' => {
                    self.i += 1;
                    return Ok(out.into());
                }
                b'\\' => {
                    let c = self.at(self.i + 1);
                    self.i += 2;
                    match c {
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'\\' | b'\'' | b'"' => out.push(c),
                        b'u' if self.at(self.i) == b'{' => {
                            self.i += 1;
                            let n = self.number(16).to_u32().and_then(char::from_u32);
                            let Some(ch) = n else { return fail(self, "illegal escape") };
                            if self.at(self.i) != b'}' {
                                return fail(self, "illegal escape");
                            }
                            self.i += 1;
                            out.extend(ch.to_string().bytes());
                        }
                        _ if is_hex(c) && is_hex(self.at(self.i)) => {
                            let d = |c: u8| (c as char).to_digit(16).unwrap() as u8;
                            out.push(d(c) * 16 + d(self.at(self.i)));
                            self.i += 1;
                        }
                        _ => return fail(self, "illegal escape"),
                    }
                }
                c if c < 0x20 || c == 0x7f => {
                    return fail(self, "illegal control character in text literal");
                }
                c => {
                    out.push(c);
                    self.i += 1;
                }
            }
        }
    }
}
