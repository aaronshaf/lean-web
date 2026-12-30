//! Reads the signs of a piece as items, statements and expressions. The notation is that of C without the semicolons: an expression goes on as
//! long as its signs fit, over the ends of lines too.

use anyhow::{Result, bail, ensure};

use crate::signs::Sign;
use crate::tree::{Expr, Function, Item, Stmt};

/// The marks between two operands from the loosest to the closest, as in C.
const LEVELS: &[&[&str]] = &[
    &["||"],
    &["&&"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<", "<=", ">", ">="],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%", "÷"],
];

const SETS: &[&str] = &["=", "+=", "-=", "*=", "|=", "&=", "^=", "<<=", ">>="];

const WORDS: &[&str] = &["if", "else", "while", "do", "for", "return", "break"];

/// What begins no expression in a sentence, although it could be a name.
const ENGLISH: &[&str] = &[
    "a",
    "all",
    "also",
    "an",
    "and",
    "any",
    "are",
    "array",
    "arrays",
    "as",
    "be",
    "both",
    "by",
    "each",
    "equal",
    "following",
    "from",
    "has",
    "in",
    "into",
    "invoke",
    "invoked",
    "is",
    "it",
    "its",
    "no",
    "not",
    "of",
    "one",
    "or",
    "otherwise",
    "process",
    "some",
    "that",
    "the",
    "then",
    "these",
    "this",
    "to",
    "using",
    "values",
    "variable",
    "variables",
    "was",
    "when",
    "where",
    "which",
    "with",
];

/// Everything that a piece has.
pub fn items(signs: &[Sign]) -> Result<Vec<Item>> {
    items_of(signs, false)
}

/// The same for one that lists arrays with their sizes, one below the other.
pub fn arrays(signs: &[Sign]) -> Result<Vec<Item>> {
    items_of(signs, true)
}

fn items_of(signs: &[Sign], is_list: bool) -> Result<Vec<Item>> {
    let mut reader = Reader { signs, at: 0, is_in_words: false, depth: 0 };
    let mut items = Vec::new();
    while reader.at < signs.len() {
        let start = reader.at;
        items.push(reader.item()?);
        // A value has empty lines around it: without them it would be a mistake of the text, or of ours.
        let is_alone = signs[start].apart && signs.get(reader.at).is_none_or(|sign| sign.apart);
        let is_value = matches!(items.last(), Some(Item::Value(_)));
        ensure!(
            is_alone || is_list || !is_value,
            "line {}: a value beside something else",
            signs[start].line
        );
    }
    Ok(items)
}

/// One expression, and nothing behind it.
pub fn expression(signs: &[Sign]) -> Result<Expr> {
    let mut reader = Reader { signs, at: 0, is_in_words: false, depth: 0 };
    let read = reader.expression()?;
    ensure!(reader.at == signs.len(), "{} behind an expression", reader.here());
    Ok(read)
}

/// The expression that begins at a sign of a sentence, and where it ends.
pub fn in_words(signs: &[Sign], at: usize) -> Result<(Expr, usize)> {
    let mut reader = Reader { signs, at, is_in_words: true, depth: 0 };
    let read = reader.expression()?;
    Ok((read, reader.at))
}

/// What an expression does where a step can stand.
enum Effect {
    Step(Stmt),
    None(Expr),
}

struct Reader<'a> {
    signs: &'a [Sign],
    at: usize,
    /// Whether words stand around it: then what belongs to a name stands without a space behind it, since a remark can follow.
    is_in_words: bool,
    /// How many brackets are open: inside of them are no words.
    depth: usize,
}

impl Reader<'_> {
    fn next(&self) -> Option<&str> {
        self.signs.get(self.at).map(|sign| &*sign.text)
    }

    fn is(&self, text: &str) -> bool {
        self.next() == Some(text)
    }

    /// For messages.
    fn here(&self) -> String {
        match self.signs.get(self.at) {
            Some(sign) => format!("line {}: `{}`", sign.line, sign.text),
            None => format!("line {}: the end", self.signs.last().map_or(0, |sign| sign.line)),
        }
    }

    fn takes(&mut self, text: &str) -> bool {
        let is = self.is(text);
        self.at += usize::from(is);
        is
    }

    fn want(&mut self, text: &str) -> Result<()> {
        ensure!(self.takes(text), "{} in the place of `{text}`", self.here());
        Ok(())
    }

    /// Whether the next sign can belong to the one before it: it is on the same line.
    fn goes_on(&self) -> bool {
        let is_near = |sign: &Sign| {
            if self.is_in_words { sign.joined } else { sign.line == self.signs[self.at - 1].line }
        };
        self.at > 0 && self.signs.get(self.at).is_some_and(is_near)
    }

    fn name(&mut self) -> Result<String> {
        let is_name =
            |own: &&str| is_name(own) && !(self.is_in_words && self.depth == 0 && ENGLISH.contains(own));
        let name = self.next().filter(is_name).map(str::to_string);
        ensure!(name.is_some(), "{} in the place of a name", self.here());
        self.at += 1;
        Ok(name.unwrap_or_default())
    }

    fn item(&mut self) -> Result<Item> {
        let start = self.at;
        // A function: a call with a brace behind it. A table: a name with sizes, `=` and a brace.
        if self.next().is_some_and(is_name) {
            let name = self.name()?;
            if self.is("(") && self.goes_on() {
                self.at += 1;
                let mut parameters = Vec::new();
                while !self.is(")") && self.next().is_some_and(is_name) {
                    parameters.push(self.name()?);
                    if !self.takes(",") {
                        break;
                    }
                }
                if self.takes(")") && self.is("{") {
                    return Ok(Item::Function(Function { name, parameters, body: self.block()? }));
                }
            } else if self.is("[") {
                let mut sizes = Vec::new();
                while self.takes("[") {
                    sizes.push(self.expression()?);
                    self.want("]")?;
                }
                if self.takes("=") && self.is("{") {
                    return Ok(Item::Table(name, sizes, self.expression()?));
                }
            }
            self.at = start;
        }
        // Where a step can stand, the text can also write a value alone.
        if self.next().is_some_and(|own| own == "(" || is_name(own))
            && let Effect::None(value) = self.effect()?
        {
            return Ok(Item::Value(value));
        }
        self.at = start;
        Ok(Item::Step(self.statement()?))
    }

    fn block(&mut self) -> Result<Vec<Stmt>> {
        self.want("{")?;
        let mut all = Vec::new();
        while !self.takes("}") {
            all.push(self.statement()?);
        }
        Ok(all)
    }

    fn condition(&mut self) -> Result<Expr> {
        self.want("(")?;
        let own = self.expression()?;
        self.want(")")?;
        Ok(own)
    }

    fn statement(&mut self) -> Result<Stmt> {
        let Some(sign) = self.signs.get(self.at) else {
            bail!("{} in the place of a statement", self.here())
        };
        if sign.aside {
            bail!("{} in the column of descriptors, and no syntax element is on its line", self.here());
        }
        if sign.text.starts_with('@') {
            return self.element();
        }
        match &*sign.text {
            "{" => Ok(Stmt::Block(self.block()?)),
            "if" => {
                self.at += 1;
                let condition = self.condition()?;
                let yes = Box::new(self.statement()?);
                let no = if self.takes("else") { Some(Box::new(self.statement()?)) } else { None };
                Ok(Stmt::If(condition, yes, no))
            }
            "while" => {
                self.at += 1;
                Ok(Stmt::While(self.condition()?, Box::new(self.statement()?)))
            }
            "do" => {
                self.at += 1;
                let body = Box::new(self.statement()?);
                self.want("while")?;
                Ok(Stmt::DoWhile(body, self.condition()?))
            }
            "for" => {
                self.at += 1;
                self.want("(")?;
                let first = if self.is(";") { None } else { Some(Box::new(self.simple()?)) };
                self.want(";")?;
                let condition = self.expression()?;
                self.want(";")?;
                let next = if self.is(")") { None } else { Some(Box::new(self.simple()?)) };
                self.want(")")?;
                Ok(Stmt::For(first, condition, next, Box::new(self.statement()?)))
            }
            "return" => {
                self.at += 1;
                // What is returned begins on the same line.
                let has_value = self.goes_on() && !self.is("}");
                Ok(Stmt::Return(if has_value { Some(self.expression()?) } else { None }))
            }
            "break" => {
                self.at += 1;
                Ok(Stmt::Break)
            }
            _ => self.simple(),
        }
    }

    /// A syntax element with its descriptor, which stands beside it.
    fn element(&mut self) -> Result<Stmt> {
        let line = self.signs[self.at].line;
        let mut own = Expr::Name(self.signs[self.at].text[1..].to_string());
        self.at += 1;
        while self.is("[") && !self.signs[self.at].aside {
            own = self.index(own)?;
        }
        let is_beside = self.signs.get(self.at).is_some_and(|sign| sign.aside && sign.line == line);
        let how = if is_beside { Some(self.expression()?) } else { None };
        ensure!(
            !self.signs.get(self.at).is_some_and(|sign| sign.aside),
            "{} behind a descriptor",
            self.here()
        );
        Ok(Stmt::Read(own, how))
    }

    /// What can stand in the head of a loop, too: `a = b`, `a++`, a call.
    fn simple(&mut self) -> Result<Stmt> {
        let start = self.here();
        match self.effect()? {
            Effect::Step(step) => Ok(step),
            Effect::None(_) => bail!("{start} begins an expression that does nothing"),
        }
    }

    fn effect(&mut self) -> Result<Effect> {
        let start = self.here();
        let own = self.expression()?;
        if let Some(mark) = self.next().filter(|next| SETS.contains(next)).map(str::to_string) {
            ensure!(own.base().is_some(), "{start}: nothing that has a value to change");
            self.at += 1;
            return Ok(Effect::Step(Stmt::Set(own, mark, self.expression()?)));
        }
        let has_effect = matches!(own, Expr::Call(..) | Expr::After(..));
        Ok(if has_effect { Effect::Step(Stmt::Do(own)) } else { Effect::None(own) })
    }

    pub fn expression(&mut self) -> Result<Expr> {
        let own = self.between(0)?;
        if !self.takes("?") {
            return Ok(own);
        }
        let yes = self.expression()?;
        self.want(":")?;
        Ok(Expr::Choice(Box::new(own), Box::new(yes), Box::new(self.expression()?)))
    }

    fn between(&mut self, level: usize) -> Result<Expr> {
        let Some(marks) = LEVELS.get(level) else { return self.operand() };
        let mut own = self.between(level + 1)?;
        while let Some(mark) = self.next().filter(|next| marks.contains(next)).map(str::to_string) {
            self.at += 1;
            own = Expr::Between(mark, Box::new(own), Box::new(self.between(level + 1)?));
        }
        Ok(own)
    }

    fn operand(&mut self) -> Result<Expr> {
        for mark in ["-", "!", "~"] {
            if self.takes(mark) {
                return Ok(Expr::Before(mark.into(), Box::new(self.operand()?)));
            }
        }
        let mut own = if self.takes("(") {
            self.depth += 1;
            let mut inside = self.expression()?;
            if inside.base().is_some() && self.takes("=") {
                inside = Expr::Set(Box::new(inside), Box::new(self.expression()?));
            }
            self.want(")")?;
            self.depth -= 1;
            Expr::Paren(Box::new(inside))
        } else if self.is("{") {
            self.list()?
        } else if let Some(number) = self.next().filter(|own| own.starts_with(|c: char| c.is_ascii_digit())) {
            let number = number.to_string();
            ensure!(is_number(&number), "{} is no number", self.here());
            self.at += 1;
            Expr::Number(number)
        } else {
            let name = self.name()?;
            if self.is("(") && self.goes_on() { self.call(name)? } else { Expr::Name(name) }
        };
        while self.is("[") {
            own = self.index(own)?;
        }
        for mark in ["++", "--"] {
            if self.goes_on() && self.is(mark) {
                self.at += 1;
                own = Expr::After(Box::new(own), mark.into());
            }
        }
        Ok(own)
    }

    fn index(&mut self, array: Expr) -> Result<Expr> {
        self.want("[")?;
        self.depth += 1;
        let index = self.expression()?;
        self.want("]")?;
        self.depth -= 1;
        Ok(Expr::At(Box::new(array), Box::new(index)))
    }

    fn call(&mut self, name: String) -> Result<Expr> {
        self.want("(")?;
        self.depth += 1;
        let mut arguments = Vec::new();
        while !self.takes(")") {
            if !arguments.is_empty() {
                self.want(",")?;
            }
            arguments.push(self.expression()?);
        }
        self.depth -= 1;
        Ok(Expr::Call(name, arguments))
    }

    fn list(&mut self) -> Result<Expr> {
        self.want("{")?;
        let (mut all, mut comma) = (Vec::new(), false);
        while !self.takes("}") {
            ensure!(all.is_empty() || comma, "{} in the place of a comma", self.here());
            all.push(self.expression()?);
            comma = self.takes(",");
        }
        Ok(Expr::List(all, comma))
    }
}

/// A number that sentences have as a word.
pub const ZERO: &str = "zero";

pub fn is_name(sign: &str) -> bool {
    sign.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && !WORDS.contains(&sign)
}

/// Whether these digits, letters and underscores are a number.
fn is_number(sign: &str) -> bool {
    value(sign).is_some()
        || sign.split_once('.').is_some_and(|(whole, part)| value(whole).is_some() && value(part).is_some())
}

/// What a number is, but for one with a fraction.
pub fn value(sign: &str) -> Option<u128> {
    let digits = sign.replace('_', "");
    match digits.get(..2) {
        _ if digits == ZERO => Some(0),
        Some("0x") => u128::from_str_radix(&digits[2..], 16).ok(),
        Some("0b") => u128::from_str_radix(&digits[2..], 2).ok(),
        _ => digits.parse().ok(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form, Piece};

    fn read(source: &str, form: Form) -> Result<Vec<Item>> {
        items(&Piece::cut(source, form, 1)?.signs)
    }

    /// The signs of what was read are those of the text.
    fn holds(source: &str, form: Form) -> Vec<Item> {
        let piece = Piece::cut(source, form, 1).unwrap();
        let all = items(&piece.signs).unwrap_or_else(|why| panic!("{why}: {source}"));
        let mut signs = Vec::new();
        all.iter().for_each(|item| item.signs(&mut signs));
        assert_eq!(piece.with(&signs).unwrap(), source);
        all
    }

    /// spec 068 FR21: every construct of the notation is read, and gives its signs again.
    #[test]
    fn what_is_read_gives_its_signs() {
        let source = "aa( n, b ) {\n  if ( !n )\n    return\n  else if ( a[ 1 ][ -b ] >= 2 && n ) {\n    return ( 1 << 3 ) - 1\n  } else\n    n--\n\
            \x20 do {\n    c += n * 2 + 1\n  } while ( ~c & 7 || n )\n  for ( ; n < 4; ) {\n    break\n  }\n  for ( i = 0; i < 4; i++ ) d[ i++ ] = i ? b : 0b1101_0010\n\
            \x20 while ( e( ) )\n    x = y\n      + z\n}\n";
        let all = holds(source, Form::Code);
        assert!(
            matches!(&all[..], [Item::Function(own)] if own.parameters == ["n", "b"] && own.body.len() == 5),
            "{all:?}"
        );
        let all =
            holds("Tt_2[ 2 ][ N + 1 ] = {\n  { 1, -2, },\n  { AA, ( 3 ) }\n}\nk = 0\nff( k )\n", Form::Code);
        assert!(
            matches!(&all[..], [Item::Table(..), Item::Step(Stmt::Set(..)), Item::Step(Stmt::Do(_))]),
            "{all:?}"
        );
        let all = holds("while ( ( a = b( a ) ) != -1 )\n  c = 1\n", Form::Code);
        assert!(matches!(&all[..], [Item::Step(Stmt::While(..))]), "{all:?}");
        let all = holds("a[ i ] + 1 < b( 2 )", Form::Code);
        assert!(matches!(&all[..], [Item::Value(_)]), "{all:?}");
    }

    /// spec 068 FR21: two trees can have the same signs. `else` belongs to the last `if`, and what belongs to a name stands on its line.
    #[test]
    fn signs_belong_to_what_is_beside_them() {
        let all = holds("if ( a )\n  if ( b )\n    c = 1\n  else\n    c = 2\n", Form::Code);
        assert!(
            matches!(&all[..], [Item::Step(Stmt::If(_, yes, None))] if matches!(**yes, Stmt::If(_, _, Some(_)))),
            "{all:?}"
        );
        // Neither goes on over the end of a line, and then there is nothing that such a line can be.
        assert!(read("a = b\n++\nc = 1\n", Form::Code).is_err());
        let all = holds("a = b\n\n( c )", Form::Code);
        assert!(matches!(&all[..], [Item::Step(Stmt::Set(_, _, Expr::Name(_))), Item::Value(_)]), "{all:?}");
    }

    /// spec 068 FR21: a syntax element has its descriptor, which stands beside it, and a line below begins another statement.
    #[test]
    fn elements_have_descriptors() {
        let table = "| aa( ) {  | **Type**\n|   @@b_c[ i ][ 0 ]   | su(1+n)\n|   @@d_e\n|   @@f                | S()\n| }\n";
        let all = holds(table, Form::Table);
        let [Item::Function(own)] = &all[..] else { panic!("{all:?}") };
        let hows: Vec<bool> = own.body.iter().map(|one| matches!(one, Stmt::Read(_, Some(_)))).collect();
        assert_eq!(hows, [true, false, true]);
        assert!(read("| aa( ) {  | **Type**\n|   b = 1  | f(1)\n| }\n", Form::Table).is_err());
        assert!(read("| aa( ) {  | **Type**\n|   @@b  | f(1) + 2 f(2)\n| }\n", Form::Table).is_err());
    }

    /// spec 068 FR21: marks bind as in C.
    #[test]
    fn marks_bind_as_in_c() {
        let same = |a: &str, b: &str| {
            let read = |source: &str| {
                let signs = Piece::cut(source, Form::Code, 1).unwrap().signs;
                format!("{:?}", bare(&expression(&signs).unwrap()))
            };
            assert_eq!(read(a), read(b), "{a}");
        };
        same("a + b * c - d", "( a + ( b * c ) ) - d");
        same("a << b + 1 < c", "( a << ( b + 1 ) ) < c");
        same("a & b == c", "a & ( b == c )");
        same("a | b ^ c & d", "a | ( b ^ ( c & d ) )");
        same("a || b && c | d", "a || ( b && ( c | d ) )");
        same("a < b ? c : d ? e : f", "( a < b ) ? c : ( d ? e : f )");
        same("-a * b", "( -a ) * b");
        same("!a[ 1 ] && b", "( !( a[ 1 ] ) ) && b");
    }

    /// Without its parentheses.
    fn bare(own: &Expr) -> Expr {
        let of = |one: &Expr| Box::new(bare(one));
        match own {
            Expr::Paren(inside) => bare(inside),
            Expr::At(a, b) => Expr::At(of(a), of(b)),
            Expr::Before(mark, a) => Expr::Before(mark.clone(), of(a)),
            Expr::Between(mark, a, b) => Expr::Between(mark.clone(), of(a), of(b)),
            Expr::Choice(a, b, c) => Expr::Choice(of(a), of(b), of(c)),
            other => other.clone(),
        }
    }

    /// spec 068 FR21: what the notation does not have stops the reader, with its line.
    #[test]
    fn other_signs_stop_the_reader() {
        for (source, line) in [
            ("a = 1\nb +", 2),
            ("a = 1\n2x = 3", 2),
            ("if ( a ) }", 1),
            ("a = { 1 2 }", 1),
            ("{ a = 1\nb }", 2),
        ] {
            let why = read(source, Form::Code).unwrap_err().to_string();
            assert!(why.contains(&format!("line {line}")), "{source}: {why}");
        }
        for source in ["a b", "a = 1 b", "a = 1\nb", "( a ) = 1"] {
            assert!(read(source, Form::Code).is_err(), "{source}");
        }
    }

    /// spec 068 FR21: numbers in every form that the texts have.
    #[test]
    fn numbers_have_values() {
        let all = [
            ("12", Some(12)),
            ("0x7f", Some(127)),
            ("0b1_1010", Some(26)),
            ("0b12", None),
            ("0xg", None),
            ("1.5", None),
        ];
        for (sign, own) in all {
            assert_eq!(value(sign), own, "{sign}");
        }
        assert!(is_number("1.5") && !is_number("1x"));
    }
}
