//! The code as Lean. Every name has a type, and what the text leaves to its reader is refused here: words of two widths in one sum, a number that a
//! word has no room for, a statement that no rule is for.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use super::syntax::{Block, Expr, Statement};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    U8,
    U32,
    U64,
    U128,
    /// A length or a place.
    Size,
    Bytes,
    /// Words in an array.
    Words32,
    Words64,
    /// The lower and the higher half of a digest.
    Pair,
}

impl Ty {
    pub fn named(word: &str) -> Option<Ty> {
        Some(match word {
            "u8" => Ty::U8,
            "u32" => Ty::U32,
            "u64" => Ty::U64,
            "u128" => Ty::U128,
            "size" => Ty::Size,
            _ => return None,
        })
    }

    pub fn many(self) -> Ty {
        match self {
            Ty::U8 => Ty::Bytes,
            Ty::U32 => Ty::Words32,
            _ => Ty::Words64,
        }
    }

    pub fn lean(self) -> &'static str {
        match self {
            Ty::U8 => "UInt8",
            Ty::U32 => "UInt32",
            Ty::U64 => "UInt64",
            Ty::U128 => "BitVec 128",
            Ty::Size => "Nat",
            Ty::Bytes => "ByteArray",
            Ty::Words32 => "Array UInt32",
            Ty::Words64 => "Array UInt64",
            Ty::Pair => "UInt64 × UInt64",
        }
    }

    /// How many bits a word has.
    fn width(self) -> Option<u32> {
        match self {
            Ty::U8 => Some(8),
            Ty::U32 => Some(32),
            Ty::U64 => Some(64),
            Ty::U128 => Some(128),
            _ => None,
        }
    }

    fn one(self) -> Option<Ty> {
        match self {
            Ty::Bytes => Some(Ty::U8),
            Ty::Words32 => Some(Ty::U32),
            Ty::Words64 => Some(Ty::U64),
            _ => None,
        }
    }
}

/// A function that is there already.
#[derive(Clone, Debug)]
struct Known {
    lean: String,
    /// What it needs of what surrounds it, before its own parameters.
    needs: Vec<String>,
    parameters: Vec<Ty>,
    /// How many items its arrays have.
    lengths: Vec<(usize, String)>,
    /// `None` for one that gives the accumulators.
    result: Option<Ty>,
}

/// The names of a text, with everything that was written for it.
#[derive(Clone, Default)]
pub struct Program {
    /// Those that surround a function: `input`, `seed`, `secret`, `inputLength`, and `acc`.
    pub around: BTreeMap<String, Ty>,
    /// How the constants are written, by their names.
    pub constants: BTreeMap<String, Ty>,
    functions: BTreeMap<String, Known>,
}

/// What surrounds a function, in the order in which it takes it.
const AROUND: [&str; 8] =
    ["input", "seed", "secret", "inputLength", "acc", "combined", "stripesPerBlock", "secretLength"];

struct Scope<'a> {
    program: &'a Program,
    own: BTreeMap<String, Ty>,
    needs: BTreeSet<String>,
    changed: BTreeSet<String>,
    /// What the function returns.
    result: Option<Ty>,
}

/// What `word` gives, which has 64 bits, as a word of this type.
fn as_word(lean: &str, ty: Ty) -> String {
    if ty == Ty::U64 { lean.to_string() } else { format!("({lean}).to{}", ty.lean()) }
}

fn atom(lean: &str) -> String {
    let is_one = lean.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'\'')) || {
        lean.starts_with('(') && lean.ends_with(')') && closes_at_the_end(lean)
    };
    if is_one { lean.to_string() } else { format!("({lean})") }
}

/// Whether the parenthesis that opens a term is closed by its last sign.
fn closes_at_the_end(lean: &str) -> bool {
    let mut depth = 0;
    for (i, b) in lean.bytes().enumerate() {
        depth += i32::from(b == b'(') - i32::from(b == b')');
        if depth == 0 {
            return i + 1 == lean.len();
        }
    }
    false
}

impl Scope<'_> {
    fn ty(&mut self, name: &str) -> Option<Ty> {
        if let Some(ty) = self.own.get(name) {
            return Some(*ty);
        }
        if let Some(ty) = self.program.around.get(name) {
            self.needs.insert(name.to_string());
            return Some(*ty);
        }
        self.program.constants.get(name).copied()
    }

    /// An expression with its type; a number has the one that is wanted, or none.
    fn expression(&mut self, expr: &Expr, wanted: Option<Ty>) -> Result<(String, Option<Ty>)> {
        Ok(match expr {
            Expr::Number(value, text) => {
                if let Some(width) = wanted.and_then(Ty::width) {
                    ensure!(width == 128 || value >> width == 0, "{text} has more than {width} bits");
                }
                (text.clone(), None)
            }
            Expr::Name(name) => {
                let ty = self.ty(name).with_context(|| format!("nothing is called `{name}`"))?;
                (name.clone(), Some(ty))
            }
            Expr::Index(name, i) => {
                let ty = self.ty(name).with_context(|| format!("nothing is called `{name}`"))?;
                let one = ty.one().with_context(|| format!("`{name}` has no items"))?;
                (format!("{}[{}]!", name, self.of(i, Ty::Size)?), Some(one))
            }
            Expr::Slice(name, first, last) => {
                let ty = self.ty(name).with_context(|| format!("nothing is called `{name}`"))?;
                ensure!(ty == Ty::Bytes, "`{name}` has no bytes");
                let (first, last) = (self.of(first, Ty::Size)?, self.of(last, Ty::Size)?);
                (format!("slice {} {} {}", name, atom(&first), atom(&last)), Some(Ty::Bytes))
            }
            Expr::Not(own) => {
                let (lean, ty) = self.expression(own, wanted)?;
                (format!("~~~{}", atom(&lean)), ty)
            }
            Expr::Cast(ty, own) => (self.cast(own, *ty)?, Some(*ty)),
            Expr::Call(name, values) => self.call(name, values)?,
            Expr::Binary(sign, left, right) => self.binary(sign, left, right, wanted)?,
            Expr::List(values) => match wanted {
                Some(Ty::Words64) => {
                    let own: Vec<String> =
                        values.iter().map(|own| self.of(own, Ty::U64)).collect::<Result<_>>()?;
                    (format!("#[{}]", own.join(", ")), wanted)
                }
                _ => {
                    ensure!(values.len() == 2, "a digest of {} halves", values.len());
                    let own: Vec<String> =
                        values.iter().map(|own| self.of(own, Ty::U64)).collect::<Result<_>>()?;
                    (format!("({})", own.join(", ")), Some(Ty::Pair))
                }
            },
        })
    }

    /// An expression of a type. A length becomes a word where one is wanted, as the text writes it: `inputLength * PRIME64_1`.
    fn of(&mut self, expr: &Expr, wanted: Ty) -> Result<String> {
        let (lean, ty) = self.expression(expr, Some(wanted))?;
        match (ty, wanted) {
            (None, _) => Ok(lean),
            (Some(ty), _) if ty == wanted => Ok(lean),
            (Some(Ty::Size), Ty::U64) => Ok(format!("{}.toUInt64", atom(&lean))),
            // A number of rounds is a word in the text, and counts here.
            (Some(Ty::U64), Ty::Size) => Ok(format!("{}.toNat", atom(&lean))),
            (Some(ty), _) => bail!("`{lean}` is {ty:?}, and not {wanted:?}"),
        }
    }

    fn cast(&mut self, expr: &Expr, to: Ty) -> Result<String> {
        let (lean, ty) = self.expression(expr, None)?;
        let Some(ty) = ty else {
            return Ok(format!("({lean} : {})", to.lean()));
        };
        if ty == to {
            return Ok(lean);
        }
        Ok(match to {
            Ty::U32 => format!("{}.toUInt32", atom(&lean)),
            Ty::U64 => format!("{}.toUInt64", atom(&lean)),
            _ => bail!("`{lean}` of {ty:?} as {to:?}"),
        })
    }

    fn binary(
        &mut self,
        sign: &str,
        left: &Expr,
        right: &Expr,
        wanted: Option<Ty>,
    ) -> Result<(String, Option<Ty>)> {
        // `(u128)x * (u128)y` "denotes 64-bit by 64-bit normal multiplication into a full 128-bit result".
        if let (Expr::Cast(Ty::U128, x), Expr::Cast(Ty::U128, y)) = (left, right) {
            ensure!(sign == "*", "two words of 128 bits with `{sign}`");
            let (x, y) = (self.of(x, Ty::U64)?, self.of(y, Ty::U64)?);
            return Ok((format!("full {} {}", atom(&x), atom(&y)), Some(Ty::U128)));
        }
        if matches!(sign, "<<<" | "<<" | ">>") {
            let (x, ty) = self.expression(left, wanted)?;
            let ty = ty.context("a number is shifted")?;
            let Expr::Number(count, _) = right else { bail!("`{x}` is shifted by {right:?}") };
            ensure!(ty.width().is_none_or(|width| *count < u128::from(width)), "`{x}` is shifted by {count}");
            return Ok(match (sign, ty) {
                ("<<<", Ty::U32) => (format!("rotate32 {} {count}", atom(&x)), Some(ty)),
                ("<<<", Ty::U64) => (format!("rotate64 {} {count}", atom(&x)), Some(ty)),
                ("<<", _) => (format!("{} <<< {count}", atom(&x)), Some(ty)),
                (">>", _) => (format!("{} >>> {count}", atom(&x)), Some(ty)),
                _ => bail!("`{x}` of {ty:?} is turned around"),
            });
        }
        let ((mut x, x_ty), (mut y, y_ty)) =
            (self.expression(left, wanted)?, self.expression(right, wanted)?);
        let ty = match (x_ty, y_ty) {
            (Some(x_ty), Some(y_ty)) if x_ty != y_ty => {
                // A length stands beside words of 64 bits.
                ensure!(
                    [x_ty, y_ty].contains(&Ty::Size) && [x_ty, y_ty].contains(&Ty::U64),
                    "`{x}` {sign} `{y}` have two types"
                );
                let own = if x_ty == Ty::Size { &mut x } else { &mut y };
                *own = format!("{}.toUInt64", atom(own));
                Some(Ty::U64)
            }
            (own, None) | (None, own) => own,
            (own, _) => own,
        };
        ensure!(
            !matches!(ty, Some(Ty::U128 | Ty::Pair | Ty::Bytes | Ty::Words32 | Ty::Words64)),
            "`{x}` {sign} `{y}` are no words"
        );
        let lean = match sign {
            "xor" => "^^^",
            "|" => "|||",
            ">=" => "≥",
            "<=" => "≤",
            // The text subtracts places only where the first one is no smaller.
            "-" if ty == Some(Ty::Size) => return Ok((format!("minus {} {}", atom(&x), atom(&y)), ty)),
            other => other,
        };
        Ok((format!("{} {lean} {}", atom(&x), atom(&y)), ty))
    }

    fn call(&mut self, name: &str, values: &[Expr]) -> Result<(String, Option<Ty>)> {
        let one = |scope: &mut Self, ty: Ty| -> Result<String> {
            let [value] = values else { bail!("{name} of {} values", values.len()) };
            Ok(atom(&scope.of(value, ty)?))
        };
        // What the text says in words.
        match name {
            "bswap32" => return Ok((format!("bswap32 {}", one(self, Ty::U32)?), Some(Ty::U32))),
            "bswap64" => return Ok((format!("bswap64 {}", one(self, Ty::U64)?), Some(Ty::U64))),
            "lengthInBytes" => return Ok((format!("{}.size", one(self, Ty::Bytes)?), Some(Ty::Size))),
            "read_64bit_little_endian" | "read_32bit_little_endian" | "read_byte" => {
                let [Expr::Name(place)] = values else { bail!("{name} of {values:?}") };
                ensure!(place == "input_ptr", "{name} of `{place}`");
                let count = match name {
                    "read_64bit_little_endian" => 8,
                    "read_32bit_little_endian" => 4,
                    _ => 1,
                };
                self.needs.insert("input".to_string());
                let ty =
                    self.program.around.get("acc").copied().context("nothing says how wide a lane is")?;
                return Ok((as_word(&format!("word input input_ptr {count}"), ty), Some(ty)));
            }
            "lowerHalf" | "higherHalf" => {
                let [value] = values else { bail!("{name} of {} values", values.len()) };
                let (lean, ty) = self.expression(value, None)?;
                let ty = ty.with_context(|| format!("half of `{lean}`"))?;
                return Ok(match ty {
                    Ty::U128 => (format!("{name} {}", atom(&lean)), Some(Ty::U64)),
                    // The halves of a word of 64 bits have 32, and stand in one again.
                    Ty::U64 => (format!("{name}64 {}", atom(&lean)), Some(Ty::U64)),
                    _ => bail!("half of `{lean}`, which is {ty:?}"),
                });
            }
            _ => {}
        }
        let known =
            self.program.functions.get(name).with_context(|| format!("nobody has written `{name}`"))?;
        ensure!(known.parameters.len() == values.len(), "{name} of {} values", values.len());
        let mut lean = known.lean.clone();
        for need in &known.needs {
            self.ty(need).with_context(|| format!("{name} needs `{need}`"))?;
            lean += &format!(" {need}");
        }
        for (value, ty) in values.iter().zip(&known.parameters) {
            // Words are read from bytes where they are wanted.
            let own = match (value, ty) {
                (Expr::Name(own), Ty::Words64) if self.ty(own) == Some(Ty::Bytes) => format!("words {own}"),
                _ => self.of(value, *ty)?,
            };
            lean += &format!(" {}", atom(&own));
        }
        Ok((lean, known.result))
    }

    /// Statements in lines with this indentation. `last` is whether the function ends with them.
    fn statements(&mut self, statements: &[Statement], depth: usize, out: &mut String) -> Result<()> {
        let space = "  ".repeat(depth);
        for statement in statements {
            match statement {
                Statement::Comment(text) => {
                    let _ = writeln!(out, "{space}-- {text}");
                }
                Statement::Declare(ty, name, count, value) => {
                    let one = ty.context("a declaration without a type")?;
                    let ty = if count.is_some() { one.many() } else { one };
                    let count = count.as_ref().map(|count| self.of(count, Ty::Size)).transpose()?;
                    let lean = match (value, count) {
                        (Expr::Slice(..), Some(count)) => {
                            let bytes = self.of(value, Ty::Bytes)?;
                            let words = if one == Ty::U32 { "words32" } else { "words" };
                            // The slice has as many bytes as there are words.
                            ensure!(count.parse::<usize>().is_ok(), "`{count}` words");
                            format!("{words} ({bytes}) {count}")
                        }
                        (Expr::Slice(..), None) => {
                            let bytes = self.of(value, Ty::Bytes)?;
                            let width = one.width().context("a slice as no word")? / 8;
                            as_word(&format!("word ({bytes}) 0 {width}"), one)
                        }
                        (Expr::List(values), Some(count)) => {
                            ensure!(count == values.len().to_string(), "{} values for {count}", values.len());
                            self.of(value, ty)?
                        }
                        (_, None) => self.of(value, ty)?,
                        (_, Some(_)) => bail!("`{name}` has several words from {value:?}"),
                    };
                    self.own.insert(name.clone(), ty);
                    let is_mut = if self.changed.contains(name) { "mut " } else { "" };
                    let _ = writeln!(out, "{space}let {is_mut}{name} : {} := {lean}", ty.lean());
                }
                Statement::Assign(left, value) => match left {
                    Expr::Name(name) => {
                        // `lane = read_64bit_little_endian(input_ptr);` declares it, too.
                        if name == "lane" && matches!(value, Expr::Call(..)) {
                            let (lean, ty) = self.expression(value, None)?;
                            let ty = ty.context("a lane without a type")?;
                            self.own.insert(name.clone(), ty);
                            let _ = writeln!(out, "{space}let {name} : {} := {lean}", ty.lean());
                            continue;
                        }
                        let ty = self.ty(name).with_context(|| format!("`{name}` has no type"))?;
                        let lean = self.of(value, ty)?;
                        let _ = writeln!(out, "{space}{name} := {lean}");
                    }
                    Expr::Index(name, i) => {
                        let ty = self
                            .ty(name)
                            .and_then(Ty::one)
                            .with_context(|| format!("`{name}` has no items"))?;
                        let (i, lean) = (self.of(i, Ty::Size)?, self.of(value, ty)?);
                        let _ = writeln!(out, "{space}{name} := {name}.set! {} {}", atom(&i), atom(&lean));
                    }
                    other => bail!("{other:?} gets a value"),
                },
                Statement::Call(call) => {
                    let (lean, result) = self.expression(call, None)?;
                    ensure!(result.is_none(), "nobody takes what `{lean}` gives");
                    let _ = writeln!(out, "{space}acc := {lean}");
                }
                Statement::For(name, first, end, body) => {
                    self.own.insert(name.clone(), Ty::Size);
                    let first = self.of(first, Ty::Size)?;
                    match end {
                        Some(end) => {
                            let end = self.of(end, Ty::Size)?;
                            let _ = writeln!(out, "{space}for {name} in [{first}:{end}] do");
                        }
                        // From `first` down to 0.
                        None => {
                            let _ = writeln!(
                                out,
                                "{space}for down in [0:{first} + 1] do\n{space}  let {name} := {first} - down"
                            );
                        }
                    }
                    self.statements(body, depth + 1, out)?;
                }
                // Each round takes away what it asks for, so there are as many as that goes into it.
                Statement::While(holds, body) => {
                    let (name, least) = at_least(holds)?;
                    let less = Expr::Binary("-", Box::new(Expr::Name(name.clone())), Box::new(least.clone()));
                    ensure!(
                        body.last() == Some(&Statement::Assign(Expr::Name(name.clone()), less)),
                        "a loop does not take {least:?} from `{name}`"
                    );
                    let least = self.of(least, Ty::Size)?;
                    let _ = writeln!(out, "{space}for _ in [0:{name} / {least}] do");
                    self.statements(body, depth + 1, out)?;
                }
                Statement::If(holds, body) => {
                    let (name, least) = at_least(holds)?;
                    let least = self.of(least, Ty::Size)?;
                    let _ = writeln!(out, "{space}if {name} ≥ {least} then");
                    self.statements(body, depth + 1, out)?;
                }
                Statement::Return(value, _) => {
                    let (lean, ty) = self.expression(value, self.result)?;
                    self.result = ty.or(self.result);
                    let _ = writeln!(out, "{space}return {lean}");
                }
            }
        }
        Ok(())
    }
}

/// The names that get a second value.
fn changed(statements: &[Statement], known: &mut BTreeSet<String>, out: &mut BTreeSet<String>) {
    for statement in statements {
        match statement {
            Statement::Declare(_, name, ..) => {
                known.insert(name.clone());
            }
            Statement::Assign(Expr::Name(name) | Expr::Index(name, _), _) => {
                out.insert(name.clone());
            }
            Statement::Call(_) => {
                out.insert("acc".to_string());
            }
            Statement::For(_, _, _, body) | Statement::While(_, body) | Statement::If(_, body) => {
                changed(body, known, out)
            }
            _ => {}
        }
    }
}

/// `remainingLength >= 8`
fn at_least(holds: &Expr) -> Result<(&String, &Expr)> {
    match holds {
        Expr::Binary(">=", name, least) => match &**name {
            Expr::Name(name) => Ok((name, least)),
            other => bail!("{other:?} is compared"),
        },
        other => bail!("no rule is for {other:?}"),
    }
}

impl Program {
    /// Whether a statement gives an array to a function that takes as many items.
    fn takes(&self, statement: &str, name: &str, count: &str) -> bool {
        self.functions.iter().any(|(called, known)| {
            let is_first = known.lengths.iter().any(|(place, own)| *place == 0 && own == count);
            is_first && statement.contains(&format!("Call({called:?}, [Name({name:?})"))
        })
    }

    /// A function in Lean, which those after it can call. The names in `gives` are what one without a `return` gives, and `before` are lines of
    /// Lean at its beginning, with the types of what they declare.
    pub fn function(
        &mut self,
        block: &Block,
        name: &str,
        about: &str,
        gives: &[&str],
        before: &[(&str, Ty, &str)],
    ) -> Result<String> {
        let (mut all, mut known) = (BTreeSet::new(), BTreeSet::new());
        changed(&block.body, &mut known, &mut all);
        let program = self.clone();
        let mut scope = Scope {
            program: &program,
            own: BTreeMap::new(),
            needs: BTreeSet::new(),
            changed: all.clone(),
            result: None,
        };
        // How long an array is says a slice of it, or a loop over it, or the size that it is named by.
        for (own, count) in &block.counts {
            let is_whole = |of: &Statement| matches!(of, Statement::Declare(_, _, _, Expr::Slice(from, _, last)) if from == own && **last == Expr::Number(count.parse().unwrap_or_default(), count.clone()));
            let is_loop = |of: &Statement| matches!(of, Statement::For(_, _, Some(end), body) if *end == Expr::Number(count.parse().unwrap_or_default(), count.clone()) && format!("{body:?}").contains(&format!("Index({own:?}")));
            let is_known = block.body.iter().any(|of| is_whole(of) || is_loop(of))
                || self.functions.contains_key(count)
                || self.functions.values().any(|known| known.lengths.iter().any(|(_, own)| own == count))
                || block.body.iter().any(|of| self.takes(&format!("{of:?}"), own, count));
            ensure!(is_known, "{name}: nothing says why `{own}` has {count} items");
        }
        let mut parameters = Vec::new();
        for (own, ty) in &block.parameters {
            let ty =
                ty.or(self.around.get("acc").copied()).with_context(|| format!("`{own}` has no type"))?;
            scope.own.insert(own.clone(), ty);
            parameters.push((own.clone(), ty));
        }
        let mut body = String::new();
        for (own, ty, lean) in before {
            scope.own.insert(own.to_string(), *ty);
            known.insert(own.to_string());
            let _ = writeln!(body, "  let mut {own} : {} := {lean}", ty.lean());
        }
        scope.statements(&block.body, 1, &mut body).with_context(|| name.to_string())?;
        let mut of = scope.result.map(|ty| ty.lean().to_string());
        if !gives.is_empty() {
            ensure!(of.is_none(), "{name} returns something");
            let own: Vec<Ty> = gives
                .iter()
                .map(|own| scope.ty(own).with_context(|| format!("nothing is called `{own}`")))
                .collect::<Result<_>>()?;
            of = Some(own.iter().map(|ty| ty.lean()).collect::<Vec<_>>().join(" × "));
            let list = gives.join(", ");
            let _ = writeln!(body, "  return {}", if gives.len() == 1 { list } else { format!("({list})") });
        }
        let of = of.with_context(|| format!("{name} gives nothing"))?;
        let needs: Vec<String> =
            AROUND.iter().filter(|own| scope.needs.contains(**own)).map(|own| own.to_string()).collect();
        ensure!(scope.needs.iter().all(|own| needs.contains(own)), "{name} needs {:?}", scope.needs);
        let above: String = block.above.iter().map(|told| format!("-- {told}\n")).collect();
        let mut lean = format!("\n{above}/-- {} -/\n", crate::lean::wrapped(about));
        let given = needs
            .iter()
            .map(|own| (own, self.around[own]))
            .chain(parameters.iter().map(|(own, ty)| (own, *ty)));
        let parts =
            given.map(|(own, ty)| format!("({own} : {})", ty.lean())).chain([format!(": {of} := Id.run do")]);
        let mut line = format!("def {name}");
        for part in parts {
            if line.chars().count() + part.chars().count() > 118 {
                lean += &line;
                line = "\n   ".to_string();
            }
            line += " ";
            line += &part;
        }
        lean += &line;
        lean.push('\n');
        // What changes and comes from outside.
        for own in needs.iter().chain(parameters.iter().map(|(own, _)| own)) {
            if all.contains(own) && !known.contains(own) {
                let _ = writeln!(lean, "  let mut {own} := {own}");
            }
        }
        lean += &body;
        let result = if gives == ["acc"] { None } else { scope.result };
        let parameters = parameters.iter().map(|(_, ty)| *ty).collect();
        // Its own name in the text is the one that calls it.
        let called = block.name.clone().unwrap_or_else(|| name.to_string());
        let place = |own: &str| block.parameters.iter().position(|(name, _)| name == own).unwrap_or_default();
        let lengths = block.counts.iter().map(|(own, count)| (place(own), count.clone())).collect();
        self.functions.insert(called, Known { lean: name.to_string(), needs, parameters, lengths, result });
        Ok(lean)
    }
}
