//! Functions of C as functions of Lean, which do the same on a memory of bytes (`Codecs.C.Machine`).
//!
//! - A number is one of Lean's with as many bits, and an address is a `UInt32`. A variable whose address nobody takes is one of Lean's.
//!   Records, arrays and the others have their place in memory: from `stack` on, which every function gets from its caller.
//! - What an expression does stands in statements of its own, in the order in which C may do it, and only where C gets to it: what is behind
//!   `&&`, `||` and `?` is done in a branch.
//! - A loop is `for _ in C.loop do`, and a `goto` goes to a number of a loop around the whole function.
//! - What is not read here stops the generator. So does what C leaves open and what would mean something else in Lean.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context as _, Result, bail, ensure};

use crate::parse;
use crate::source::Program;
use crate::tokens::Preprocessor;
use crate::tree::{Declaration, Expr, Function, Initial, Item, Statement};
use crate::types::{INT, Signature, Statics, Symbol, Type, UNSIGNED, World, of_number};

/// What an expression gives.
#[derive(Clone, Debug)]
struct Value {
    /// As Lean writes it. For a constant and for an address that has only `offset` it is empty.
    text: String,
    of: Type,
    constant: Option<i64>,
    /// A Boolean value, which C has as 0 or 1.
    is_truth: bool,
    /// Whether it stands alone, without parentheses.
    is_one: bool,
    /// Whether it does something where it stands: `(← …)`.
    acts: bool,
    /// For an address: what is added to it, and the names of the fields that this goes to.
    offset: i64,
    path: String,
}

impl Value {
    fn new(text: impl Into<String>, of: Type) -> Value {
        let (text, path) = (text.into(), String::new());
        Value { text, of, constant: None, is_truth: false, is_one: false, acts: false, offset: 0, path }
    }

    fn one(text: impl Into<String>, of: Type) -> Value {
        Value { is_one: true, ..Value::new(text, of) }
    }

    fn act(text: String, of: Type) -> Value {
        Value { acts: true, ..Value::one(format!("(← {text})"), of) }
    }

    fn truth(text: String) -> Value {
        Value { is_truth: true, ..Value::new(text, INT) }
    }

    fn number(value: i64, of: Type) -> Value {
        Value { constant: Some(wrapped(value, &of)), ..Value::one("", of) }
    }

    /// The whole of it.
    fn text(&self) -> String {
        if let Some(value) = self.constant {
            return if value < 0 { format!("({value})") } else { value.to_string() };
        }
        let path = if self.path.is_empty() { String::new() } else { format!(" /- {} -/", self.path) };
        match self.offset {
            0 if self.path.is_empty() && !self.text.is_empty() => self.text.clone(),
            offset if self.text.is_empty() => format!("({offset}{path} : UInt32)"),
            offset if offset < 0 => format!("{} - {}{path}", self.text, -offset),
            offset => format!("{} + {offset}{path}", self.text),
        }
    }

    /// As an operand or an argument.
    fn apart(&self) -> String {
        let text = self.text();
        let is_one = self.constant.is_some() || self.text.is_empty() || self.is_one && text == self.text;
        if is_one { text } else { format!("({text})") }
    }
}

/// A number in as many bits as a type has.
fn wrapped(value: i64, of: &Type) -> i64 {
    match of {
        Type::Number { bytes: 1, is_signed: false } => i64::from(value as u8),
        Type::Number { bytes: 1, is_signed: true } => i64::from(value as i8),
        Type::Number { bytes: 2, is_signed: false } => i64::from(value as u16),
        Type::Number { bytes: 2, is_signed: true } => i64::from(value as i16),
        Type::Number { bytes: 4, is_signed: true } => i64::from(value as i32),
        Type::Number { bytes: 4, .. } | Type::Pointer(_) => i64::from(value as u32),
        _ => value,
    }
}

/// How many bytes a number has, and whether it has a sign. An address has none.
fn number(of: &Type) -> Result<(u32, bool)> {
    match of {
        Type::Number { bytes, is_signed } => Ok((*bytes, *is_signed)),
        Type::Pointer(_) => Ok((4, false)),
        _ => bail!("this is no number"),
    }
}

/// A type in Lean.
fn lean(of: &Type) -> Result<String> {
    let (bytes, is_signed) = number(of)?;
    Ok(format!("{}Int{}", if is_signed { "" } else { "U" }, 8 * bytes))
}

/// What a number becomes before anything is done with it: an `int` when it is smaller.
fn promoted(of: &Type) -> Type {
    match of {
        Type::Number { bytes: 1 | 2, .. } => INT,
        of => of.clone(),
    }
}

/// What an assignment goes to.
enum Place {
    Variable(String, Type),
    /// The address of a value of a type.
    Memory(Value, Type),
    /// Some bits of a number: the lowest one, and how many.
    Bits(Value, Type, u32, u32),
}

/// What `break` and `continue` leave.
#[derive(Clone, Copy, PartialEq)]
enum Inside {
    Loop,
    Switch,
}

/// A function in Lean.
struct Made {
    /// What stands before it, and its lines.
    head: String,
    lines: Vec<String>,
    calls: BTreeSet<String>,
    /// How many bytes it has in memory.
    frame: u32,
    file: String,
}

/// Where the text of a function has what is known when all functions are: the memory of the one that is called.
const STACK: char = '\u{1}';

/// The words that Lean has for something else.
const TAKEN: [&str; 25] = [
    "abbrev", "at", "by", "def", "do", "else", "end", "for", "from", "fun", "have", "if", "in", "instance",
    "let", "match", "mut", "open", "return", "section", "show", "then", "this", "where", "with",
];

/// The names of `Codecs.C.Machine` and of what is made here, which a variable may not have.
const OWN: [&str; 21] = [
    "alloc",
    "copy",
    "fill",
    "holds",
    "jumpsHere",
    "loop",
    "notZero",
    "part",
    "put16",
    "put32",
    "put8",
    "result",
    "s16",
    "s32",
    "s8",
    "stack",
    "statics",
    "truth",
    "u16",
    "u32",
    "u8",
];

fn name_of(name: &str) -> String {
    match name {
        _ if TAKEN.contains(&name) => format!("«{name}»"),
        _ if OWN.contains(&name) => format!("{name}_"),
        _ => name.to_string(),
    }
}

/// What is made of a program.
#[derive(Default)]
pub struct Library {
    statics: Statics,
    functions: BTreeMap<String, Made>,
    records: BTreeMap<String, Vec<String>>,
    /// Every function, every variable that stays and every record of the files that are read, by the file and the line where it begins.
    pub parts: BTreeMap<(String, usize), Part>,
    /// The files that are read.
    pub files: BTreeSet<String>,
    /// Where the variables are that stay, by their names, each place once and in the order in which they come.
    globals: BTreeMap<String, Vec<u32>>,
}

/// Something that a file defines.
pub struct Part {
    pub name: String,
    pub kind: PartKind,
    /// The functions that it calls.
    pub calls: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartKind {
    Function,
    Variable,
    Record,
    /// A name for a type.
    Name,
}

impl Library {
    /// Reads every file of a program that ends in `.c`, with those that it includes.
    pub fn read(program: &Program) -> Result<Library> {
        let mut library = Library::default();
        for file in program.files.keys().filter(|name| name.ends_with(".c")) {
            let (tokens, files) = Preprocessor::run(&program.files, file)?;
            library.files.extend(files);
            let mut world = World::new();
            for own in parse::items(&tokens)? {
                let place = own.from.to_string();
                let at = (own.from.file.to_string(), own.from.line);
                let read = match &own.item {
                    Item::Declare(declaration) => library.declare(&mut world, declaration, &place, &at),
                    Item::Function(function) => {
                        let source = &program.files[&own.from.file];
                        let lines =
                            source.lines().skip(own.from.line - 1).take(own.to.line + 1 - own.from.line);
                        let section = program.sections.get(&own.from.file).cloned().unwrap_or_default();
                        let head = format!(
                            "/-- `{}` ({} {section}, {}):\n```c\n{}\n``` -/",
                            function.declarator.name().unwrap_or_default(),
                            program.name,
                            own.from.file,
                            lines.collect::<Vec<_>>().join("\n").replace("-/", "- /")
                        );
                        library.function(&mut world, function, head, &at)
                    }
                };
                read.with_context(|| place)?;
            }
            library.records(&world);
        }
        Ok(library)
    }
}

impl Library {
    /// A declaration outside of functions.
    fn declare(
        &mut self,
        world: &mut World,
        own: &Declaration,
        place: &str,
        at: &(String, usize),
    ) -> Result<()> {
        let base = world.base(&own.words)?;
        let mut part = |name: &str, kind| {
            self.parts.insert(at.clone(), Part { name: name.to_string(), kind, calls: vec![] });
        };
        if let Some(name) = own.defines() {
            part(name, PartKind::Record);
        }
        for declared in &own.all {
            let (name, of) = world.declared(&base, &declared.declarator)?;
            let name = name.context("a declaration without a name")?;
            if own.has("typedef") {
                if own.defines().is_none() {
                    part(&name, PartKind::Name);
                }
                world.name_record(&of, &name);
                world.define(&name, Symbol::Type(of));
            } else if let Type::Function(own) = of {
                world.define(&name, Symbol::Function(own));
            } else {
                ensure!(!own.has("extern"), "`{name}` is defined somewhere else");
                part(&name, PartKind::Variable);
                let key = format!("{place} {name}");
                let (at, of) = world.global(&mut self.statics, &key, of, declared.value.as_ref())?;
                let places = self.globals.entry(name.clone()).or_default();
                if !places.contains(&at) {
                    places.push(at);
                }
                world.define(&name, Symbol::Global(at, of));
            }
        }
        Ok(())
    }

    /// Where the fields of the records are.
    fn records(&mut self, world: &World) {
        for own in world.records.iter().filter(|own| !own.name.is_empty()) {
            let Some(fields) = &own.fields else { continue };
            let mut lines = vec![format!("def {}.size : UInt32 := {}", own.name, own.size)];
            for field in fields.iter().filter(|field| field.bits.is_none()) {
                lines.push(format!("def {}.{} : UInt32 := {}", own.name, field.name, field.at));
            }
            self.records.insert(own.name.clone(), lines);
        }
    }

    fn function(
        &mut self,
        world: &mut World,
        function: &Function,
        head: String,
        at: &(String, usize),
    ) -> Result<()> {
        let file = &*at.0;
        let base = world.base(&function.words)?;
        let (name, of) = world.declared(&base, &function.declarator)?;
        let name = name.context("a function without a name")?;
        let Type::Function(signature) = of else { bail!("`{name}` is no function") };
        let parameters = function.declarator.parameters().context("a function without parameters")?;
        let own = Signature { has_dots: parameters.has_dots, ..(*signature).clone() };
        world.define(&name, Symbol::Function(Rc::new(own)));
        let parameters = world.parameters(parameters)?;
        world.open();
        let mut body = Body {
            world,
            statics: &mut self.statics,
            lines: vec![],
            depth: 1,
            fresh: 0,
            frame: 0,
            result: signature.result.clone(),
            inside: vec![],
            labels: vec![],
            taken: BTreeSet::new(),
            set: BTreeSet::new(),
            calls: BTreeSet::new(),
        };
        look(&function.body, &mut body.taken, &mut body.set);
        let given = body.head(parameters)?;
        let mut ends = body.block(&function.body, true)?;
        if signature.result != Type::Void && !ends {
            // C has no value for a function that ends without one.
            body.push("throw .noValue");
            ends = true;
        }
        if body.lines.is_empty() || !ends && signature.result == Type::Void && body.lines.last().is_none() {
            body.push("pure ()");
        }
        let result = match &signature.result {
            Type::Void | Type::Record(_) => "Unit".to_string(),
            of => lean(of)?,
        };
        let head = format!("{head}\ndef {name}{STACK}{name}{STACK}{given} : M {result} := do");
        let own = Made {
            head,
            calls: std::mem::take(&mut body.calls),
            frame: body.frame.next_multiple_of(16),
            lines: std::mem::take(&mut body.lines),
            file: file.to_string(),
        };
        world.close();
        let calls = own.calls.iter().cloned().collect();
        self.parts.insert(at.clone(), Part { name: name.clone(), kind: PartKind::Function, calls });
        match self.functions.get(&name) {
            // A file that several include has the same functions for each.
            Some(known) if known.file == file && known.lines == own.lines => {}
            Some(known) => bail!("`{name}` is in {} and in {file}", known.file),
            None => {
                self.functions.insert(name, own);
            }
        }
        Ok(())
    }

    /// How many bytes a function needs in memory, with those that it calls.
    fn need(&self, name: &str, known: &mut BTreeMap<String, u32>, above: &mut Vec<String>) -> Result<u32> {
        if let Some(need) = known.get(name) {
            return Ok(*need);
        }
        ensure!(!above.contains(&name.to_string()), "`{name}` calls itself");
        above.push(name.to_string());
        let own = self.functions.get(name).with_context(|| format!("`{name}` is defined nowhere"))?;
        let mut most = 0;
        for called in &own.calls {
            most = most.max(self.need(called, known, above)?);
        }
        above.pop();
        known.insert(name.to_string(), own.frame + most);
        Ok(own.frame + most)
    }

    /// The modules, by their names below `Codecs/C/Gen/`. `name` is that of the namespace, and `about` says where the program is from.
    pub fn modules(&self, name: &str, about: &str) -> Result<Vec<(String, String)>> {
        let mut needs = BTreeMap::new();
        for own in self.functions.keys() {
            self.need(own, &mut needs, &mut vec![])?;
        }
        // The text of a call or a head with what is known now.
        let put = |line: &str, frame: Option<u32>| -> String {
            let mut out = String::new();
            for (at, part) in line.split(STACK).enumerate() {
                match (at % 2, frame) {
                    (0, _) => out += part,
                    _ if needs[part] == 0 => {}
                    (_, None) => out += " (stack : UInt32)",
                    (_, Some(0)) => out += " stack",
                    (_, Some(frame)) => out += &format!(" (stack + {frame})"),
                }
            }
            out
        };
        // The files in an order in which each has before it what it calls.
        let mut files: BTreeMap<&str, Vec<&String>> = BTreeMap::new();
        let mut done = BTreeSet::new();
        let mut order = Vec::new();
        for own in self.functions.keys() {
            self.sort(own, &mut done, &mut order);
        }
        for own in order {
            files.entry(&self.functions[own].file).or_default().push(own);
        }
        let module = |file: &str| {
            let words = file.trim_end_matches(".c").replace(".h", "_h");
            words.split('_').map(|word| word[..1].to_uppercase() + &word[1..]).collect::<String>()
        };
        let mark = format!("-- Generated by `codecs-c gen` from {about}. Do not edit.\n");
        let mut all = Vec::new();
        let mut imports = vec![format!("Codecs.C.Gen.{name}.Statics")];
        for (file, own) in &files {
            let others: BTreeSet<&str> = own
                .iter()
                .flat_map(|own| &self.functions[*own].calls)
                .map(|called| self.functions[called].file.as_str())
                .filter(|other| other != file)
                .collect();
            let mut text = mark.clone();
            text += "import Codecs.C.Machine\n";
            for other in others {
                text += &format!("import Codecs.C.Gen.{name}.{}\n", module(other));
            }
            text += &format!("\nset_option linter.unusedVariables false\n\nnamespace Codecs.C.{name}\n");
            for own in own {
                let own = &self.functions[*own];
                text += &format!("\n{}\n", put(&own.head, None));
                for line in &own.lines {
                    text += &put(line, Some(own.frame));
                    text.push('\n');
                }
            }
            text += &format!("\nend Codecs.C.{name}\n");
            all.push((format!("{name}/{}.lean", module(file)), text));
            imports.push(format!("Codecs.C.Gen.{name}.{}", module(file)));
        }
        let bytes = &self.statics.bytes;
        let rows: Vec<String> = bytes
            .chunks(64)
            .map(|row| {
                format!("0x{}", row.iter().rev().map(|byte| format!("{byte:02x}")).collect::<String>())
            })
            .collect();
        let most = needs.values().max().copied().unwrap_or(0).next_multiple_of(16);
        let records: Vec<String> = self.records.values().map(|own| own.join("\n")).collect();
        let globals = self.globals.iter().flat_map(|(name, places)| {
            places.iter().enumerate().map(move |(i, at)| {
                let number = if i == 0 { String::new() } else { format!("_{}", i + 1) };
                format!("def {name}{number} : UInt32 := {at}")
            })
        });
        let globals: Vec<String> = globals.collect();
        all.push((
            format!("{name}/Statics.lean"),
            format!(
                "{mark}import Codecs.C.Machine\n\nnamespace Codecs.C.{name}\n\n\
                 /-- The variables that are there from the beginning, from the first address on: rows of 64 bytes, each as one number whose lowest byte is \
                 the first. -/\ndef statics : ByteArray := rows {} [\n  {}]\n\n\
                 /-- How much memory the functions need for their own variables. -/\ndef most : UInt32 := {most}\n\n\
                 /-! Where the variables are that stay. One that several places define has a number behind its name from the second one on. -/\n\n{}\n\n\
                 /-! Where the fields of records are, and how large these are. -/\n\n{}\n\nend Codecs.C.{name}\n",
                bytes.len(),
                rows.join(",\n  "),
                globals.join("\n"),
                records.join("\n")
            ),
        ));
        let imports: Vec<String> = imports.iter().map(|own| format!("import {own}")).collect();
        all.push((format!("{name}/Index.lean"), format!("{mark}{}\n", imports.join("\n"))));
        Ok(all)
    }

    fn sort<'a>(&'a self, name: &'a String, done: &mut BTreeSet<&'a String>, order: &mut Vec<&'a String>) {
        if done.insert(name) {
            for called in &self.functions[name].calls {
                if let Some((called, _)) = self.functions.get_key_value(called) {
                    self.sort(called, done, order);
                }
            }
            order.push(name);
        }
    }
}

/// The names whose address is taken, and those that get another value.
fn look(all: &[Statement], taken: &mut BTreeSet<String>, set: &mut BTreeSet<String>) {
    for own in all {
        own.walk(&mut |expr| match expr {
            Expr::Before(sign, of) if sign == "&" => taken.extend(base(of)),
            Expr::Before(sign, of) if sign == "++" || sign == "--" => set.extend(base(of)),
            Expr::After(of, _) | Expr::Assign(_, of, _) => set.extend(base(of)),
            _ => {}
        });
    }
}

/// The variable that an expression is, or is a part of.
fn base(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Name(name) => Some(name.clone()),
        Expr::Paren(of) | Expr::Member(of, false, _) => base(of),
        _ => None,
    }
}

/// The body of a function on its way to Lean.
struct Body<'a> {
    world: &'a mut World,
    statics: &'a mut Statics,
    lines: Vec<String>,
    depth: usize,
    /// How many names were made.
    fresh: usize,
    frame: u32,
    result: Type,
    inside: Vec<Inside>,
    /// The labels, whose number is one more than their place here.
    labels: Vec<String>,
    /// The names whose address is taken, and those that are set.
    taken: BTreeSet<String>,
    set: BTreeSet<String>,
    calls: BTreeSet<String>,
}

impl Body<'_> {
    fn push(&mut self, line: impl AsRef<str>) {
        self.lines.push("  ".repeat(self.depth) + line.as_ref());
    }

    /// Lines of their own, one step to the right.
    fn part<T>(&mut self, make: impl FnOnce(&mut Self) -> Result<T>) -> Result<(T, Vec<String>)> {
        let before = std::mem::take(&mut self.lines);
        self.depth += 1;
        let made = make(self);
        self.depth -= 1;
        let own = std::mem::replace(&mut self.lines, before);
        Ok((made?, own))
    }

    fn put(&mut self, lines: Vec<String>) {
        if lines.is_empty() {
            self.lines.push("  ".repeat(self.depth + 1) + "pure ()");
        }
        self.lines.extend(lines);
    }

    fn name(&mut self) -> String {
        self.fresh += 1;
        format!("t{}", self.fresh)
    }

    /// Memory for a value of a type.
    fn slot(&mut self, of: &Type) -> Result<u32> {
        let at = self.frame.next_multiple_of(self.world.align(of)?);
        self.frame = at + self.world.size(of)?;
        Ok(at)
    }

    /// The parameters, and what is done with them first.
    fn head(&mut self, parameters: Vec<(Option<String>, Type)>) -> Result<String> {
        let mut given = String::new();
        if let Type::Record(_) = self.result {
            given += " (result : UInt32)";
        }
        for (at, (name, of)) in parameters.into_iter().enumerate() {
            let name = name.unwrap_or_else(|| format!("_p{at}"));
            let own = name_of(&name);
            let is_record = matches!(of, Type::Record(_));
            given += &format!(" ({own} : {})", if is_record { "UInt32".to_string() } else { lean(&of)? });
            if is_record || self.taken.contains(&name) {
                // It has a place of its own.
                let at = self.slot(&of)?;
                let to = Place::Memory(
                    Value { offset: i64::from(at), ..Value::one("stack", UNSIGNED) },
                    of.clone(),
                );
                self.store(&to, Value::one(own, of.clone()))?;
                self.world.define(&name, Symbol::Slot(at, of));
                continue;
            }
            if self.set.contains(&name) {
                self.push(format!("let mut {own} := {own}"));
            }
            self.world.define(&name, Symbol::Local(own, of));
        }
        Ok(given)
    }

    /// Statements one after the other, and whether nothing goes on behind them. `is_whole` is the body of a function.
    fn block(&mut self, all: &[Statement], is_whole: bool) -> Result<bool> {
        if is_whole && all.iter().any(|own| matches!(own, Statement::Label(..))) {
            return self.labelled(all);
        }
        for own in all {
            if self.statement(own)? {
                // What stands behind it is never done.
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The body of a function with labels: a loop that goes to one part after the other, or to that of a label.
    fn labelled(&mut self, all: &[Statement]) -> Result<bool> {
        let mut parts: Vec<Vec<&Statement>> = vec![vec![]];
        for mut own in all {
            while let Statement::Label(name, next) = own {
                self.labels.push(name.clone());
                parts.push(vec![]);
                own = next;
            }
            parts.last_mut().context("there is one")?.push(own);
        }
        // Variables are there in every part.
        for own in all {
            if let Statement::Declare(own) = own {
                self.declare(own, true)?;
            }
        }
        self.push("let mut part : UInt32 := 0");
        self.push("for _ in loop do");
        self.push("  match part with");
        self.depth += 1;
        self.inside.push(Inside::Loop);
        for (at, own) in parts.iter().enumerate() {
            let name = at.checked_sub(1).map_or(String::new(), |at| format!(" -- {}", self.labels[at]));
            self.push(format!("| {at} =>{name}"));
            let (ends, lines) = self.part(|body| {
                for own in own {
                    if body.statement(own)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            })?;
            if !lines.is_empty() || ends {
                self.put(lines);
            }
            if !ends {
                self.push(if at + 1 < parts.len() {
                    format!("  part := {}", at + 1)
                } else {
                    "  return".into()
                });
            }
        }
        self.push("| _ => throw .noValue");
        self.inside.pop();
        self.depth -= 1;
        if self.result != Type::Void {
            self.push("throw .noValue");
        }
        Ok(true)
    }

    /// Declares variables, `is_only` without giving them their values.
    fn declare(&mut self, own: &Declaration, is_only: bool) -> Result<()> {
        ensure!(!own.has("static") && !own.has("extern"), "a variable that stays, in a function");
        let base = self.world.base(&own.words)?;
        for declared in &own.all {
            let (name, of) = self.world.declared(&base, &declared.declarator)?;
            let name = name.context("a declaration without a name")?;
            if own.has("typedef") {
                self.world.define(&name, Symbol::Type(of));
                continue;
            }
            let is_number = matches!(of, Type::Number { .. } | Type::Pointer(_));
            if is_number && !self.taken.contains(&name) {
                let mut lean_name = name_of(&name);
                while self.world.locals().contains(&*lean_name) {
                    lean_name = format!("{}_", lean_name.trim_matches(['«', '»']));
                }
                // Its value may speak of another variable that has the same name.
                let value = match &declared.value {
                    Some(Initial::One(value)) if !is_only => {
                        let value = self.value(value)?;
                        self.to(value, &of)?.text()
                    }
                    Some(Initial::All(..)) => bail!("a list for one value"),
                    _ => "0".to_string(),
                };
                self.push(format!("let mut {lean_name} : {} := {value}", lean(&of)?));
                self.world.define(&name, Symbol::Local(lean_name, of));
                continue;
            }
            let at = self.slot(&of)?;
            self.world.define(&name, Symbol::Slot(at, of.clone()));
            ensure!(!is_only || declared.value.is_none(), "a value before labels");
            if let Some(value) = &declared.value {
                let to = Value { offset: i64::from(at), ..Value::one("stack", UNSIGNED) };
                self.initial(to, &of, value)?;
            }
        }
        Ok(())
    }

    /// Gives a variable in memory its first value.
    fn initial(&mut self, to: Value, of: &Type, value: &Initial) -> Result<()> {
        match value {
            Initial::One(value) => {
                let value = self.value(value)?;
                self.store(&Place::Memory(to, of.clone()), value)
            }
            Initial::All(..) => {
                ensure!(is_zero(value), "values for a part of a variable in memory");
                let size = self.world.size(of)?;
                self.push(format!("fill {} 0 {size}", to.apart()));
                Ok(())
            }
        }
    }

    /// A statement, and whether nothing goes on behind it.
    fn statement(&mut self, statement: &Statement) -> Result<bool> {
        match statement {
            Statement::Nothing => {}
            Statement::Declare(own) => {
                if !self.labels.is_empty() && self.depth == 3 {
                    // It is there already, and gets its value here.
                    for declared in own.all.iter().filter(|own| own.value.is_some()) {
                        let name = declared.declarator.name().context("a name")?.to_string();
                        let Some(Initial::One(value)) = &declared.value else {
                            bail!("a list behind a label")
                        };
                        let value = self.value(value)?;
                        let to = self.place(&Expr::Name(name))?;
                        self.store(&to, value)?;
                    }
                } else {
                    self.declare(own, false)?;
                }
            }
            Statement::Do(expr) => return self.run(expr),
            Statement::Block(all) => {
                self.world.open();
                let ends = self.block(all, false);
                self.world.close();
                return ends;
            }
            Statement::If(test, yes, no) => {
                if let Expr::Before(sign, called) = test
                    && let (true, Expr::Call(called, _)) = (sign == "!", &**called)
                    && **called == Expr::Name("setjmp".to_string())
                {
                    ensure!(
                        no.is_none() && matches!(**yes, Statement::Do(Expr::Call(..))),
                        "`setjmp` around more than a call"
                    );
                    self.push("jumpsHere do");
                    let (_, lines) = self.part(|body| body.statement(yes))?;
                    self.put(lines);
                    return Ok(false);
                }
                let test = self.test(test)?;
                if let Some(value) = test.constant {
                    return if value != 0 {
                        self.statement(yes)
                    } else {
                        no.as_ref().map_or(Ok(false), |no| self.statement(no))
                    };
                }
                self.push(format!("if {} then", condition(&test)));
                let (yes, lines) = self.part(|body| body.scoped(yes))?;
                self.put(lines);
                let Some(no) = no else { return Ok(false) };
                self.push("else");
                let (no, lines) = self.part(|body| body.scoped(no))?;
                self.put(lines);
                return Ok(yes && no);
            }
            Statement::While(test, body) => return self.repeat(Some(test), body, None, false),
            Statement::DoWhile(body, test) => return self.repeat(Some(test), body, None, true),
            Statement::For([first, test, next], body) => {
                if let Some(first) = first {
                    self.run(first)?;
                }
                return self.repeat(test.as_ref(), body, next.as_ref(), false);
            }
            Statement::Switch(of, body) => return self.switch(of, body),
            Statement::Case(..) | Statement::Label(..) => bail!("a label inside of something else"),
            Statement::Goto(name) => {
                let at = self.labels.iter().position(|own| own == name);
                let at = at.with_context(|| format!("`goto {name}` goes nowhere"))?;
                ensure!(
                    self.inside.iter().filter(|own| **own == Inside::Loop).count() == 1,
                    "a `goto` out of a loop"
                );
                self.push(format!("part := {}", at + 1));
                self.push("continue");
                return Ok(true);
            }
            Statement::Break => {
                ensure!(self.inside.last() == Some(&Inside::Loop), "a `break` in the middle of a case");
                self.push("break");
                return Ok(true);
            }
            Statement::Continue => {
                ensure!(self.inside.last() == Some(&Inside::Loop), "a `continue` out of a case");
                self.push("continue");
                return Ok(true);
            }
            Statement::Return(value) => {
                match (value, self.result.clone()) {
                    (None, Type::Void) => self.push("return"),
                    (Some(value), Type::Record(_)) => {
                        let value = self.value(value)?;
                        let to = Place::Memory(Value::one("result", UNSIGNED), self.result.clone());
                        self.store(&to, value)?;
                        self.push("return");
                    }
                    (Some(value), of) => {
                        let value = self.value(value)?;
                        let value = self.to(value, &of)?;
                        self.push(format!("return {}", value.text()));
                    }
                    _ => bail!("a `return` of another type"),
                }
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A statement in a block of its own.
    fn scoped(&mut self, own: &Statement) -> Result<bool> {
        self.world.open();
        let ends = self.statement(own);
        self.world.close();
        ends
    }

    /// A loop. `is_after` has its test at the end.
    fn repeat(
        &mut self,
        test: Option<&Expr>,
        body: &Statement,
        next: Option<&Expr>,
        is_after: bool,
    ) -> Result<bool> {
        let goes_on = continues(body);
        ensure!(!(goes_on && is_after), "a `continue` in a loop that tests at its end");
        // `continue` goes to what is done at the end, so that stands at the beginning, but for the first time.
        let is_first = (goes_on && next.is_some()).then(|| self.name());
        if let Some(name) = &is_first {
            self.push(format!("let mut {name} := true"));
        }
        self.push("for _ in loop do");
        self.inside.push(Inside::Loop);
        let ((), lines) = self.part(|own| {
            if let (Some(name), Some(next)) = (&is_first, next) {
                own.push(format!("if {name} then"));
                own.push(format!("  {name} := false"));
                own.push("else");
                let (_, lines) = own.part(|own| own.run(next))?;
                own.put(lines);
            }
            let leave = |own: &mut Self| -> Result<()> {
                if let Some(test) = test {
                    let test = own.test(test)?;
                    match test.constant {
                        Some(0) => own.push("break"),
                        Some(_) => {}
                        None => own.push(format!("unless {} do break", condition(&test))),
                    }
                }
                Ok(())
            };
            if !is_after {
                leave(own)?;
            }
            let ends = own.scoped(body)?;
            if !ends {
                if let (None, Some(next)) = (&is_first, next) {
                    own.run(next)?;
                }
                if is_after {
                    leave(own)?;
                }
            }
            Ok(())
        })?;
        self.inside.pop();
        self.put(lines);
        Ok(false)
    }

    /// The cases of a `switch`, each of which ends by itself.
    fn switch(&mut self, of: &Expr, body: &Statement) -> Result<bool> {
        let Statement::Block(all) = body else { bail!("a `switch` without a block") };
        let mut cases: Vec<(Vec<Option<i64>>, Vec<&Statement>)> = Vec::new();
        for mut own in all {
            let mut labels = Vec::new();
            while let Statement::Case(value, next) = own {
                labels.push(value.as_ref().map(|value| self.world.constant(value)).transpose()?);
                own = next;
            }
            if !labels.is_empty() {
                cases.push((labels, vec![]));
            }
            cases.last_mut().context("a statement before the first case")?.1.push(own);
        }
        let of = self.value(of)?;
        let of = self.to(of, &INT)?;
        let of = self.keep(of);
        self.inside.push(Inside::Switch);
        let count = cases.len();
        let (mut all_end, mut has_default) = (true, false);
        for (at, (labels, own)) in cases.iter().enumerate() {
            let is_default = labels.contains(&None);
            ensure!(!is_default || at + 1 == count, "a case behind `default`");
            has_default |= is_default;
            let tests: Vec<String> =
                labels.iter().flatten().map(|value| format!("{} == {value}", of.apart())).collect();
            let head = if at == 0 { "" } else { "else " };
            self.push(match is_default {
                true if at == 0 => bail!("only a default"),
                true => "else".to_string(),
                false => format!("{head}if {} then", tests.join(" || ")),
            });
            let ((ends, goes_on), lines) = self.part(|body| {
                body.world.open();
                let mut ends = (false, true);
                for (at, one) in own.iter().enumerate() {
                    if **one == Statement::Break {
                        ends = (false, false);
                        break;
                    }
                    // `break` at the end of the block of a case.
                    if let Statement::Block(inside) = one
                        && let (Some((Statement::Break, inside)), true) =
                            (inside.split_last(), at + 1 == own.len())
                    {
                        body.block(inside, false)?;
                        ends = (false, false);
                        break;
                    }
                    if body.statement(one)? {
                        ends = (true, false);
                        break;
                    }
                }
                body.world.close();
                Ok(ends)
            })?;
            self.put(lines);
            ensure!(!goes_on || at + 1 == count, "a case that goes on into the next one");
            all_end &= ends;
        }
        self.inside.pop();
        Ok(all_end && has_default)
    }

    /// Does what an expression does, and whether nothing goes on behind it.
    fn run(&mut self, expr: &Expr) -> Result<bool> {
        match expr {
            Expr::Paren(own) => return self.run(own),
            Expr::Comma(left, right) => {
                self.run(left)?;
                return self.run(right);
            }
            Expr::Cast(to, own) if self.world.type_name(to)? == Type::Void => return self.run(own),
            Expr::Assign(..) => {
                self.assign(expr, false)?;
            }
            Expr::Before(sign, of) | Expr::After(of, sign) if sign == "++" || sign == "--" => {
                self.step(of, sign == "++", None)?;
            }
            Expr::Call(..) => {
                let own = self.call(expr)?;
                if own.acts {
                    let text = own.text.trim_start_matches("(← ");
                    let text = text.strip_suffix(')').context("an act")?;
                    let is_nothing = own.of == Type::Void;
                    self.push(if is_nothing { text.to_string() } else { format!("discard <| {text}") });
                }
                return Ok(own.text == "throw");
            }
            _ => {
                let own = self.value(expr)?;
                if own.acts {
                    self.push(format!("let _ := {}", own.text()));
                }
            }
        }
        Ok(false)
    }

    /// A value under a name, so that it stays as it is.
    fn keep(&mut self, own: Value) -> Value {
        if own.constant.is_some() || own.text.is_empty() {
            return own;
        }
        let is_kept = own.is_one
            && (own.text == "stack" || own.text.starts_with('t') && own.text[1..].parse::<u32>().is_ok());
        if is_kept && own.offset == 0 {
            return own;
        }
        let name = self.name();
        let text = own.text();
        match text.strip_prefix("(← ").and_then(|act| act.strip_suffix(')')) {
            Some(act) if own.is_one => self.push(format!("let {name} ← {act}")),
            _ => self.push(format!("let {name} := {text}")),
        }
        Value { is_truth: own.is_truth, ..Value::one(name, own.of) }
    }

    /// Keeps a value that something which comes later may change.
    fn keep_before(&mut self, own: Value, next: &Expr) -> Value {
        let mut changes = false;
        next.walk(&mut |one| {
            changes |= matches!(one, Expr::Assign(..) | Expr::After(..) | Expr::Call(..))
                || matches!(one, Expr::Before(sign, _) if sign == "++" || sign == "--");
        });
        if changes { self.keep(own) } else { own }
    }

    /// A number as one of another type.
    fn to(&self, own: Value, to: &Type) -> Result<Value> {
        if own.of == *to && !own.is_truth || *to == Type::Void {
            return Ok(own);
        }
        if let Some(value) = own.constant {
            return Ok(Value::number(value, to.clone()));
        }
        if let Type::Record(_) = to {
            ensure!(own.of == *to, "a record of another type");
            return Ok(own);
        }
        let mut text = own.apart();
        let (bytes, is_signed) = number(to)?;
        let (mut from, has_sign) = number(&own.of)?;
        if own.is_truth {
            text = format!("(truth {text})");
        }
        if from == bytes && has_sign == is_signed {
            return Ok(Value {
                of: to.clone(),
                is_truth: false,
                ..if own.is_truth { Value { acts: own.acts, ..Value::one(text, to.clone()) } } else { own }
            });
        }
        if from != bytes {
            text += &format!(".to{}Int{}", if has_sign { "" } else { "U" }, 8 * bytes);
            from = bytes;
        }
        if has_sign != is_signed {
            text += &format!(".to{}Int{}", if is_signed { "" } else { "U" }, 8 * from);
        }
        Ok(Value { acts: own.acts, ..Value::one(text, to.clone()) })
    }

    /// As a number of at least 32 bits.
    fn promote(&self, own: Value) -> Result<Value> {
        let of = promoted(&own.of);
        self.to(own, &of)
    }

    /// Whether a value is not 0.
    fn as_truth(&self, own: Value) -> Result<Value> {
        if own.is_truth || own.constant.is_some() {
            return Ok(own);
        }
        number(&own.of)?;
        Ok(Value { acts: own.acts, ..Value::truth(format!("{} != 0", own.apart())) })
    }

    fn test(&mut self, expr: &Expr) -> Result<Value> {
        let own = self.value(expr)?;
        self.as_truth(own)
    }

    /// The type that two numbers have together.
    fn common(&self, a: &Type, b: &Type) -> Result<Type> {
        if let Type::Pointer(_) = a {
            return Ok(a.clone());
        }
        if let Type::Pointer(_) = b {
            return Ok(b.clone());
        }
        let ((a, has_a), (b, has_b)) = (number(&promoted(a))?, number(&promoted(b))?);
        let bytes = a.max(b);
        let is_signed = (has_a || a < bytes) && (has_b || b < bytes);
        Ok(Type::Number { bytes, is_signed })
    }

    fn value(&mut self, expr: &Expr) -> Result<Value> {
        match expr {
            Expr::Number(text) => {
                let (value, of) = of_number(text)?;
                Ok(Value::number(value, of))
            }
            Expr::Letter(_) => Ok(Value::number(parse::value(expr, &|_| None)?, INT)),
            Expr::Text(parts) => {
                let (at, _) = self.world.text(self.statics, parts)?;
                let of = Type::Pointer(Rc::new(Type::Number { bytes: 1, is_signed: true }));
                Ok(Value { offset: i64::from(at), ..Value::one("", of) })
            }
            Expr::Paren(own) => self.value(own),
            Expr::SizeOf(own) => {
                let of = self.type_of(own)?;
                Ok(Value::number(i64::from(self.world.size(&of)?), UNSIGNED))
            }
            Expr::SizeOfType(own) => {
                let of = self.world.type_name(own)?;
                Ok(Value::number(i64::from(self.world.size(&of)?), UNSIGNED))
            }
            Expr::Cast(to, own) => {
                let to = self.world.type_name(to)?;
                let own = self.value(own)?;
                self.to(own, &to)
            }
            Expr::Name(name) if matches!(self.world.find(name), Some(Symbol::Constant(_))) => {
                let Some(Symbol::Constant(value)) = self.world.find(name) else { unreachable!() };
                Ok(Value::number(*value, INT))
            }
            Expr::Name(_) | Expr::Index(..) | Expr::Member(..) => {
                let place = self.place(expr)?;
                self.load(&place)
            }
            Expr::Before(sign, own) => self.before(sign, own, expr),
            Expr::After(of, sign) => {
                let before = self.step(of, sign == "++", Some(true))?;
                before.context("a value")
            }
            Expr::Call(..) => {
                let own = self.call(expr)?;
                ensure!(own.of != Type::Void, "nothing has no value");
                Ok(own)
            }
            Expr::Binary(sign, left, right) if sign == "&&" || sign == "||" => self.both(sign, left, right),
            Expr::Binary(sign, left, right) => {
                let a = self.value(left)?;
                let a = self.keep_before(a, right);
                let b = self.value(right)?;
                self.binary(sign, a, b)
            }
            Expr::Choice(test, yes, no) => self.choice(test, yes, no),
            Expr::Assign(..) => self.assign(expr, true)?.context("a value"),
            Expr::Comma(left, right) => {
                self.run(left)?;
                self.value(right)
            }
        }
    }

    /// The type of an expression, which is not done.
    fn type_of(&mut self, expr: &Expr) -> Result<Type> {
        let (lines, fresh, frame, calls) = (self.lines.clone(), self.fresh, self.frame, self.calls.clone());
        let own = match expr {
            Expr::Paren(own) => self.type_of(own)?,
            _ => match self.place(expr) {
                Ok(Place::Variable(_, of) | Place::Memory(_, of) | Place::Bits(_, of, ..)) => of,
                Err(_) => self.value(expr)?.of,
            },
        };
        (self.lines, self.fresh, self.frame, self.calls) = (lines, fresh, frame, calls);
        Ok(own)
    }

    fn before(&mut self, sign: &str, own: &Expr, expr: &Expr) -> Result<Value> {
        match sign {
            "*" => {
                let place = self.place(expr)?;
                self.load(&place)
            }
            "&" => match self.place(own)? {
                Place::Memory(at, of) => Ok(Value { of: Type::Pointer(Rc::new(of)), ..at }),
                _ => bail!("the address of something that has none"),
            },
            "++" | "--" => self.step(own, sign == "++", Some(false))?.context("a value"),
            "!" => {
                let own = self.test(own)?;
                Ok(match own.constant {
                    Some(value) => Value::number(i64::from(value == 0), INT),
                    None => Value { acts: own.acts, ..Value::truth(format!("!{}", own.apart())) },
                })
            }
            _ => {
                let own = self.value(own)?;
                let own = self.promote(own)?;
                let has_sign = number(&own.of)?.1;
                if let Some(value) = own.constant {
                    let value = match sign {
                        "-" => -value,
                        "~" => !value,
                        _ => value,
                    };
                    return Ok(Value::number(value, own.of));
                }
                let text = match sign {
                    "-" if has_sign => format!("-{}", own.apart()),
                    "-" => format!("0 - {}", own.apart()),
                    "~" => format!("~~~{}", own.apart()),
                    _ => return Ok(own),
                };
                Ok(Value { acts: own.acts, ..Value::new(text, own.of) })
            }
        }
    }

    /// `a && b` and `a || b`: what is behind the sign is done only when it decides.
    fn both(&mut self, sign: &str, left: &Expr, right: &Expr) -> Result<Value> {
        let a = self.test(left)?;
        let is_and = sign == "&&";
        let (b, lines) = self.part(|body| body.test(right))?;
        if let Some(value) = a.constant
            && (value != 0) != is_and
        {
            return Ok(Value::number(i64::from(value != 0), INT));
        }
        if lines.is_empty() && !b.acts {
            let bool_of = |own: &Value| own.constant.map_or(own.apart(), |value| (value != 0).to_string());
            return Ok(Value {
                acts: a.acts,
                ..Value::truth(format!("{} {sign} {}", bool_of(&a), bool_of(&b)))
            });
        }
        let name = self.name();
        let first = a.constant.map_or(a.text(), |value| (value != 0).to_string());
        self.push(format!("let mut {name} : Bool := {first}"));
        self.push(if is_and { format!("if {name} then") } else { format!("unless {name} do") });
        self.lines.extend(lines);
        let last = b.constant.map_or(b.text(), |value| (value != 0).to_string());
        self.push(format!("  {name} := {last}"));
        Ok(Value { is_one: true, ..Value::truth(name) })
    }

    fn choice(&mut self, test: &Expr, yes: &Expr, no: &Expr) -> Result<Value> {
        let test = self.test(test)?;
        if let Some(value) = test.constant {
            // What is not done has a type all the same, and the value has that of both.
            let (own, other) = if value != 0 { (yes, no) } else { (no, yes) };
            let other = self.type_of(other)?;
            let own = self.value(own)?;
            let of = self.common(&own.of, &other)?;
            return self.to(own, &of);
        }
        let (a, first) = self.part(|body| body.value(yes))?;
        let (b, second) = self.part(|body| body.value(no))?;
        let of = self.common(&a.of, &b.of)?;
        let (a, b) = (self.to(a, &of)?, self.to(b, &of)?);
        let name_of_type = lean(&of)?;
        if first.is_empty() && second.is_empty() && !a.acts && !b.acts {
            let text =
                format!("(if {} then {} else {} : {name_of_type})", condition(&test), a.text(), b.text());
            return Ok(Value { acts: test.acts, ..Value::one(text, of) });
        }
        let name = self.name();
        self.push(format!("let mut {name} : {name_of_type} := 0"));
        self.push(format!("if {} then", condition(&test)));
        self.lines.extend(first);
        self.push(format!("  {name} := {}", a.text()));
        self.push("else");
        self.lines.extend(second);
        self.push(format!("  {name} := {}", b.text()));
        Ok(Value::one(name, of))
    }

    fn binary(&mut self, sign: &str, a: Value, b: Value) -> Result<Value> {
        if let (Type::Pointer(of), "+" | "-") = (&a.of, sign) {
            let size = self.world.size(of).unwrap_or(1);
            if let Type::Pointer(_) = b.of {
                ensure!(sign == "-", "the sum of two addresses");
                let text = format!("({} - {}).toInt32", a.apart(), b.apart());
                let own = Value { acts: a.acts || b.acts, ..Value::one(text, INT) };
                return if size == 1 {
                    Ok(own)
                } else {
                    self.binary("/", own, Value::number(i64::from(size), INT))
                };
            }
            return self.advance(a, b, size, sign == "-");
        }
        if let (Type::Pointer(of), "+") = (&b.of, sign) {
            let size = self.world.size(of)?;
            return self.advance(b, a, size, false);
        }
        let is_shift = sign == "<<" || sign == ">>";
        let of = if is_shift { promoted(&a.of) } else { self.common(&a.of, &b.of)? };
        let (a, b) = (self.to(a, &of)?, self.to(b, &of)?);
        let compares = ["==", "!=", "<", "<=", ">", ">="].contains(&sign);
        if let (Some(a), Some(b)) = (a.constant, b.constant) {
            let own = |value: i64| Box::new(Expr::Number(value.unsigned_abs().to_string()));
            let with_sign =
                |value: i64| if value < 0 { Expr::Before("-".into(), own(value)) } else { *own(value) };
            let value = parse::value(
                &Expr::Binary(sign.into(), Box::new(with_sign(a)), Box::new(with_sign(b))),
                &|_| None,
            )?;
            return Ok(Value::number(value, if compares { INT } else { of }));
        }
        let mut acts = a.acts || b.acts;
        // Lean finds the type of a number by what is beside it, but not that of a shift by a number without one.
        let b = match b.constant {
            Some(_) if is_shift => Value::one(format!("({} : {})", b.text(), lean(&of)?), of.clone()),
            _ => b,
        };
        let text = match sign {
            "==" | "!=" => format!("{} {sign} {}", a.apart(), b.apart()),
            "<" | "<=" | ">" | ">=" => format!("decide ({} {sign} {})", a.apart(), b.apart()),
            "/" | "%" if b.constant.is_none() => {
                // C says nothing of a quotient by zero.
                acts = true;
                format!("{} {sign} (← notZero {})", a.apart(), b.apart())
            }
            "/" | "%" | "+" | "-" | "*" => format!("{} {sign} {}", a.apart(), b.apart()),
            _ => {
                let own = match sign {
                    "&" => "&&&",
                    "|" => "|||",
                    "^" => "^^^",
                    "<<" => "<<<",
                    ">>" => ">>>",
                    _ => bail!("`{sign}` is not read"),
                };
                format!("{} {own} {}", a.apart(), b.apart())
            }
        };
        Ok(if compares {
            Value { acts, ..Value::truth(text) }
        } else {
            Value { acts, ..Value::new(text, of) }
        })
    }

    /// An address that is so many values further, or before.
    fn advance(&self, at: Value, by: Value, size: u32, is_back: bool) -> Result<Value> {
        let sign = if is_back { -1 } else { 1 };
        if let Some(by) = by.constant {
            return Ok(Value { offset: at.offset + sign * by * i64::from(size), ..at });
        }
        let by = self.to(by, &UNSIGNED)?;
        let step = if size == 1 { by.apart() } else { format!("{} * {size}", by.apart()) };
        let text = match (at.text.is_empty(), is_back) {
            (true, false) if size == 1 => step,
            (true, false) => format!("({step})"),
            (true, true) => bail!("an address before the first one"),
            (false, false) => format!("{} + {step}", at.text),
            (false, true) => format!("{} - {step}", at.text),
        };
        Ok(Value { text, is_one: false, acts: at.acts || by.acts, constant: None, ..at })
    }

    /// Where an expression is that can be set.
    fn place(&mut self, expr: &Expr) -> Result<Place> {
        match expr {
            Expr::Paren(own) => self.place(own),
            Expr::Name(name) => Ok(match self.world.find(name) {
                Some(Symbol::Local(own, of)) => Place::Variable(own.clone(), of.clone()),
                Some(Symbol::Slot(at, of)) => {
                    let at =
                        Value { offset: i64::from(*at), path: name.clone(), ..Value::one("stack", UNSIGNED) };
                    Place::Memory(at, of.clone())
                }
                Some(Symbol::Global(at, of)) => {
                    let at = Value { offset: i64::from(*at), path: name.clone(), ..Value::one("", UNSIGNED) };
                    Place::Memory(at, of.clone())
                }
                _ => bail!("`{name}` is no variable"),
            }),
            Expr::Index(of, index) => {
                let at = self.value(of)?;
                let at = self.keep_before(at, index);
                let index = self.value(index)?;
                let Type::Pointer(of) = at.of.clone() else {
                    bail!("an index of something that is no array")
                };
                let size = self.world.size(&of)?;
                Ok(Place::Memory(self.advance(at, index, size, false)?, (*of).clone()))
            }
            Expr::Before(sign, own) if sign == "*" => {
                let at = self.value(own)?;
                let Type::Pointer(of) = at.of.clone() else { bail!("`*` of something that is no address") };
                Ok(Place::Memory(at, (*of).clone()))
            }
            Expr::Member(own, is_arrow, name) => {
                let (at, of) = if *is_arrow {
                    let at = self.value(own)?;
                    let Type::Pointer(of) = at.of.clone() else {
                        bail!("`->` of something that is no address")
                    };
                    (at, (*of).clone())
                } else {
                    let own = self.value(own)?;
                    let of = own.of.clone();
                    (own, of)
                };
                let field = self.world.field(&of, name)?.clone();
                let path = if at.path.is_empty() { name.clone() } else { format!("{}.{name}", at.path) };
                let at = Value { offset: at.offset + i64::from(field.at), path, ..at };
                Ok(match field.bits {
                    Some((first, count)) => Place::Bits(at, field.of, first, count),
                    None => Place::Memory(at, field.of),
                })
            }
            _ => bail!("this has no place"),
        }
    }

    /// What stands at a place: of an array and a record its address.
    fn load(&self, place: &Place) -> Result<Value> {
        Ok(match place {
            Place::Variable(name, of) => Value::one(name.clone(), of.clone()),
            Place::Memory(at, of) => match of {
                Type::Array(of, _) => Value { of: Type::Pointer(of.clone()), ..at.clone() },
                Type::Record(_) => Value { of: of.clone(), ..at.clone() },
                _ => {
                    let (bytes, is_signed) = number(of)?;
                    let name = format!("{}{}", if is_signed { "s" } else { "u" }, 8 * bytes);
                    Value::act(format!("{name} {}", at.apart()), promoted(of))
                }
            },
            Place::Bits(at, of, first, count) => {
                let own = self.load(&Place::Memory(at.clone(), of.clone()))?;
                let own = self.to(own, &UNSIGNED)?;
                let own = if *first == 0 {
                    own.apart()
                } else {
                    format!("({} >>> ({first} : UInt32))", own.apart())
                };
                let text = format!("({own} &&& {}).toInt32", (1u64 << count) - 1);
                Value { acts: true, ..Value::one(text, INT) }
            }
        })
    }

    /// Sets a place to a value.
    fn store(&mut self, place: &Place, value: Value) -> Result<()> {
        match place {
            Place::Variable(name, of) => {
                let value = self.to(value, of)?;
                self.push(format!("{name} := {}", value.text()));
            }
            Place::Memory(at, of @ Type::Record(_)) => {
                let size = self.world.size(of)?;
                ensure!(value.of == *of, "a record of another type");
                self.push(format!("copy {} {} {size}", at.apart(), value.apart()));
            }
            Place::Memory(at, of) => {
                let (bytes, _) = number(of)?;
                // Only its lowest bits are written.
                let value = if value.constant.is_some() { self.to(value, of)? } else { value };
                let value = self.to(value, &UNSIGNED)?;
                self.push(format!("put{} {} {}", 8 * bytes, at.apart(), value.apart()));
            }
            Place::Bits(at, of, first, count) => {
                let at = self.keep(at.clone());
                let own = self.load(&Place::Memory(at.clone(), of.clone()))?;
                let own = self.to(own, &UNSIGNED)?;
                let value = self.to(value, &UNSIGNED)?;
                let mask = (1u64 << count) - 1;
                let rest = 0xFFFF_FFFF ^ (mask << first);
                let bits = match value.constant {
                    Some(value) => ((value as u64 & mask) << first).to_string(),
                    None if *first == 0 => format!("({} &&& {mask})", value.apart()),
                    None => format!("(({} &&& {mask}) <<< ({first} : UInt32))", value.apart()),
                };
                let text = format!("({} &&& {rest}) ||| {bits}", own.apart());
                let own = Value { acts: true, ..Value::new(text, UNSIGNED) };
                self.store(&Place::Memory(at, of.clone()), own)?;
            }
        }
        Ok(())
    }

    /// A place whose address is worked out once.
    fn once(&mut self, place: Place) -> Place {
        match place {
            Place::Memory(at, of) if at.acts || !at.is_one => Place::Memory(self.keep(at), of),
            Place::Bits(at, of, first, count) if at.acts || !at.is_one => {
                Place::Bits(self.keep(at), of, first, count)
            }
            place => place,
        }
    }

    /// An assignment, and what it gives when somebody asks for that.
    fn assign(&mut self, expr: &Expr, is_asked: bool) -> Result<Option<Value>> {
        let Expr::Assign(sign, to, value) = expr else { bail!("no assignment") };
        let place = self.place(to)?;
        let place = match place {
            Place::Memory(at, of) => Place::Memory(self.keep_before(at, value), of),
            Place::Bits(at, of, first, count) => Place::Bits(self.keep_before(at, value), of, first, count),
            place => place,
        };
        let (place, value) = match sign.strip_suffix('=') {
            Some("") | None => (place, self.value(value)?),
            Some(sign) => {
                let place = self.once(place);
                let own = self.load(&place)?;
                let own = self.keep_before(own, value);
                let value = self.value(value)?;
                (place, self.binary(sign, own, value)?)
            }
        };
        if !is_asked {
            self.store(&place, value)?;
            return Ok(None);
        }
        let of = match &place {
            Place::Variable(name, of) => {
                let own = Value::one(name.clone(), of.clone());
                self.store(&place, value)?;
                return Ok(Some(own));
            }
            Place::Memory(_, of) => of.clone(),
            Place::Bits(..) => bail!("the value of some bits that are set"),
        };
        let value = self.to(value, &of)?;
        let value = self.keep(value);
        self.store(&place, value.clone())?;
        Ok(Some(value))
    }

    /// `++` and `--`. The value is that of before or of after, when somebody asks for it.
    fn step(&mut self, of: &Expr, is_up: bool, gives_before: Option<bool>) -> Result<Option<Value>> {
        let place = self.place(of)?;
        let place = self.once(place);
        let mut own = self.load(&place)?;
        if gives_before == Some(true) {
            own = self.keep(own);
        }
        let next = self.binary(if is_up { "+" } else { "-" }, own.clone(), Value::number(1, INT))?;
        let of = match &place {
            Place::Variable(_, of) | Place::Memory(_, of) => of.clone(),
            Place::Bits(..) => bail!("a step of some bits"),
        };
        let mut next = self.to(next, &of)?;
        if gives_before == Some(false) && !matches!(place, Place::Variable(..)) {
            next = self.keep(next);
        }
        self.store(&place, next.clone())?;
        Ok(match (gives_before, place) {
            (None, _) => None,
            (Some(true), _) => Some(own),
            (Some(false), Place::Variable(name, of)) => Some(Value::one(name, of)),
            (Some(false), _) => Some(next),
        })
    }

    /// A call. One of C's own library that never comes back has the text `throw`, and one that does nothing here has none.
    fn call(&mut self, expr: &Expr) -> Result<Value> {
        let Expr::Call(called, arguments) = expr else { bail!("no call") };
        let Expr::Name(name) = &**called else { bail!("a call of something without a name") };
        let Some(Symbol::Function(signature)) = self.world.find(name).cloned() else {
            bail!("`{name}` is no function")
        };
        // The text that a decoder gives with an error is nobody's here.
        if ["va_start", "va_end", "vsnprintf", "free"].contains(&&**name) {
            return Ok(Value::new("", Type::Void));
        }
        let mut given = Vec::new();
        for (at, own) in arguments.iter().enumerate() {
            let Some(of) = signature.parameters.get(at) else {
                ensure!(signature.has_dots || name == "vpx_internal_error", "`{name}` has fewer parameters");
                break;
            };
            let own = self.value(own)?;
            let mut own = self.to(own, of)?;
            for next in &arguments[at + 1..] {
                own = self.keep_before(own, next);
            }
            given.push(own);
        }
        ensure!(given.len() == signature.parameters.len(), "`{name}` has more parameters");
        let texts: Vec<String> = given.iter().map(Value::apart).collect();
        let own = match &**name {
            "assert" => {
                return match given[0].constant {
                    Some(0) => {
                        self.push("throw .notMeant");
                        Ok(Value::new("throw", Type::Void))
                    }
                    Some(_) => Ok(Value::new("", Type::Void)),
                    None => Ok(Value::act(format!("holds ({} != 0)", texts[0]), Type::Void)),
                };
            }
            "longjmp" => {
                self.push("throw .jump");
                return Ok(Value::new("throw", Type::Void));
            }
            "memset" => format!("fill {}", texts.join(" ")),
            "memcpy" => format!("copy {}", texts.join(" ")),
            "malloc" => format!("alloc {}", texts[0]),
            "memalign" => format!("alloc {}", texts[1]),
            "calloc" => format!("alloc ({} * {})", texts[0], texts[1]),
            _ => {
                self.calls.insert(name.clone());
                let mut text = format!("{name}{STACK}{name}{STACK}");
                if let of @ Type::Record(_) = &signature.result {
                    // The caller has a place for what comes back.
                    let at = self.slot(of)?;
                    let at = Value { offset: i64::from(at), ..Value::one("stack", UNSIGNED) };
                    self.push(format!("{text} {} {}", at.apart(), texts.join(" ")));
                    return Ok(Value { of: of.clone(), ..at });
                }
                for own in texts {
                    text += &format!(" {own}");
                }
                text
            }
        };
        let of = if name == "memset" || name == "memcpy" { Type::Void } else { signature.result.clone() };
        Ok(Value::act(own, of))
    }
}

/// A test as the condition of an `if`.
fn condition(test: &Value) -> String {
    let text = test.text();
    match text.strip_prefix("decide (").and_then(|inside| inside.strip_suffix(')')) {
        // The parenthesis at the end is that of the beginning.
        Some(inside) if closes(inside) => inside.to_string(),
        _ => text,
    }
}

fn closes(text: &str) -> bool {
    let mut depth = 0;
    text.chars().all(|c| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth >= 0
    })
}

fn is_zero(value: &Initial) -> bool {
    match value {
        Initial::One(Expr::Number(text)) => text == "0",
        Initial::One(_) => false,
        Initial::All(all, _) => all.iter().all(is_zero),
    }
}

/// Whether a `continue` in it goes to the end of the loop around it.
fn continues(own: &Statement) -> bool {
    match own {
        Statement::Continue => true,
        Statement::Block(all) => all.iter().any(continues),
        Statement::If(_, yes, no) => continues(yes) || no.as_ref().is_some_and(|no| continues(no)),
        Statement::Switch(_, body) | Statement::Case(_, body) | Statement::Label(_, body) => continues(body),
        _ => false,
    }
}
