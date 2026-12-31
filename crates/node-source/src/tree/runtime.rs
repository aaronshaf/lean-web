//! The compiled library beside the Lean: it runs in a process of its own (`tests/library/runtime.c`), which is told what to do and asked what is there.

use std::collections::HashMap;
use std::io::{BufReader, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use anyhow::{Context, Result, bail};

/// A type of the table: what an argument, a field or an element is.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Void,
    /// How many bytes, and whether it has a sign.
    Whole(usize, bool),
    Single,
    Double,
    Structure(usize),
    Pointer(Box<Kind>),
    /// A function that others give.
    Given(usize),
    Array(usize, Box<Kind>),
}

impl Kind {
    fn read(text: &str) -> Result<Kind> {
        Ok(match text {
            "void" => Kind::Void,
            "Bool" => Kind::Whole(1, false),
            "UInt8" => Kind::Whole(1, false),
            "Int8" => Kind::Whole(1, true),
            "UInt16" => Kind::Whole(2, false),
            "Int16" => Kind::Whole(2, true),
            "UInt32" => Kind::Whole(4, false),
            "Int32" => Kind::Whole(4, true),
            "UInt64" => Kind::Whole(8, false),
            "Int64" => Kind::Whole(8, true),
            "Single" => Kind::Single,
            "Double" => Kind::Double,
            _ => match text.split_once(':') {
                Some(("p", of)) => Kind::Pointer(Box::new(Kind::read(of)?)),
                Some((n, of)) => {
                    Kind::Array(n.strip_prefix('a').context("an array")?.parse()?, Box::new(Kind::read(of)?))
                }
                None if text.starts_with('s') => Kind::Structure(text[1..].parse()?),
                None if text.starts_with('f') => Kind::Given(text[1..].parse()?),
                None => bail!("the type `{text}`"),
            },
        })
    }
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub place: String,
    /// What it gives and its parameters, when it can be called.
    pub types: Option<(Kind, Vec<Kind>)>,
}

#[derive(Clone, Debug)]
pub struct Structure {
    pub size: usize,
    pub is_union: bool,
    /// Each field with its place.
    pub fields: Vec<(usize, Kind)>,
}

/// What `tree-library` says of a library.
#[derive(Default)]
pub struct Table {
    pub functions: Vec<Function>,
    pub structures: Vec<Structure>,
    /// Whether a function of each type can be given.
    pub given: Vec<bool>,
    /// What each of these gives and its parameters.
    pub given_types: Vec<Option<(Kind, Vec<Kind>)>>,
    pub same: HashMap<usize, Vec<usize>>,
    pub outside: Vec<String>,
    /// The function that each pointer to one of the library's leads to.
    pub codes: Vec<Option<usize>>,
    /// The size of each variable that can be looked at, and whether it is a table that nothing changes.
    pub variables: Vec<Option<(usize, bool, String)>>,
    pub numbers: Vec<i128>,
    pub texts: Vec<Vec<u8>>,
}

pub fn bytes_of(hex: &str) -> Vec<u8> {
    (0..hex.len() / 2).filter_map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()).collect()
}

impl Table {
    pub fn read(path: &Path) -> Result<Table> {
        let mut t = Table::default();
        for line in
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?.lines()
        {
            let w: Vec<&str> = line.split(' ').collect();
            match w[0] {
                "function" => {
                    let types = if w[4] == "-" {
                        None
                    } else {
                        Some((
                            Kind::read(w[4])?,
                            w[5..]
                                .iter()
                                .filter(|k| !k.is_empty())
                                .map(|k| Kind::read(k))
                                .collect::<Result<_>>()?,
                        ))
                    };
                    t.functions.push(Function { name: w[3].to_string(), place: w[2].to_string(), types });
                }
                "structure" => {
                    let mut fields = Vec::new();
                    for f in w[5..].iter().filter(|f| !f.is_empty()) {
                        let (_, rest) = f.split_once('@').context("a field")?;
                        let (at, kind) = rest.split_once('=').context("a field")?;
                        fields.push((at.parse()?, Kind::read(kind)?));
                    }
                    t.structures.push(Structure { size: w[2].parse()?, is_union: w[4] == "union", fields });
                }
                "given" => {
                    t.given.push(w[2] == "yes");
                    let kinds: Option<Vec<Kind>> =
                        w[3..].iter().filter(|k| !k.is_empty()).map(|k| Kind::read(k).ok()).collect();
                    t.given_types
                        .push(kinds.filter(|k| !k.is_empty()).map(|k| (k[0].clone(), k[1..].to_vec())));
                }
                "same" => {
                    t.same.insert(w[1].parse()?, w[2..].iter().filter_map(|n| n.parse().ok()).collect());
                }
                "outside" => t.outside.push(w[2].to_string()),
                "code" => t.codes.push(w[2].parse().ok()),
                "variables" => t.variables = vec![None; w[1].parse()?],
                "variable" => {}
                "numbers" => t.numbers = w[1..].iter().filter_map(|n| n.parse().ok()).collect(),
                "text" => t.texts.push(bytes_of(w[1])),
                _ => {}
            }
        }
        // The sizes stand before the line that says how many there are.
        for line in std::fs::read_to_string(path)?.lines().filter(|l| l.starts_with("variable ")) {
            let w: Vec<&str> = line.splitn(5, ' ').collect();
            let i: usize = w[1].parse()?;
            t.variables[i] = Some((w[2].parse()?, w[3] == "table", w[4].to_string()));
        }
        Ok(t)
    }

    /// Which bytes of a type belong to some part of it, in every reading of its unions. The others are between the parts, and C leaves them open.
    pub fn cover(&self, k: &Kind) -> Vec<bool> {
        match k {
            Kind::Structure(i) => {
                let s = &self.structures[*i];
                let mut out = vec![s.is_union && !s.fields.is_empty(); s.size];
                for (at, f) in &s.fields {
                    let inner = self.cover(f);
                    for (j, o) in out.iter_mut().enumerate() {
                        let here = j.checked_sub(*at).and_then(|j| inner.get(j)).copied().unwrap_or(false);
                        if s.is_union {
                            *o &= here;
                        } else {
                            *o |= here;
                        }
                    }
                }
                out
            }
            Kind::Array(n, of) => self.cover(of).repeat(*n),
            k => vec![true; self.size(k)],
        }
    }

    pub fn size(&self, k: &Kind) -> usize {
        match k {
            Kind::Void => 1,
            Kind::Whole(n, _) => *n,
            Kind::Single => 4,
            Kind::Double | Kind::Pointer(_) | Kind::Given(_) => 8,
            Kind::Structure(i) => self.structures[*i].size,
            Kind::Array(n, of) => n * self.size(of),
        }
    }
}

/// A place: an object of the script by its number, or what a call gave; then how many bytes further, the pointer there and how many bytes further, and so on.
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub of: usize,
    /// What the call gave, and no object of the script.
    pub is_given: bool,
    pub steps: Vec<u32>,
    /// The pointer that is there, and not the place itself.
    pub is_loaded: bool,
    /// How many bytes stand there.
    pub size: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Number(i128),
    Bits(u64),
    Null,
    Given(usize),
    Own(usize),
    At(Place),
}

/// What a function that others give writes: at the place that is its argument `at`, at most so many bytes, or as many as another argument says.
#[derive(Clone, Debug, PartialEq)]
pub struct Written {
    pub at: usize,
    pub most: Most,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Most {
    Bytes(usize),
    Argument(usize),
}

/// What such a function does when it is called.
#[derive(Clone, Debug, PartialEq)]
pub struct Answer {
    pub gives: Value,
    pub writes: Vec<Written>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Bytes(Vec<u8>),
    Array(usize, usize),
    Structure(usize, usize),
    Pointers(usize),
    Set(Place, Value),
    Call(usize, Vec<Value>, Vec<Answer>),
}

impl Answer {
    fn text(&self) -> String {
        let mut out = self.gives.text();
        for w in &self.writes {
            let most = match w.most {
                Most::Bytes(n) => n.to_string(),
                Most::Argument(k) => format!("#{k}"),
            };
            out += &format!(",{}:{most}={}", w.at, hex(&w.bytes));
        }
        out
    }

    fn read(text: &str) -> Result<Answer> {
        let mut parts = text.split(',');
        let gives = Value::read(parts.next().unwrap_or(""))?;
        let mut writes = Vec::new();
        for w in parts {
            let (at, rest) = w.split_once(':').context("what is written")?;
            let (most, bytes) = rest.split_once('=').context("what is written")?;
            let most = match most.strip_prefix('#') {
                Some(k) => Most::Argument(k.parse()?),
                None => Most::Bytes(most.parse()?),
            };
            writes.push(Written { at: at.parse()?, most, bytes: bytes_of(bytes) });
        }
        Ok(Answer { gives, writes })
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

pub type Script = Vec<Op>;

impl Place {
    fn text(&self) -> String {
        let mut out = format!("{}{}+", if self.is_given { "r" } else { "o" }, self.of);
        out += &self.steps.iter().map(u32::to_string).collect::<Vec<_>>().join(">");
        if self.is_loaded { out + ">" } else { format!("{out}/{}", self.size) }
    }

    fn read(text: &str) -> Result<Place> {
        let (base, rest) = text.split_once('+').context("a place")?;
        let (rest, size) = rest.split_once('/').unwrap_or((rest, "0"));
        let is_loaded = rest.ends_with('>');
        let steps = rest.trim_end_matches('>').split('>').map(|n| Ok(n.parse()?)).collect::<Result<_>>()?;
        Ok(Place {
            of: base[1..].parse()?,
            is_given: base.starts_with('r'),
            steps,
            is_loaded,
            size: size.parse()?,
        })
    }
}

impl Value {
    pub fn text(&self) -> String {
        match self {
            Value::Number(n) => format!("n{n}"),
            Value::Bits(n) => format!("b{n}"),
            Value::Null => "0".to_string(),
            Value::Given(i) => format!("g{i}"),
            Value::Own(i) => format!("c{i}"),
            Value::At(p) => p.text(),
        }
    }

    fn read(text: &str) -> Result<Value> {
        Ok(match text.as_bytes().first() {
            Some(b'0') => Value::Null,
            Some(b'n') => Value::Number(text[1..].parse()?),
            Some(b'b') => Value::Bits(text[1..].parse()?),
            Some(b'g') => Value::Given(text[1..].parse()?),
            Some(b'c') => Value::Own(text[1..].parse()?),
            _ => Value::At(Place::read(text)?),
        })
    }
}

impl Op {
    pub fn text(&self) -> String {
        let list = |all: &[Value]| all.iter().map(|v| format!(" {}", v.text())).collect::<String>();
        match self {
            Op::Bytes(b) => format!("bytes {}", hex(b)),
            Op::Array(size, n) => format!("array {size} {n}"),
            Op::Structure(k, n) => format!("structure {k} {n}"),
            Op::Pointers(n) => format!("pointers {n}"),
            Op::Set(p, v) => format!("set {} {}", p.text(), v.text()),
            Op::Call(f, args, answers) => format!(
                "call {f}{} :{}",
                list(args),
                answers.iter().map(|a| format!(" {}", a.text())).collect::<String>()
            ),
        }
    }

    pub fn read(line: &str) -> Result<Op> {
        let w: Vec<&str> = line.split(' ').collect();
        Ok(match w[0] {
            "bytes" => Op::Bytes(bytes_of(w.get(1).unwrap_or(&""))),
            "array" => Op::Array(w[1].parse()?, w[2].parse()?),
            "structure" => Op::Structure(w[1].parse()?, w[2].parse()?),
            "pointers" => Op::Pointers(w[1].parse()?),
            "set" => Op::Set(Place::read(w[1])?, Value::read(w[2])?),
            "call" => {
                let at = w.iter().position(|x| *x == ":").context("the answers of a call")?;
                let args = w[2..at].iter().map(|v| Value::read(v)).collect::<Result<_>>()?;
                Op::Call(
                    w[1].parse()?,
                    args,
                    w[at + 1..]
                        .iter()
                        .filter(|a| !a.is_empty())
                        .map(|a| Answer::read(a))
                        .collect::<Result<_>>()?,
                )
            }
            _ => bail!("the line `{line}` of a script"),
        })
    }

    /// Whether it has a number in the list of objects: each object, and each call for what it gives.
    pub fn is_counted(&self) -> bool {
        !matches!(self, Op::Set(..))
    }
}

/// What a call did in C.
#[derive(Default, Debug)]
pub struct Done {
    /// Why it has no meaning.
    pub why: Option<String>,
    pub gives: u64,
    /// Which functions of others it called: the function, and what it was given.
    pub asked: Vec<Vec<u64>>,
    /// The places of the program that nobody had reached before.
    pub fresh: Vec<u32>,
    /// The numbers that it compared, with their size.
    pub numbers: Vec<(u64, u64, u32)>,
    pub texts: Vec<(Vec<u8>, Vec<u8>)>,
}

/// An object in the memory of the script: where it is, how large, and whether it is still there.
#[derive(Clone, Copy, Debug)]
pub struct Room {
    pub at: u64,
    pub size: u64,
    pub is_alive: bool,
}

pub const REGION: u64 = 0x1000_0000_0000;

pub struct Runtime {
    child: Child,
    to: ChildStdin,
    from: BufReader<ChildStdout>,
    memory: std::fs::File,
    buffer: Vec<u8>,
    pub guards: u32,
    shadow: u64,
    /// Where each guarded place is, and whether a function begins there.
    pub places: Vec<(u64, bool)>,
    /// Those that only stop the program, because what comes next has no meaning.
    pub traps: Vec<bool>,
    pub calls: Vec<u64>,
    pub given: Vec<u64>,
    pub variables: Vec<u64>,
    /// All objects, and where each one of the script is.
    pub rooms: Vec<Room>,
    pub objects: Vec<u64>,
    used: u64,
}

impl Runtime {
    pub fn start(program: &Path, table: &Table) -> Result<Runtime> {
        let mut child = Command::new(program)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let memory = std::fs::File::open(format!("/proc/{}/mem", child.id()))?;
        let (to, from) = (
            child.stdin.take().context("a pipe")?,
            BufReader::with_capacity(1 << 20, child.stdout.take().context("a pipe")?),
        );
        let mut r = Runtime {
            child,
            to,
            from,
            memory,
            buffer: vec![],
            guards: 0,
            shadow: 0,
            places: vec![],
            traps: vec![],
            calls: vec![],
            given: vec![],
            variables: vec![],
            rooms: vec![],
            objects: vec![],
            used: 0,
        };
        let others = table.given.len() + table.outside.len();
        for n in [table.functions.len(), others, table.variables.len()] {
            r.put32(n as u32);
        }
        for v in &table.variables {
            r.put32(v.as_ref().map_or(0, |v| v.0 as u32));
        }
        r.flush()?;
        r.guards = r.get32()?;
        r.get64()?;
        r.shadow = r.get64()?;
        for _ in 0..r.guards {
            let at = r.get64()?;
            let how = r.get64()?;
            r.places.push((at, how & 1 == 1));
        }
        for _ in 0..table.functions.len() {
            let a = r.get64()?;
            r.calls.push(a);
        }
        for _ in 0..others {
            let a = r.get64()?;
            r.given.push(a);
        }
        for _ in 0..table.variables.len() {
            let a = r.get64()?;
            r.variables.push(a);
        }
        // `lea`, mostly `add`, `call`, and then `ud1`.
        r.traps = r
            .places
            .iter()
            .map(|(at, _)| {
                r.read(*at, 24).is_some_and(|b| {
                    [12, 16, 19].iter().any(|k| b[k - 5] == 0xE8 && b[*k..k + 3] == [0x67, 0x0F, 0xB9])
                })
            })
            .collect();
        Ok(r)
    }

    fn put32(&mut self, v: u32) {
        self.buffer.extend(v.to_le_bytes());
    }
    fn put64(&mut self, v: u64) {
        self.buffer.extend(v.to_le_bytes());
    }
    fn flush(&mut self) -> Result<()> {
        self.to.write_all(&self.buffer)?;
        self.to.flush()?;
        self.buffer.clear();
        Ok(())
    }
    fn get32(&mut self) -> Result<u32> {
        let mut b = [0; 4];
        self.from.read_exact(&mut b)?;
        Ok(u32::from_le_bytes(b))
    }
    fn get64(&mut self) -> Result<u64> {
        let mut b = [0; 8];
        self.from.read_exact(&mut b)?;
        Ok(u64::from_le_bytes(b))
    }

    /// Whether a number could be the place of something in the program. A script has none of these, since the two sides have their objects at other places.
    pub fn is_address(&self, n: u64) -> bool {
        let own = self.calls.iter().chain(&self.given).chain(&self.variables).copied().filter(|a| *a != 0);
        let (first, last) = (own.clone().min().unwrap_or(0), own.max().unwrap_or(0));
        (REGION..REGION + (1 << 32)).contains(&n)
            || (0x7000_0000_0000..0x8000_0000_0000).contains(&n)
            || (first.saturating_sub(1 << 16)..last + (1 << 20)).contains(&n)
    }

    /// Where the program begins in its memory.
    pub fn base(&self) -> Result<u64> {
        // An executable that isn't moved says its addresses as they are.
        let mut kind = [0; 2];
        std::fs::File::open(format!("/proc/{}/exe", self.child.id()))?.read_exact_at(&mut kind, 16)?;
        if kind == [2, 0] {
            return Ok(0);
        }
        let maps = std::fs::read_to_string(format!("/proc/{}/maps", self.child.id()))?;
        let line = maps.lines().find(|l| l.contains("c-calls")).context("the program's memory")?;
        Ok(u64::from_str_radix(line.split('-').next().unwrap_or(""), 16)?)
    }

    /// A new script begins.
    pub fn reset(&mut self) {
        self.put32(0);
        self.rooms.clear();
        self.objects.clear();
        self.used = 0;
    }

    /// Forgets which places were reached.
    pub fn forget(&mut self) {
        self.put32(7);
    }

    fn value(&mut self, v: &Value) {
        match v {
            Value::Number(n) => {
                self.put32(0);
                self.put64(*n as u64);
            }
            Value::Bits(n) => {
                self.put32(0);
                self.put64(*n);
            }
            Value::Null => {
                self.put32(0);
                self.put64(0);
            }
            Value::Given(i) => {
                self.put32(2);
                self.put64(*i as u64);
            }
            Value::Own(i) => {
                self.put32(3);
                self.put64(*i as u64);
            }
            Value::At(p) => {
                self.put32(4);
                self.put64(self.objects.get(p.of).copied().unwrap_or(0));
                self.put32(p.steps.len() as u32);
                for s in &p.steps {
                    self.put32(*s);
                }
                self.put32(u32::from(p.is_loaded));
            }
        }
    }

    fn room(&mut self, n: usize) {
        let at = (self.used + 4096 + 15) & !15;
        self.used = at + n as u64;
        self.rooms.push(Room { at: REGION + at, size: n as u64, is_alive: true });
        self.objects.push(REGION + at);
    }

    /// Does one step of a script. A call says what it did.
    pub fn step(&mut self, op: &Op, table: &Table) -> Result<Option<Done>> {
        match op {
            Op::Bytes(b) => {
                self.put32(1);
                self.put64(b.len() as u64);
                self.buffer.extend(b);
                self.room(b.len());
            }
            Op::Array(size, n) => {
                let n = size * n;
                self.put32(1);
                self.put64(n as u64);
                self.buffer.extend(std::iter::repeat_n(0, n));
                self.room(n);
            }
            Op::Structure(k, n) => {
                let n = table.structures[*k].size * n;
                self.put32(1);
                self.put64(n as u64);
                self.buffer.extend(std::iter::repeat_n(0, n));
                self.room(n);
            }
            Op::Pointers(n) => {
                self.put32(1);
                self.put64(8 * *n as u64);
                self.buffer.extend(std::iter::repeat_n(0, 8 * n));
                self.room(8 * n);
            }
            Op::Set(p, v) => {
                self.put32(2);
                self.value(&Value::At(p.clone()));
                self.put32(p.size as u32);
                self.value(v);
            }
            Op::Call(f, args, answers) => {
                self.put32(3);
                self.put32(*f as u32);
                self.put32(args.len() as u32);
                for a in args {
                    self.value(a);
                }
                self.put32(answers.len() as u32);
                for a in answers {
                    self.value(&a.gives);
                    self.put32(a.writes.len() as u32);
                    for w in &a.writes {
                        let (by, most) = match w.most {
                            Most::Bytes(n) => (0, n),
                            Most::Argument(k) => (1, k),
                        };
                        for n in [w.at as u32, by, most as u32, w.bytes.len() as u32] {
                            self.put32(n);
                        }
                        self.buffer.extend(&w.bytes);
                    }
                }
                self.flush()?;
                return Ok(Some(self.done()?));
            }
        }
        Ok(None)
    }

    fn done(&mut self) -> Result<Done> {
        let mut d = Done::default();
        if self.get32()? == 0 {
            let n = self.get32()?;
            let mut b = vec![0; n as usize];
            self.from.read_exact(&mut b)?;
            d.why = Some(String::from_utf8_lossy(&b).into_owned());
        }
        d.gives = self.get64()?;
        for _ in 0..self.get32()? {
            let n = self.get64()? as usize;
            let mut all = Vec::new();
            for k in 0..13 {
                let v = self.get64()?;
                if k <= n {
                    all.push(v);
                }
            }
            d.asked.push(all);
        }
        for _ in 0..self.get32()? {
            let g = self.get32()?;
            d.fresh.push(g);
        }
        for _ in 0..self.get32()? {
            let v = (self.get64()?, self.get64()?, self.get32()?);
            d.numbers.push(v);
        }
        for _ in 0..self.get32()? {
            let n = self.get32()? as usize;
            let (mut a, mut b) = (vec![0; 32], vec![0; 32]);
            self.from.read_exact(&mut a)?;
            self.from.read_exact(&mut b)?;
            a.truncate(n);
            b.truncate(n);
            d.texts.push((a, b));
        }
        self.rooms.clear();
        for _ in 0..self.get32()? {
            let (at, size, alive) = (self.get64()?, self.get64()?, self.get32()?);
            self.rooms.push(Room { at: REGION + at, size, is_alive: alive == 1 });
        }
        if let Some(last) = self.rooms.last() {
            self.used = last.at - REGION + last.size;
        }
        self.objects.push(d.gives);
        Ok(d)
    }

    /// The object that an address is in.
    pub fn room_of(&self, at: u64) -> Option<Room> {
        let i = self.rooms.partition_point(|r| r.at <= at);
        let r = *self.rooms.get(i.checked_sub(1)?)?;
        (at <= r.at + r.size).then_some(r)
    }

    pub fn read(&self, at: u64, n: usize) -> Option<Vec<u8>> {
        let mut b = vec![0; n];
        self.memory.read_exact_at(&mut b, at).ok()?;
        Some(b)
    }

    /// Which bytes of a place somebody has written: 2, or 1 when nobody has.
    pub fn written(&self, at: u64, n: usize) -> Option<Vec<u8>> {
        self.read(self.shadow + (at.checked_sub(REGION)?), n)
    }
}

impl Drop for Runtime {
    fn drop(&mut self) {
        self.child.kill().ok();
        self.child.wait().ok();
    }
}
