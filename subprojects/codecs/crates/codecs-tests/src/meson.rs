//! The tests that the files `meson.build` of a project define: `test( 'name', program, args: [ … ] )`, in lists, loops and directories. These files are
//! programs, so they are run, as far as test data has any of it; what is not known stops with its line.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Text(String),
    Number(String),
    Flag(bool),
    /// A file, by its path below the directory where everything begins.
    File(String),
    /// Something that the project has built.
    Program(String),
    List(Vec<Value>),
}

/// One `test( … )`.
#[derive(Clone, Debug, PartialEq)]
pub struct Test {
    pub name: String,
    pub program: String,
    /// What the program is told: `args`, without lists in lists.
    pub arguments: Vec<Value>,
}

/// The tests of `meson.build` in a directory and of those that it names, with these variables from the start.
pub fn tests(root: &Path, variables: &[(&str, Value)]) -> Result<Vec<Test>> {
    let variables = variables.iter().map(|(name, value)| (name.to_string(), value.clone())).collect();
    let mut run = Run { root, directory: String::new(), variables, tests: Vec::new() };
    run.file()?;
    Ok(run.tests)
}

#[derive(Clone, Debug, PartialEq)]
enum Sign {
    Text(String),
    Name(String),
    Number(String),
    Mark(char),
    /// `+=`
    Add,
}

/// The signs of a file, each with its line.
fn signs(source: &str) -> Result<Vec<(Sign, usize)>> {
    let mut all = Vec::new();
    for (at, line) in source.lines().enumerate() {
        let mut rest = line.trim_start();
        while let Some(first) = rest.chars().next() {
            let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let (sign, size) = match first {
                '#' => break,
                '\'' => {
                    let size =
                        rest[1..].find('\'').with_context(|| format!("line {}: an open text", at + 1))?;
                    (Sign::Text(rest[1..=size].to_string()), size + 2)
                }
                c if is_word(c) => {
                    let size = rest.find(|c| !is_word(c)).unwrap_or(rest.len());
                    let own = rest[..size].to_string();
                    (if c.is_ascii_digit() { Sign::Number(own) } else { Sign::Name(own) }, size)
                }
                '+' if rest.starts_with("+=") => (Sign::Add, 2),
                '[' | ']' | '(' | ')' | ',' | ':' | '=' | '+' | '.' => (Sign::Mark(first), 1),
                other => bail!("line {}: `{other}`", at + 1),
            };
            all.push((sign, at + 1));
            rest = rest[size..].trim_start();
        }
    }
    Ok(all)
}

struct Run<'a> {
    root: &'a Path,
    /// Where it is, below the first directory.
    directory: String,
    variables: BTreeMap<String, Value>,
    tests: Vec<Test>,
}

/// The signs of one file, and where it is read.
struct Reader {
    signs: Vec<(Sign, usize)>,
    at: usize,
}

impl Reader {
    fn is_mark(&self, mark: char) -> bool {
        matches!(self.signs.get(self.at), Some((Sign::Mark(own), _)) if *own == mark)
    }

    fn is_name(&self, name: &str) -> bool {
        matches!(self.signs.get(self.at), Some((Sign::Name(own), _)) if own == name)
    }

    /// Go over this mark, if it is there.
    fn passes(&mut self, mark: char) -> bool {
        let is_there = self.is_mark(mark);
        self.at += usize::from(is_there);
        is_there
    }

    fn passes_name(&mut self, name: &str) -> bool {
        let is_there = self.is_name(name);
        self.at += usize::from(is_there);
        is_there
    }

    fn mark(&mut self, mark: char) -> Result<()> {
        ensure!(self.passes(mark), "no `{mark}`");
        Ok(())
    }

    fn name(&mut self) -> Result<String> {
        let Some((Sign::Name(name), _)) = self.signs.get(self.at) else { bail!("no name") };
        self.at += 1;
        Ok(name.clone())
    }
}

/// What ends a block.
const ENDS: [&str; 3] = ["endif", "endforeach", "else"];

impl Run<'_> {
    fn path(&self, name: &str) -> String {
        if self.directory.is_empty() { name.to_string() } else { format!("{}/{name}", self.directory) }
    }

    /// Run the file of the directory where it is.
    fn file(&mut self) -> Result<()> {
        let name = self.path("meson.build");
        let source =
            std::fs::read_to_string(self.root.join(&name)).with_context(|| format!("reading {name}"))?;
        let mut own = Reader { signs: signs(&source).with_context(|| name.clone())?, at: 0 };
        let ended = self.block(&mut own, true).and_then(|()| {
            ensure!(own.at == own.signs.len(), "nothing ends here");
            Ok(())
        });
        let line = own.signs.get(own.at).map_or(0, |(_, line)| *line);
        ended.with_context(|| format!("{name}, line {line}"))
    }

    /// Statements up to what ends them. Those of a case that does not hold are only read.
    fn block(&mut self, own: &mut Reader, is_done: bool) -> Result<()> {
        while own.at < own.signs.len() && !ENDS.iter().any(|end| own.is_name(end)) {
            self.statement(own, is_done)?;
        }
        Ok(())
    }

    fn statement(&mut self, own: &mut Reader, is_done: bool) -> Result<()> {
        if own.passes_name("if") {
            let holds = self.expression(own, is_done)? == Value::Flag(true);
            self.block(own, is_done && holds)?;
            if own.passes_name("else") {
                self.block(own, is_done && !holds)?;
            }
            ensure!(own.passes_name("endif"), "no `endif`");
            return Ok(());
        }
        if own.passes_name("foreach") {
            let name = own.name()?;
            own.mark(':')?;
            let all = self.expression(own, is_done)?;
            let start = own.at;
            // Once to find its end.
            self.block(own, false)?;
            let end = own.at;
            if is_done {
                let Value::List(all) = all else { bail!("a loop over something else than a list") };
                for one in all {
                    self.variables.insert(name.clone(), one);
                    own.at = start;
                    self.block(own, true)?;
                }
                own.at = end;
            }
            ensure!(own.passes_name("endforeach"), "no `endforeach`");
            return Ok(());
        }
        if let (Some((Sign::Name(name), _)), Some((mark @ (Sign::Mark('=') | Sign::Add), _))) =
            (own.signs.get(own.at).cloned(), own.signs.get(own.at + 1).cloned())
        {
            own.at += 2;
            let value = self.expression(own, is_done)?;
            if is_done {
                let value = match self.variables.get(&name) {
                    Some(before) if mark == Sign::Add => sum(before.clone(), value)?,
                    _ => value,
                };
                self.variables.insert(name, value);
            }
            return Ok(());
        }
        self.expression(own, is_done)?;
        Ok(())
    }

    fn expression(&mut self, own: &mut Reader, is_done: bool) -> Result<Value> {
        let mut all = self.negated(own, is_done)?;
        while own.passes_name("and") {
            let next = self.negated(own, is_done)?;
            all = Value::Flag(all == Value::Flag(true) && next == Value::Flag(true));
        }
        Ok(all)
    }

    fn negated(&mut self, own: &mut Reader, is_done: bool) -> Result<Value> {
        if own.passes_name("not") {
            return Ok(Value::Flag(self.negated(own, is_done)? != Value::Flag(true)));
        }
        let mut all = self.item(own, is_done)?;
        while own.passes('+') {
            let next = self.item(own, is_done)?;
            if is_done {
                all = sum(all, next)?;
            }
        }
        Ok(all)
    }

    fn item(&mut self, own: &mut Reader, is_done: bool) -> Result<Value> {
        let sign = own.signs.get(own.at).context("nothing more")?.0.clone();
        own.at += 1;
        let mut value = match sign {
            Sign::Text(text) => Value::Text(text),
            Sign::Number(number) => Value::Number(number),
            Sign::Mark('[') => Value::List(self.arguments(own, ']', is_done)?.0),
            Sign::Name(name) if own.passes('(') => {
                let (plain, named) = self.arguments(own, ')', is_done)?;
                if is_done { self.call(&name, plain, named)? } else { Value::Flag(false) }
            }
            Sign::Name(name) if is_done => {
                self.variables.get(&name).cloned().with_context(|| format!("nothing is called {name}"))?
            }
            Sign::Name(_) => Value::Flag(false),
            other => bail!("{other:?} where something begins"),
        };
        loop {
            if own.passes('[') {
                let at = self.expression(own, is_done)?;
                own.mark(']')?;
                if is_done {
                    let (Value::List(all), Value::Number(at)) = (&value, &at) else {
                        bail!("an index of no list")
                    };
                    value = all.get(at.parse::<usize>()?).with_context(|| format!("no item {at}"))?.clone();
                }
            } else if own.passes('.') {
                let name = own.name()?;
                own.mark('(')?;
                let (plain, _) = self.arguments(own, ')', is_done)?;
                if is_done {
                    let (Value::List(all), "contains", [one]) = (&value, &*name, &plain[..]) else {
                        bail!("`.{name}`")
                    };
                    value = Value::Flag(all.contains(one));
                }
            } else {
                return Ok(value);
            }
        }
    }

    /// The items of a list or a call, up to the mark that ends it, and those with names.
    fn arguments(
        &mut self,
        own: &mut Reader,
        end: char,
        is_done: bool,
    ) -> Result<(Vec<Value>, BTreeMap<String, Value>)> {
        let (mut plain, mut named) = (Vec::new(), BTreeMap::new());
        while !own.passes(end) {
            match (own.signs.get(own.at).cloned(), own.signs.get(own.at + 1)) {
                (Some((Sign::Name(name), _)), Some((Sign::Mark(':'), _))) => {
                    own.at += 2;
                    named.insert(name, self.expression(own, is_done)?);
                }
                _ => plain.push(self.expression(own, is_done)?),
            }
            if !own.passes(',') {
                own.mark(end)?;
                break;
            }
        }
        Ok((plain, named))
    }

    fn call(&mut self, name: &str, plain: Vec<Value>, mut named: BTreeMap<String, Value>) -> Result<Value> {
        match (name, &plain[..]) {
            ("subdir", [Value::Text(name)]) => {
                let inside = self.path(name);
                let before = std::mem::replace(&mut self.directory, inside);
                self.file()?;
                self.directory = before;
                Ok(Value::Flag(true))
            }
            ("files", [Value::Text(name)]) => Ok(Value::File(self.path(name))),
            ("is_variable", [Value::Text(name)]) => Ok(Value::Flag(self.variables.contains_key(name))),
            ("get_option", [Value::Text(name)]) => {
                let own = self.variables.get(name);
                own.cloned().with_context(|| format!("nobody has chosen the option {name}"))
            }
            ("add_test_setup", _) => Ok(Value::Flag(true)),
            ("test", [Value::Text(name), Value::Program(program)]) => {
                let mut arguments = Vec::new();
                flat(named.remove("args").context("a test without `args`")?, &mut arguments);
                self.tests.push(Test { name: name.clone(), program: program.clone(), arguments });
                Ok(Value::Flag(true))
            }
            _ => bail!("`{name}` with {plain:?}"),
        }
    }
}

fn sum(a: Value, b: Value) -> Result<Value> {
    Ok(match (a, b) {
        (Value::Text(a), Value::Text(b)) => Value::Text(a + &b),
        (Value::List(mut a), Value::List(b)) => {
            a.extend(b);
            Value::List(a)
        }
        (a, b) => bail!("the sum of {a:?} and {b:?}"),
    })
}

fn flat(value: Value, all: &mut Vec<Value>) {
    match value {
        Value::List(own) => own.into_iter().for_each(|one| flat(one, all)),
        other => all.push(other),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR19: every test of these files is found, from lists, loops and directories, and what is not known is refused with its line.
    #[test]
    fn files_of_meson_give_their_tests() {
        let root = std::env::temp_dir().join(format!("meson-{}", std::process::id()));
        std::fs::create_dir_all(root.join("a")).unwrap();
        let write = |name: &str, text: &str| std::fs::write(root.join(name), text).unwrap();
        write(
            "meson.build",
            "# a remark\nadd_test_setup('x',\n  timeout_multiplier: 3)\nquiet = ['-q', '--n', '1']\nall = []\n\
             if get_option('fast') and not is_variable('nothing')\n  subdir('a')\nendif\n\
             foreach own : all\n  test(own[0], player, suite: ['s'], args: quiet + ['-i', own[1]])\n\
             \x20 if get_option('slow')\n    test(own[0], other, args: [unknown])\n  else\n    count = 'c' + own[0]\n  endif\nendforeach\n\
             test(count, player, args: [])\n",
        );
        write("a/meson.build", "all += [\n  ['one', files('1.bin')],\n  ['two', files('2.bin')],\n]\n");
        let variables = [
            ("fast", Value::Flag(true)),
            ("slow", Value::Flag(false)),
            ("player", Value::Program("player".into())),
        ];
        let found = tests(&root, &variables).unwrap();
        let shown: Vec<String> =
            found.iter().map(|own| format!("{} {:?}", own.name, own.arguments)).collect();
        assert_eq!(
            shown,
            [
                r#"one [Text("-q"), Text("--n"), Text("1"), Text("-i"), File("a/1.bin")]"#,
                r#"two [Text("-q"), Text("--n"), Text("1"), Text("-i"), File("a/2.bin")]"#,
                "ctwo []",
            ]
        );
        write("a/meson.build", "all += [\n  ['one', library('1.bin')],\n]\n");
        let error = format!("{:#}", tests(&root, &variables).unwrap_err());
        assert!(error.contains("a/meson.build, line 2: `library` with"), "{error}");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
