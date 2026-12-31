//! The command line as data: one table of commands (in `main.rs`) from which parsing, `--help`
//! and the tests are derived, so no command can exist without saying which requirement it serves
//! (spec 003 FR6).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::repo::Repo;
use crate::{own_comparisons, own_suites};

/// A requirement of a spec: `Req(3, 6)` is spec 003 FR6.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Req(pub u16, pub u16);

impl std::fmt::Display for Req {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "spec {:03} FR{}", self.0, self.1)
    }
}

/// How a command ended when it could do its work. A command that could not do all of it returns
/// an error instead: it never reports success (spec 002 FR13).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    /// It ran and found something wrong; what is wrong has been printed.
    Fail,
}

impl Verdict {
    pub fn pass_if(ok: bool) -> Verdict {
        if ok { Verdict::Pass } else { Verdict::Fail }
    }
}

/// One option or argument a command takes.
#[derive(Clone, Copy, Debug)]
pub enum Arg {
    /// `--name`
    Flag { name: &'static str, help: &'static str },
    /// `--name <value>` or `--name=<value>`
    Value { name: &'static str, value: &'static str, help: &'static str },
    /// `--name <value> …`: all that stands behind it, up to the next option.
    Values { name: &'static str, value: &'static str, help: &'static str },
    /// Arguments that are not options.
    Positional {
        name: &'static str,
        help: &'static str,
        min: usize,
        max: usize,
        /// What the first of them can be; anything when empty.
        one_of: &'static [&'static str],
    },
}

/// One command of `cargo xtask`.
pub struct Command {
    pub name: &'static str,
    pub summary: &'static str,
    /// The requirements it serves; `--help` names them.
    pub serves: &'static [Req],
    pub args: &'static [Arg],
    pub run: fn(&Repo, &Args) -> anyhow::Result<Verdict>,
}

/// A parsed command line. Asking for an option the command does not declare is a bug in the
/// command, and panics.
#[derive(Debug, Default)]
pub struct Args {
    options: BTreeMap<&'static str, Vec<String>>,
    declared: Vec<&'static str>,
    pub positional: Vec<String>,
}

impl Args {
    pub fn flag(&self, name: &str) -> bool {
        self.check_declared(name);
        self.options.contains_key(name)
    }

    pub fn value(&self, name: &str) -> Option<&str> {
        self.check_declared(name);
        self.options.get(name).and_then(|v| v.last()).map(String::as_str)
    }

    /// Every value of an option that can be there more than once.
    pub fn values(&self, name: &str) -> &[String] {
        self.check_declared(name);
        self.options.get(name).map_or(&[], Vec::as_slice)
    }

    fn check_declared(&self, name: &str) {
        assert!(self.declared.contains(&name), "option --{name} is not declared in the command table");
    }
}

/// What the arguments of `cargo xtask` ask for.
pub enum Request<'a> {
    Help,
    HelpFor(&'a Command),
    Run(&'a Command, Args),
}

/// Parse the arguments after `cargo xtask`. An unknown command, option or argument is an error.
pub fn parse<'a>(commands: &'a [Command], argv: &[String]) -> Result<Request<'a>, String> {
    let is_help = |a: &String| a == "--help" || a == "-h";
    let Some(first) = argv.first() else { return Ok(Request::Help) };
    if is_help(first) {
        return Ok(Request::Help);
    }
    let find = |name: &str| {
        commands
            .iter()
            .find(|c| c.name == name)
            .ok_or_else(|| format!("unknown command `{name}`; `cargo xtask --help` lists the commands"))
    };
    if first == "help" {
        return match argv.get(1) {
            Some(name) => find(name).map(Request::HelpFor),
            None => Ok(Request::Help),
        };
    }
    let command = find(first)?;
    let rest = &argv[1..];
    if rest.iter().any(is_help) {
        return Ok(Request::HelpFor(command));
    }
    let args = parse_args(command, rest)
        .map_err(|e| format!("{e}; `cargo xtask {} --help` explains the command", command.name))?;
    Ok(Request::Run(command, args))
}

fn parse_args(command: &Command, argv: &[String]) -> Result<Args, String> {
    let mut args = Args::default();
    let mut positional = (0, 0, &[][..]);
    for arg in command.args {
        match arg {
            Arg::Flag { name, .. } | Arg::Value { name, .. } | Arg::Values { name, .. } => {
                args.declared.push(name)
            }
            Arg::Positional { min, max, one_of, .. } => positional = (*min, *max, one_of),
        }
    }
    let mut it = argv.iter().peekable();
    while let Some(a) = it.next() {
        let Some(option) = a.strip_prefix("--") else {
            args.positional.push(a.clone());
            continue;
        };
        let (name, inline) = match option.split_once('=') {
            Some((name, value)) => (name, Some(value.to_string())),
            None => (option, None),
        };
        let declared = command.args.iter().find(|arg| match arg {
            Arg::Flag { name: n, .. } | Arg::Value { name: n, .. } | Arg::Values { name: n, .. } => {
                *n == name
            }
            Arg::Positional { .. } => false,
        });
        match declared {
            Some(Arg::Flag { name, .. }) => {
                if inline.is_some() {
                    return Err(format!("--{name} takes no value"));
                }
                args.options.entry(name).or_default();
            }
            Some(Arg::Value { name, value, .. }) => {
                let v = inline
                    .or_else(|| it.next().cloned())
                    .ok_or_else(|| format!("--{name} needs a value: --{name} <{value}>"))?;
                args.options.entry(name).or_default().push(v);
            }
            Some(Arg::Values { name, value, .. }) => {
                let all = args.options.entry(name).or_default();
                all.extend(inline);
                while let Some(next) = it.next_if(|next| !next.starts_with("--")) {
                    all.push(next.clone());
                }
                if all.is_empty() {
                    return Err(format!("--{name} needs a value: --{name} <{value}> …"));
                }
            }
            _ => return Err(format!("unknown option --{name}")),
        }
    }
    let n = args.positional.len();
    if n < positional.0 {
        return Err("missing argument".to_string());
    }
    if n > positional.1 {
        return Err(format!("unexpected argument `{}`", args.positional[positional.1]));
    }
    if let Some(first) = args.positional.first()
        && !positional.2.is_empty()
        && !positional.2.contains(&first.as_str())
        // What crates have is in no list here: they say which suites and comparisons there are.
        && !match command.name {
            "conformance" => own_suites::is_name(first),
            "differential" => own_comparisons::is_name(first),
            _ => false,
        }
    {
        return Err(format!("`{first}` is not one of {}", positional.2.join(", ")));
    }
    Ok(args)
}

/// The text of `cargo xtask --help`.
pub fn help(commands: &[Command]) -> String {
    let mut out =
        String::from("cargo xtask <command>: the one command line of lean-web (spec 003 FR6)\n\nCommands:\n");
    let width = commands.iter().map(|c| c.name.len()).max().unwrap_or(0);
    for c in commands {
        let _ = writeln!(out, "  {:width$}  {}", c.name, c.summary);
    }
    out.push_str("\n`cargo xtask <command> --help` says what each takes and which requirements it serves.\n");
    out.push_str("Exit status: 0 passed, 1 found something wrong, 2 could not run.\n");
    out
}

/// The text of `cargo xtask <command> --help`.
pub fn help_for(command: &Command) -> String {
    let mut usage = format!("cargo xtask {}", command.name);
    let mut lines: Vec<(String, &str)> = Vec::new();
    for arg in command.args {
        let (left, help) = match arg {
            Arg::Flag { name, help } => (format!("--{name}"), *help),
            Arg::Value { name, value, help } => (format!("--{name} <{value}>"), *help),
            Arg::Values { name, value, help } => (format!("--{name} <{value}>..."), *help),
            Arg::Positional { name, help, min, max, .. } => {
                let one = if *max > 1 { format!("<{name}>...") } else { format!("<{name}>") };
                (if *min == 0 { format!("[{one}]") } else { one }, *help)
            }
        };
        let optional = !matches!(arg, Arg::Positional { .. });
        let _ = if optional { write!(usage, " [{left}]") } else { write!(usage, " {left}") };
        lines.push((left, help));
    }
    let mut out = format!("{usage}\n\n{}\n", command.summary);
    if !lines.is_empty() {
        out.push('\n');
        let width = lines.iter().map(|(left, _)| left.len()).max().unwrap_or(0);
        for (left, help) in lines {
            let _ = writeln!(out, "  {left:width$}  {help}");
        }
    }
    let serves: Vec<String> = command.serves.iter().map(Req::to_string).collect();
    let _ = write!(out, "\nServes {}.\n", serves.join(", "));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const COMMANDS: &[Command] = &[Command {
        name: "demo",
        summary: "A command for these tests.",
        serves: &[Req(3, 6)],
        args: &[
            Arg::Flag { name: "check", help: "only check" },
            Arg::Value { name: "base", value: "rev", help: "compare with <rev>" },
            Arg::Positional {
                name: "slice",
                help: "what to run",
                min: 0,
                max: 1,
                one_of: &["language/statements", "a"],
            },
        ],
        run: |_, _| Ok(Verdict::Pass),
    }];

    fn args(line: &str) -> Result<Args, String> {
        let argv: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        match parse(COMMANDS, &argv)? {
            Request::Run(_, args) => Ok(args),
            _ => Err("help".to_string()),
        }
    }

    /// spec 003 FR6: options, values and arguments are read as the table declares them.
    #[test]
    fn options_are_read_as_declared() {
        let a = args("demo --check --base main language/statements").unwrap();
        assert!(a.flag("check"));
        assert_eq!(a.value("base"), Some("main"));
        assert_eq!(a.positional, ["language/statements"]);
        assert_eq!(args("demo --base=v1").unwrap().value("base"), Some("v1"));
        assert!(!args("demo").unwrap().flag("check"));
    }

    /// spec 003 FR6: an option can have several values, up to the next option.
    #[test]
    fn some_options_have_several_values() {
        let command = Command {
            name: "sign",
            summary: "",
            serves: &[],
            args: &[
                Arg::Values { name: "but", value: "unit", help: "" },
                Arg::Value { name: "by", value: "lane", help: "" },
                Arg::Positional { name: "unit", help: "", min: 0, max: usize::MAX, one_of: &[] },
            ],
            run: |_, _| Ok(Verdict::Pass),
        };
        let read = |line: &str| {
            let argv: Vec<String> = line.split_whitespace().map(str::to_string).collect();
            parse_args(&command, &argv)
        };
        let args = read("a b --but c d --by net").unwrap();
        assert_eq!((args.positional.join(" "), args.values("but").join(" ")), ("a b".into(), "c d".into()));
        assert_eq!(args.value("by"), Some("net"));
        assert!(read("a --but --by net").is_err());
        assert!(help_for(&command).contains("--but <unit>..."));
    }

    /// spec 003 FR6, spec 002 FR13: nothing on the command line is silently ignored.
    #[test]
    fn xtask_refuses_unknown_arguments() {
        for line in ["nope", "demo --chek", "demo a b", "demo b", "demo --base", "demo --check=yes"] {
            assert!(args(line).is_err(), "`{line}` was accepted");
        }
    }

    /// spec 003 FR6: a command's help lists every option it takes and what it serves.
    #[test]
    fn help_lists_every_argument() {
        let help = help_for(&COMMANDS[0]);
        for part in ["--check", "--base <rev>", "[<slice>]", "spec 003 FR6"] {
            assert!(help.contains(part), "no `{part}` in:\n{help}");
        }
    }
}
