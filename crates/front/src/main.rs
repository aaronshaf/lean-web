#![forbid(unsafe_code)]
//! `lean-web`: the user's command line (spec 040 FR1, spec 041).

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Result, bail};
use front::stub::Project;

const USAGE: &str = "\
lean-web front --scenario <scenario.json> --out <directory> [--versions <set>] <script.js>...

Writes the input directory of a page that runs the scripts in order, and prints the input's name
(spec 040 FR9). In M1 only JavaScript files are taken; anything else is refused.

Exit status: 0 done, 1 usage, 30 the input could not be written (spec 041 FR10).
";

enum Command {
    Help,
    Front { project: Project, out: PathBuf },
}

fn parse(args: &[String]) -> Result<Command> {
    let mut args = args.iter();
    match args.next().map(String::as_str) {
        Some("front") => {}
        Some("--help" | "-h" | "help") => return Ok(Command::Help),
        Some(other) => bail!("unknown command `{other}`"),
        None => bail!("a command is missing"),
    }
    let (mut scenario, mut out, mut versions, mut scripts) = (None, None, None, Vec::new());
    while let Some(arg) = args.next() {
        let slot = match arg.as_str() {
            "--help" | "-h" => return Ok(Command::Help),
            "--scenario" => &mut scenario,
            "--out" => &mut out,
            "--versions" => &mut versions,
            option if option.starts_with('-') => bail!("unknown option `{option}`"),
            path => {
                scripts.push(PathBuf::from(path));
                continue;
            }
        };
        let Some(value) = args.next() else { bail!("{arg} needs a value") };
        if slot.replace(value.clone()).is_some() {
            bail!("{arg} is given twice");
        }
    }
    let (Some(scenario), Some(out)) = (scenario, out) else { bail!("--scenario and --out are needed") };
    let versions = versions.unwrap_or_else(|| "latest".into());
    Ok(Command::Front { project: Project { scripts, scenario: scenario.into(), versions }, out: out.into() })
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match parse(&args) {
        Ok(Command::Help) => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
        Ok(Command::Front { project, out }) => match project.input().and_then(|input| input.write(&out)) {
            Ok(name) => {
                println!("{name}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("lean-web front: {e:#}");
                ExitCode::from(30)
            }
        },
        Err(e) => {
            eprintln!("lean-web: {e:#}\n\n{USAGE}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(line: &str) -> Vec<String> {
        line.split_whitespace().map(str::to_string).collect()
    }

    /// spec 040 FR1: `lean-web front` takes the scripts in order, a scenario and a directory.
    #[test]
    fn front_cli_smoke() {
        let Command::Front { project, out } =
            parse(&words("front --scenario s.json a.js --out dir b.js --versions v1")).unwrap()
        else {
            panic!("not the front command")
        };
        assert_eq!(project.scripts, [PathBuf::from("a.js"), PathBuf::from("b.js")]);
        assert_eq!(project.scenario, PathBuf::from("s.json"));
        assert_eq!((out, project.versions.as_str()), (PathBuf::from("dir"), "v1"));
        assert!(matches!(parse(&words("front --help")).unwrap(), Command::Help));
    }

    /// spec 002 FR13: nothing on the command line is ignored.
    #[test]
    fn unknown_arguments_are_refused() {
        for line in [
            "",
            "check",
            "front a.js",
            "front --scenario s.json a.js",
            "front --out d a.js",
            "front --scenario s.json --out d --watch a.js",
            "front --scenario s.json --scenario t.json --out d a.js",
            "front --scenario s.json a.js --out",
        ] {
            assert!(parse(&words(line)).is_err(), "`{line}` was accepted");
        }
    }
}
