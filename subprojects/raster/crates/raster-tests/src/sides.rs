//! The two that draw: a Lean program that answers line by line, and a browser that writes what it drew into its page.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::fmt;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use processors::Received;
use serde_json::{Value, json};

use crate::scene::Scene;

/// What the page does with the scenes.
const PAGE: &str = include_str!("page.js");

pub struct Sides {
    /// The Lean program.
    pub runner: PathBuf,
    pub browser: PathBuf,
    /// Where the browser's pages are.
    pub pages: PathBuf,
}

/// The longest that a scene may take, and a page of them in the browser, without what the program waits for a processor.
const LONGEST: Duration = Duration::from_secs(60);

/// The answer for a scene that ends the program.
fn ended(why: &str) -> String {
    json!({ "ended": why }).to_string()
}

/// The answer for one that takes too long.
fn too_long() -> String {
    json!({ "late": true }).to_string()
}

/// A scene that the two draw differently, each with the coverage of its pixels in hexadecimal digits, row by row, and
/// with the names of what its calls threw, or with what went wrong.
pub struct Different {
    pub scene: Scene,
    ours: String,
    theirs: String,
}

/// Which `acosf` this machine's C library has, as `Raster.Libm` names it. The browser calls it when it strokes a cubic curve.
/// Each of these numbers has another arccosine in one of the three.
fn arccosine() -> Result<&'static str> {
    let of = |bits: u32| f32::from_bits(std::hint::black_box(bits)).acos().to_bits();
    match (of(1_030_935_021), of(1_028_289_924), of(1_006_634_556)) {
        (1_069_643_816, 1_069_726_597, 1_070_075_854) => Ok("fdlibm"),
        (1_069_643_815, 1_069_726_598, 1_070_075_854) => Ok("fused"),
        (1_069_643_815, 1_069_726_597, 1_070_075_853) => Ok("nearest"),
        others => {
            bail!("this machine's C library has an arccosine that nobody has looked at yet: {others:?}")
        }
    }
}

/// An answer of the Lean program as the page writes it: the pixels, and what was thrown. Any other answer stays as it is.
fn drawing(line: &str) -> Result<String> {
    let answer: Value = serde_json::from_str(line)?;
    let Some((coverage, thrown)) = answer["coverage"].as_str().zip(answer["thrown"].as_array()) else {
        return Ok(line.to_string());
    };
    let thrown = thrown.iter().filter_map(Value::as_str);
    Ok(std::iter::once(coverage).chain(thrown).collect::<Vec<_>>().join(" "))
}

/// What a comparison of some scenes finds.
#[derive(Default)]
pub struct Compared {
    pub different: Vec<Different>,
    /// How many scenes were left out, by why: the rasterizer stops at a limit that it names, or one of the two takes too long.
    pub left_out: BTreeMap<String, usize>,
}

/// Why a scene has no drawing to compare, if that is so.
fn left_out(who: &str, answer: &str) -> Option<String> {
    let answer: Value = answer.starts_with('{').then(|| serde_json::from_str(answer).ok())??;
    match (answer["limit"].as_str(), answer["late"].as_bool()) {
        (Some(limit), _) => Some(format!("the {who} stops at its limit `{limit}`")),
        (_, Some(true)) => Some(format!("the {who} takes more than {} s", LONGEST.as_secs())),
        _ => None,
    }
}

impl Sides {
    /// Draw these with both. The page has this name.
    pub fn compare(&self, page: &str, scenes: Vec<Scene>) -> Result<Compared> {
        let ours = self.ours(&scenes)?;
        let theirs = self.theirs(page, &scenes)?;
        let mut compared = Compared::default();
        for ((scene, ours), theirs) in scenes.into_iter().zip(ours).zip(theirs) {
            let why = left_out("rasterizer", &ours).or_else(|| left_out("browser", &theirs));
            if let Some(why) = why {
                *compared.left_out.entry(why).or_default() += 1;
            } else if ours != theirs {
                compared.different.push(Different { scene, ours, theirs });
            }
        }
        Ok(compared)
    }

    /// What the Lean program draws. A scene that ends it, or that takes too long, has what happened for an answer, and the
    /// program begins anew after it.
    fn ours(&self, scenes: &[Scene]) -> Result<Vec<String>> {
        let mut drawn = Vec::new();
        while drawn.len() < scenes.len() {
            let answer = self.ask(&scenes[drawn.len()..], &mut drawn)?;
            drawn.extend(answer);
        }
        Ok(drawn)
    }

    /// The Lean program, before it runs. A compiled one goes on with a default value where it reads outside of an array, and
    /// says so only on its standard error; this one ends there, which is the answer for the scene.
    fn runs(&self) -> Command {
        let mut command = conformance::Program { path: self.runner.clone(), args: Vec::new() }.command();
        command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
        command
    }

    /// Asks a new Lean program for these scenes, and adds its answers. If it does not come to the end, this is the answer
    /// for the scene that it was at.
    fn ask(&self, scenes: &[Scene], drawn: &mut Vec<String>) -> Result<Option<String>> {
        let mut child =
            self.runs().spawn().with_context(|| format!("cannot run {}", self.runner.display()))?;
        let mut stdin = child.stdin.take().context("no input to write to")?;
        let stdout = child.stdout.take().context("no output to read")?;
        let acos = arccosine()?;
        let requests: String = scenes.iter().map(|scene| scene.request(acos) + "\n").collect();
        // The program answers before it has read everything, so the two go on at the same time. Nobody reads the rest of
        // what is written to one that has ended.
        std::thread::spawn(move || stdin.write_all(requests.as_bytes()));
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            BufReader::new(stdout).lines().map_while(Result::ok).all(|line| sender.send(line).is_ok())
        });
        for _ in scenes {
            let received = processors::receive(&receiver, child.id(), LONGEST, || Ok::<_, Infallible>(()));
            match received.unwrap_or(Received::Nobody) {
                Received::It(line) => drawn.push(drawing(&line)?),
                Received::TooLate => {
                    child.kill()?;
                    child.wait()?;
                    return Ok(Some(too_long()));
                }
                Received::Nobody => return Ok(Some(ended(&child.wait()?.to_string()))),
            }
        }
        let status = child.wait()?;
        ensure!(status.success(), "the Lean program failed in the end: {status}");
        Ok(None)
    }

    /// What the browser draws. It does not say which scene of a page takes too long, so each is drawn by itself then.
    fn theirs(&self, page: &str, scenes: &[Scene]) -> Result<Vec<String>> {
        if let Some(drawn) = self.browse(page, scenes)? {
            return Ok(drawn);
        }
        let alone = |scene: &Scene| match self.browse(page, std::slice::from_ref(scene))? {
            Some(drawn) => Ok(drawn.concat()),
            None => Ok(too_long()),
        };
        scenes.iter().map(alone).collect()
    }

    /// What the browser draws on a page with these scenes, if that does not take too long.
    fn browse(&self, page: &str, scenes: &[Scene]) -> Result<Option<Vec<String>>> {
        let page = std::path::absolute(self.pages.join(format!("{page}.html")))?;
        let lines: Vec<String> = scenes.iter().map(Scene::to_string).collect();
        let script = PAGE.replace("[\"SCENES\"]", &format!("[\n{}\n]", lines.join(",\n")));
        std::fs::write(&page, format!("<!doctype html>\n<pre></pre>\n<script>\n{script}</script>\n"))?;
        let mut child = Command::new(&self.browser)
            .args(["--no-sandbox", "--disable-gpu", "--dump-dom"])
            .arg(format!("file://{}", page.display()))
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .with_context(|| format!("cannot run {}", self.browser.display()))?;
        let mut stdout = child.stdout.take().context("no output to read")?;
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut text = String::new();
            sender.send(stdout.read_to_string(&mut text).map(|_| text))
        });
        let received = processors::receive(&receiver, child.id(), LONGEST, || Ok::<_, Infallible>(()));
        let Ok(Received::It(text)) = received else {
            child.kill()?;
            child.wait()?;
            return Ok(None);
        };
        let (text, status) = (text?, child.wait()?);
        ensure!(
            status.success(),
            "the browser failed: {status}. docs/building.md says which libraries it needs"
        );
        let drawn = text.split_once("<pre>").and_then(|(_, rest)| rest.split_once("</pre>"));
        let drawn: Vec<String> =
            drawn.context("the page has nothing drawn")?.0.lines().map(str::to_string).collect();
        ensure!(drawn.len() == scenes.len(), "{} drawings of {} scenes", drawn.len(), scenes.len());
        std::fs::remove_file(&page)?;
        Ok(Some(drawn))
    }
}

/// Which pixels differ, the first few of them.
impl fmt::Display for Different {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        const SHOWN: usize = 4;
        for (who, answer) in [("rasterizer", &self.ours), ("browser", &self.theirs)] {
            if answer.starts_with('{') {
                return write!(f, "the {who} says {answer}");
            }
        }
        let at = |pixels: &str, i: usize| {
            pixels.get(2 * i..2 * i + 2).map_or("nothing".to_string(), |digits| {
                u8::from_str_radix(digits, 16).map_or(digits.to_string(), |alpha| alpha.to_string())
            })
        };
        let thrown =
            |line: &str| line.split_once(' ').map_or("nothing".to_string(), |(_, names)| names.to_string());
        let (ours, theirs) = (thrown(&self.ours), thrown(&self.theirs));
        if ours != theirs {
            write!(f, "the calls throw {ours}, the browser's {theirs}; ")?;
        }
        let Scene { width, height, .. } = self.scene;
        let different: Vec<usize> =
            (0..width * height).filter(|i| at(&self.ours, *i) != at(&self.theirs, *i)).collect();
        for (n, i) in different.iter().take(SHOWN).enumerate() {
            let (x, y) = (i % width, i / width);
            let and = if n > 0 { "; " } else { "" };
            let (ours, theirs) = (at(&self.ours, *i), at(&self.theirs, *i));
            write!(f, "{and}pixel ({x}, {y}) has {ours}, the browser's {theirs}")?;
        }
        if different.len() > SHOWN {
            write!(f, "; and {} more", different.len() - SHOWN)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 065 FR7, spec 002 FR13: the Lean program ends where it reads outside of an array, and does not go on with a default
    /// value and a line on its standard error, which nobody reads.
    #[test]
    fn a_read_outside_of_an_array_ends_the_program() {
        let sides = Sides { runner: "env".into(), browser: PathBuf::new(), pages: PathBuf::new() };
        let told = sides.runs().output().expect("`env` says what it is given");
        let told = String::from_utf8_lossy(&told.stdout);
        assert!(told.lines().any(|line| line == "LEAN_ABORT_ON_PANIC=1"), "{told}");
    }

    /// spec 004 FR18, spec 015 FR17: the program is started as every other of ours is, with room for what is as deep as its input. Without the
    /// variable it has the stack that a thread has by default.
    #[test]
    fn the_program_has_room_to_recurse() {
        let sides = Sides { runner: "env".into(), browser: PathBuf::new(), pages: PathBuf::new() };
        let told = sides.runs().output().expect("`env` says what it is given");
        let told = String::from_utf8_lossy(&told.stdout);
        let room =
            told.lines().find_map(|line| line.strip_prefix("LEAN_STACK_SIZE_KB=")?.parse::<u64>().ok());
        assert!(room.is_some_and(|room| room > 1024 * 1024), "{told}");
    }
}
