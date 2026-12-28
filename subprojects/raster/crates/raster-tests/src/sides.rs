//! The two that draw: a Lean program that answers line by line, and a browser that writes what it drew into its page.

use std::fmt;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use anyhow::{Context as _, Result, ensure};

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

/// A scene that the two draw differently, each with the coverage of its pixels in hexadecimal digits, row by row, and
/// with the names of what its calls threw, or with what went wrong.
pub struct Different {
    pub scene: Scene,
    ours: String,
    theirs: String,
}

impl Sides {
    /// Draw these with both: those that differ. The page has this name.
    pub fn compare(&self, page: &str, scenes: Vec<Scene>) -> Result<Vec<Different>> {
        let ours = self.ours(&scenes)?;
        let theirs = self.theirs(page, &scenes)?;
        let drawn = scenes.into_iter().zip(ours).zip(theirs);
        Ok(drawn
            .filter(|((_, ours), theirs)| ours != theirs)
            .map(|((scene, ours), theirs)| Different { scene, ours, theirs })
            .collect())
    }

    fn ours(&self, scenes: &[Scene]) -> Result<Vec<String>> {
        let mut child = Command::new(&self.runner)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .with_context(|| format!("cannot run {}", self.runner.display()))?;
        let mut stdin = child.stdin.take().context("no input to write to")?;
        let requests: String = scenes.iter().map(|scene| scene.request() + "\n").collect();
        // The program answers before it has read everything, so the two go on at the same time.
        let writer = std::thread::spawn(move || stdin.write_all(requests.as_bytes()));
        let output = child.wait_with_output()?;
        ensure!(output.status.success(), "the Lean program failed: {}", output.status);
        writer.join().map_err(|_| anyhow::anyhow!("writing to the Lean program failed"))??;
        let mut drawn = Vec::new();
        for line in String::from_utf8(output.stdout)?.lines() {
            let answer: serde_json::Value = serde_json::from_str(line)?;
            let coverage = answer["coverage"].as_str().zip(answer["thrown"].as_array());
            drawn.push(coverage.map_or_else(
                || line.to_string(),
                |(coverage, thrown)| {
                    let thrown = thrown.iter().filter_map(serde_json::Value::as_str);
                    std::iter::once(coverage).chain(thrown).collect::<Vec<_>>().join(" ")
                },
            ));
        }
        ensure!(drawn.len() == scenes.len(), "{} answers to {} scenes", drawn.len(), scenes.len());
        Ok(drawn)
    }

    fn theirs(&self, page: &str, scenes: &[Scene]) -> Result<Vec<String>> {
        let page = std::path::absolute(self.pages.join(format!("{page}.html")))?;
        let lines: Vec<String> = scenes.iter().map(Scene::to_string).collect();
        let script = PAGE.replace("[\"SCENES\"]", &format!("[\n{}\n]", lines.join(",\n")));
        std::fs::write(&page, format!("<!doctype html>\n<pre></pre>\n<script>\n{script}</script>\n"))?;
        let output = Command::new(&self.browser)
            .args(["--no-sandbox", "--disable-gpu", "--dump-dom"])
            .arg(format!("file://{}", page.display()))
            .stderr(Stdio::null())
            .output()
            .with_context(|| format!("cannot run {}", self.browser.display()))?;
        ensure!(
            output.status.success(),
            "the browser failed: {}. docs/building.md says which libraries it needs",
            output.status
        );
        let text = String::from_utf8(output.stdout)?;
        let drawn = text.split_once("<pre>").and_then(|(_, rest)| rest.split_once("</pre>"));
        let drawn: Vec<String> =
            drawn.context("the page has nothing drawn")?.0.lines().map(str::to_string).collect();
        ensure!(drawn.len() == scenes.len(), "{} drawings of {} scenes", drawn.len(), scenes.len());
        std::fs::remove_file(&page)?;
        Ok(drawn)
    }
}

/// Which pixels differ, the first few of them.
impl fmt::Display for Different {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        const SHOWN: usize = 4;
        if self.ours.starts_with('{') {
            return write!(f, "the rasterizer says {}", self.ours);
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
