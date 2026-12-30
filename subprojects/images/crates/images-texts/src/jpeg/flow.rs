//! The flow charts of T.81, from the lines that `super::text` has of them: what each box does, and where one goes from there.
//!
//! What a box says in formulas is read (`super::boxes`). What it says in words is in `words.txt`, by the figure, the box and its lines, with a number of
//! these words and what they mean in the same notation: nobody may write down the words themselves (spec 003 FR14).

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use super::boxes::{Step, Term, whole};
use super::text::BREAK;

/// What a box does, and where one goes from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    /// Its steps, whether it says that they are charts of their own, and the next box.
    Steps(Vec<Step>, bool, usize),
    /// A question, with the boxes behind its two answers.
    Question(Term, usize, usize),
    /// Where the chart ends: with a value, `Return D`, with an end that is no usual one, `Error`, or with nothing.
    End(Option<End>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Return(Term),
    /// By what the list says of it.
    Other(Step),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flow {
    /// `D.19`
    pub figure: String,
    /// `Renorm_d`, or `Decode(S)`
    pub title: Term,
    /// Where it goes first, and the boxes behind the first one by their numbers.
    pub first: usize,
    pub blocks: BTreeMap<usize, Block>,
}

/// What the boxes in words mean: by the figure and the box, for some of its lines, a number of their words and the steps.
pub struct Words(BTreeMap<(String, usize), Vec<Meaning>>);

struct Meaning {
    /// The first line and the last one, from 1.
    lines: (usize, usize),
    number: u32,
    steps: Vec<String>,
}

/// A number for some words: 32 bits of their hash by FNV-1a in 64.
pub fn number(words: &str) -> u32 {
    const START: u64 = 0xcbf2_9ce4_8422_2325;
    let step = |hash: u64, b: u8| (hash ^ u64::from(b)).wrapping_mul(0x100_0000_01b3);
    let line = words.split_whitespace().collect::<Vec<_>>().join(" ");
    (line.bytes().fold(START, step) >> 32) as u32
}

impl Words {
    /// The list: `D.12 1 3-4 1a2b3c4d: A = X’10000’; K = 1`.
    pub fn read(list: &str) -> Result<Words> {
        let mut found: BTreeMap<(String, usize), Vec<Meaning>> = BTreeMap::new();
        for line in list.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
            let (place, steps) = line
                .split_once(": ")
                .or(line.strip_suffix(':').map(|place| (place, "")))
                .with_context(|| format!("no place: `{line}`"))?;
            let [figure, own, lines, number] = place.split(' ').collect::<Vec<_>>()[..] else {
                bail!("no place: `{line}`")
            };
            let (first, last) = lines.split_once('-').unwrap_or((lines, lines));
            let steps = steps.split("; ").filter(|step| !step.is_empty()).map(str::to_string).collect();
            let meaning = Meaning {
                lines: (first.parse()?, last.parse()?),
                number: u32::from_str_radix(number, 16)?,
                steps,
            };
            found.entry((figure.to_string(), own.parse()?)).or_default().push(meaning);
        }
        Ok(Words(found))
    }

    /// The lines of a box as formulas: what stands in words by what it means. Each meaning has its place.
    fn lines(&self, figure: &str, own: usize, lines: &[String]) -> Result<Vec<String>> {
        let meanings = self.0.get(&(figure.to_string(), own)).map_or(&[][..], Vec::as_slice);
        let mut found = Vec::new();
        let mut at = 1;
        while at <= lines.len() {
            let Some(meaning) = meanings.iter().find(|meaning| meaning.lines.0 == at) else {
                found.push(lines[at - 1].clone());
                at += 1;
                continue;
            };
            let words = lines
                .get(at - 1..meaning.lines.1)
                .with_context(|| format!("box {own} of figure {figure} has fewer lines"))?
                .join(" ");
            ensure!(
                number(&words) == meaning.number,
                "box {own} of figure {figure} has other words, with the number {:08x}",
                number(&words)
            );
            found.extend(meaning.steps.iter().cloned());
            at = meaning.lines.1 + 1;
        }
        Ok(found)
    }

    /// The list with the numbers that the words of these charts have, each by its figure: for whoever has read them.
    pub fn settled(list: &str, charts: &[(String, Vec<String>)]) -> Result<String> {
        let mut out = String::new();
        for line in list.lines() {
            let place: Vec<&str> = line.split(' ').take(4).collect();
            let chart = place.first().and_then(|figure| charts.iter().find(|(own, _)| own == figure));
            let ([figure, own, lines, number], Some((_, chart))) = (&place[..], chart) else {
                out += &format!("{line}\n");
                continue;
            };
            let texts =
                Line::read(chart.get(own.parse::<usize>()?).with_context(|| format!("no box: `{line}`"))?)?
                    .texts;
            let (first, last) = lines.split_once('-').unwrap_or((lines, lines));
            let words = texts
                .get(first.parse::<usize>()? - 1..last.parse()?)
                .with_context(|| format!("no lines: `{line}`"))?;
            let rest = &line[figure.len() + own.len() + lines.len() + number.len() + 3..];
            out += &format!("{figure} {own} {lines} {:08x}:{rest}\n", self::number(&words.join(" ")));
        }
        Ok(out)
    }

    /// The places of the list, for whoever looks whether all of them are used.
    pub fn places(&self) -> impl Iterator<Item = &(String, usize)> {
        self.0.keys()
    }
}

impl Flow {
    /// The chart that these lines are, which is that of a figure.
    pub fn read(figure: &str, lines: &[String], words: &Words) -> Result<Flow> {
        let mut title = None;
        let mut blocks = BTreeMap::new();
        let mut first = 0;
        for (i, line) in lines.iter().enumerate() {
            let own = Line::read(line).with_context(|| format!("box {i} of figure {figure}"))?;
            ensure!(own.number == i, "box {i} of figure {figure} has the number {}", own.number);
            if i == 0 {
                ensure!(own.kind == "end", "figure {figure} does not begin with an end");
                title = Some(name(&own.texts)?);
                first = own.next()?;
                continue;
            }
            let block = block(figure, &own, words).with_context(|| format!("box {i} of figure {figure}"))?;
            blocks.insert(i, block);
        }
        Ok(Flow { figure: figure.to_string(), title: title.context("a chart without boxes")?, first, blocks })
    }
}

/// The name of a chart: `Cond_LPS_exchange(S)`, `Encode_R,ZZ(K)`.
fn name(lines: &[String]) -> Result<Term> {
    let line = whole(lines).join(" ").replace("_ ", "_");
    // `Encode_Sz-bits`
    match Step::read(&line.replace('-', "_")) {
        Ok(Step::Do(term)) => Ok(term),
        // `DECODE`, `Flush`: a title is a name, also when it is one word.
        _ if line.bytes().all(|b| b.is_ascii_alphabetic()) && !line.is_empty() => Ok(Term::Name(line)),
        _ => bail!("`{line}` is no name of a chart"),
    }
}

fn block(figure: &str, own: &Line, words: &Words) -> Result<Block> {
    let mut texts = own.texts.clone();
    if own.kind == "question" && texts.last().is_some_and(|text| text == "?") {
        texts.pop();
    }
    let lines = whole(&words.lines(figure, own.number, &texts)?);
    Ok(match own.kind.as_str() {
        "question" => {
            let [no, yes] = &own.ways[..] else { bail!("a question with other answers than two") };
            ensure!(
                no.0.as_deref() == Some("No") && yes.0.as_deref() == Some("Yes"),
                "the answers are {:?}",
                own.ways
            );
            Block::Question(Term::question(&lines.join(" "))?, no.1, yes.1)
        }
        "end" => {
            ensure!(own.ways.is_empty(), "one goes on behind an end");
            let line = lines.join(" ");
            Block::End(match line.strip_prefix("Return ") {
                Some(value) => Some(End::Return(Term::read(value)?)),
                None if line == "Done" => None,
                None => Some(End::Other(Step::read(&line)?)),
            })
        }
        kind @ ("step" | "call") => {
            let steps = lines.iter().map(|line| Step::read(line)).collect::<Result<_>>()?;
            Block::Steps(steps, kind == "call", own.next()?)
        }
        other => bail!("nobody knows what `{other}` is"),
    })
}

/// A line of a chart: `3 question: CT = 0 / ? → No 5, Yes 3`.
struct Line {
    number: usize,
    kind: String,
    texts: Vec<String>,
    ways: Vec<(Option<String>, usize)>,
}

impl Line {
    fn read(line: &str) -> Result<Line> {
        let (own, ways) = line.split_once(" →").with_context(|| format!("`{line}` goes nowhere"))?;
        let (head, text) = own.split_once(": ").with_context(|| format!("`{line}` says not what it is"))?;
        let (number, kind) = head.split_once(' ').with_context(|| format!("`{line}` has no number"))?;
        let way = |way: &str| match way.split_once(' ') {
            Some((label, to)) => Ok((Some(label.to_string()), to.parse()?)),
            None => Ok((None, way.parse()?)),
        };
        let ways = ways.trim().split(", ").filter(|way| !way.is_empty()).map(way).collect::<Result<_>>()?;
        Ok(Line {
            number: number.parse()?,
            kind: kind.to_string(),
            texts: text.split(BREAK).map(str::to_string).collect(),
            ways,
        })
    }

    /// Where one goes from it when there is no question.
    fn next(&self) -> Result<usize> {
        let [(None, next)] = self.ways[..] else { bail!("one goes from a box to {:?}", self.ways) };
        Ok(next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A chart with a question, a call and words: it counts up to a number, and does something with each.
    const COUNT: [&str; 6] = [
        "0 end: Count_up_ / to(N) → 1",
        "1 step: K = 0 → 3",
        "2 call: Do_it(K) / K = K + 1 → 3",
        "3 question: K = N / ? → No 2, Yes 4",
        "4 step: Put everything / away / K = 0 → 5",
        "5 end: Return K →",
    ];

    fn lines(all: &[&str]) -> Vec<String> {
        all.iter().map(|line| line.to_string()).collect()
    }

    fn list() -> String {
        format!("# Nothing\nA.1 4 1-2 {:08x}: Put(K); N = K\n", number("Put everything away"))
    }

    /// spec 066 FR3, FR18: each box is what stands in it, and words mean what the list says of them, which has their number.
    #[test]
    fn charts_are_boxes_with_their_ways() {
        let words = Words::read(&list()).unwrap();
        let flow = Flow::read("A.1", &lines(&COUNT), &words).unwrap();
        assert_eq!((flow.title.to_string(), flow.first), ("Count_up_to(N)".to_string(), 1));
        let shown = |own: usize| match &flow.blocks[&own] {
            Block::Steps(steps, is_call, next) => {
                let steps: Vec<String> = steps.iter().map(Step::to_string).collect();
                format!("{} {is_call} {next}", steps.join("; "))
            }
            Block::Question(term, no, yes) => format!("{term}? {no} {yes}"),
            Block::End(Some(End::Return(term))) => format!("gives {term}"),
            Block::End(_) => "ends".to_string(),
        };
        assert_eq!(
            (1..=5).map(shown).collect::<Vec<_>>(),
            [
                "K = 0 false 3",
                "Do_it(K); K = K + 1 true 3",
                "K = N? 2 4",
                "Put(K); N = K; K = 0 false 5",
                "gives K"
            ]
        );
        // The numbers are those of the words, whatever stood there.
        let other = list().replace(&format!("{:08x}", number("Put everything away")), "00000000");
        let charts = [("A.1".to_string(), lines(&COUNT))];
        assert_eq!(Words::settled(&other, &charts).unwrap(), list());
    }

    /// spec 066 FR3, FR18: a chart that is another one, and words that are not those of the list, are refused.
    #[test]
    fn other_charts_are_refused() {
        let words = Words::read(&list()).unwrap();
        let with = |own: usize, line: &str| {
            let mut all = lines(&COUNT);
            all[own] = line.to_string();
            format!("{:#}", Flow::read("A.1", &all, &words).unwrap_err())
        };
        for (own, line, why) in [
            (0, "0 step: K = 0 → 1", "does not begin with an end"),
            (0, "0 end: Count to it → 1", "is no name of a chart"),
            (1, "2 step: K = 0 → 3", "has the number 2"),
            (1, "1 step: K = 0", "goes nowhere"),
            (1, "1 step: K = 0 → 3, 4", "one goes from a box to"),
            (1, "1 step: Now begin → 3", "`Now begin`"),
            (3, "3 question: K = N / ? → No 2", "other answers than two"),
            (3, "3 question: K = N / ? → Yes 2, No 4", "the answers are"),
            (3, "3 question: K + N / ? → No 2, Yes 4", "asks nothing"),
            (4, "4 step: Put everything / down / K = 0 → 5", "has other words, with the number"),
            (4, "4 step: Put everything → 5", "has fewer lines"),
            (5, "5 end: Return K → 1", "one goes on behind an end"),
        ] {
            let told = with(own, line);
            assert!(told.contains(why), "{line}: {told}");
        }
        assert!(Words::read("A.1 4 1-2: Put(K)").is_err() && Words::read("Put(K)").is_err());
    }
}
