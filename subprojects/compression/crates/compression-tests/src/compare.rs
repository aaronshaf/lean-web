//! Streams that nobody wrote, on the decoders of spec 062 and on those of a reference (FR5): the ones that the
//! reference's encoders write from random texts with random settings, and ones that no encoder writes, most of them
//! damaged. Both have to end in the same way, after the same bytes, with the same output.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Program, Worker};
use serde_json::{Map, Value};

use crate::case::{Case, Decoded, Format, Hex, ask, crc32};
use crate::encoders::{BROTLI_FLUSHES, ZLIB_FLUSHES, ZSTD_FLUSHES};
use crate::node::{self, LIMITS, Node};
use crate::random::{Random, damage, text};
use crate::{brotli, deflate, zstd};

/// The most differences that a search looks for.
const FINDS: usize = 20;

struct Options {
    runner: PathBuf,
    inputs: BTreeMap<String, PathBuf>,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(arguments: impl Iterator<Item = String>) -> Result<Options> {
    let mut arguments = arguments;
    let name = arguments.next().context("which comparison?")?;
    ensure!(name == "node", "no comparison `{name}`: there is `node`");
    let mut options = Options {
        runner: PathBuf::new(),
        inputs: BTreeMap::new(),
        found: PathBuf::new(),
        seed: 0,
        seconds: 30,
        cases: Vec::new(),
    };
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => options.runner = value.into(),
            "--input" => {
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                options.inputs.insert(name.to_string(), directory.into());
            }
            "--found" => options.found = value.into(),
            "--seed" => options.seed = number()?,
            "--seconds" => options.seconds = number()?,
            "--case" => options.cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    Ok(options)
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it
/// could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(options: &Options) -> Result<bool> {
    let node = node::program(options.inputs.get("node").context("no --input node=<directory>")?)?;
    let versions = Node::new(node.clone(), LIMITS).versions()?;
    let version = |name: &str| versions.get(name).map_or("unknown", String::as_str);
    println!(
        "comparing with Node {}: zlib {}, Brotli {}, Zstandard {}",
        version("node"),
        version("zlib"),
        version("brotli"),
        version("zstd")
    );
    let runner = Program { path: options.runner.clone(), args: Vec::new() };
    if !options.cases.is_empty() {
        let mut sides = Sides::new(&runner, &node);
        let mut good = true;
        for path in &options.cases {
            let shown = path.display();
            let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
            let case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
            match sides.compare(&case)? {
                Compared::Alike(ended) => println!("{shown}: alike, {ended}"),
                Compared::Known(ended) => {
                    println!("{shown}: {ended}, which the reference decoder lets through")
                }
                Compared::Different(difference) => {
                    println!("{shown}: {difference}");
                    good = false;
                }
            }
        }
        return Ok(good);
    }
    search(options, &runner, &node)
}

/// Look for differences on every processor until the time is over.
fn search(options: &Options, runner: &Program, node: &Program) -> Result<bool> {
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    // What each stream was, and how it ended: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    // And how many were not the same as another one: a count of streams says nothing when they are.
    let seen: Mutex<HashSet<u64>> = Mutex::default();
    let finds = AtomicUsize::new(0);
    let threads = processors::share();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|thread| {
                let (counts, seen, finds) = (&counts, &seen, &finds);
                scope.spawn(move || -> Result<()> {
                    let mut sides = Sides::new(runner, node);
                    let mut random = Random(options.seed.wrapping_mul(1_000).wrapping_add(thread as u64));
                    let mut own: BTreeMap<String, usize> = BTreeMap::new();
                    let mut own_seen = HashSet::new();
                    while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                        let (case, content) = sides.next(&mut random)?;
                        let mut hasher = DefaultHasher::new();
                        case.hash(&mut hasher);
                        own_seen.insert(hasher.finish());
                        let compared = match sides.compare(&case)? {
                            Compared::Alike(_) | Compared::Known(_)
                                if !sides.gives(&case, content.as_deref())? =>
                            {
                                let (ours, theirs) = sides.ask(&case)?;
                                Compared::Different(Difference {
                                    what: "content than was written",
                                    ours,
                                    theirs,
                                })
                            }
                            compared => compared,
                        };
                        let ended = match compared {
                            Compared::Alike(ended) => ended,
                            Compared::Known(ended) => {
                                format!("{ended}, which the reference decoder lets through")
                            }
                            Compared::Different(difference) => {
                                let case = sides.smaller(case.clone(), &difference)?;
                                let number = finds.fetch_add(1, Ordering::Relaxed);
                                keep(&options.found, number, &case, &mut sides)?;
                                "different".to_string()
                            }
                        };
                        *own.entry(format!("{:?}, {ended}", case.format).to_lowercase()).or_default() += 1;
                    }
                    let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                    own.into_iter().for_each(|(what, count)| *counts.entry(what).or_default() += count);
                    seen.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).extend(own_seen);
                    Ok(())
                })
            })
            .collect();
        for worker in workers {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the search ended"))??;
        }
        Ok::<_, anyhow::Error>(())
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let seen = seen.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let cases = counts.values().sum();
    println!("{cases} streams, {} of them different:", seen.len());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let finds = finds.into_inner();
    conformance::Compared { cases, differ: finds }.say()?;
    if finds > 0 {
        println!("{finds} differences, in {}", options.found.display());
    }
    Ok(finds == 0)
}

/// Write a case that differs, and say what it is.
fn keep(directory: &Path, number: usize, case: &Case, sides: &mut Sides) -> Result<()> {
    let path = directory.join(format!("{number:02}.json"));
    std::fs::write(&path, serde_json::to_string(case)?)
        .with_context(|| format!("writing {}", path.display()))?;
    if let Compared::Different(difference) = sides.compare(case)? {
        println!("{}: {difference}", path.display());
    }
    Ok(())
}

/// What came of a case.
enum Compared {
    /// Both ended like this.
    Alike(String),
    /// This one ended like this, and the reference decoder goes on where the text says that the data are corrupted.
    Known(String),
    Different(Difference),
}

struct Difference {
    /// What differs: while a case is made smaller, this stays.
    what: &'static str,
    ours: Decoded,
    theirs: Decoded,
}

impl std::fmt::Display for Difference {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "another {}\n  here  {:?}\n  there {:?}", self.what, self.ours, self.theirs)
    }
}

struct Sides {
    ours: Worker,
    theirs: Node,
}

impl Sides {
    fn new(runner: &Program, node: &Program) -> Sides {
        Sides { ours: Worker::new(runner.clone(), LIMITS), theirs: Node::new(node.clone(), LIMITS) }
    }

    /// A stream that nobody wrote, and what it decodes to when that is known from writing it.
    fn next(&mut self, random: &mut Random) -> Result<(Case, Option<Vec<u8>>)> {
        let formats = [
            Format::Deflate,
            Format::Zlib,
            Format::Gzip,
            Format::Brotli,
            Format::Brotli,
            Format::BrotliLarge,
            Format::Zstd,
            Format::Zstd,
            Format::ZstdFile,
        ];
        let format = *random.pick(&formats);
        if format.is_zstd() {
            return self.next_zstd(random, format);
        }
        let is_brotli = matches!(format, Format::Brotli | Format::BrotliLarge);
        let dictionary = (format != Format::Gzip && random.percent(15)).then(|| Hex(text(random)));
        let mut content = None;
        let mut stream = if format == Format::Deflate && random.percent(70) {
            deflate::stream(random)
        } else if is_brotli && random.percent(5) {
            // A word of the static dictionary; one transformation in ten is none.
            let length = random.within(4, 24);
            let index = random.below(1 << brotli::WORD_BITS[length]);
            brotli::words(length, random.below(brotli::TRANSFORMS + 12), std::iter::once(index))
        } else if is_brotli && random.percent(70) {
            let known = dictionary.as_ref().map_or(&[][..], |Hex(known)| known);
            brotli::stream(random, format == Format::BrotliLarge, known)
        } else {
            let flushes: &[&str] = if is_brotli { &BROTLI_FLUSHES } else { &ZLIB_FLUSHES };
            let flush = random.percent(20).then(|| *random.pick(flushes));
            let options = match is_brotli {
                true => brotli_options(random, format, flush.is_some()),
                false => zlib_options(random),
            };
            let text = text(random);
            content = Some(text.clone());
            self.theirs.encode(format, options, flush, dictionary.as_ref(), text)?
        };
        if format == Format::Gzip && random.percent(50) {
            stream = with_fields(random, &stream);
        }
        if random.percent(60) {
            stream = damage(random, &stream);
            content = None;
        }
        // Now and then the reader has another dictionary than the writer, or none.
        let dictionary = match dictionary {
            Some(_) if random.percent(20) => {
                content = None;
                random.percent(50).then(|| Hex(text(random)))
            }
            own => own,
        };
        Ok((Case { format, data: Hex(stream), dictionary }, content))
    }

    /// Frames of Zstandard, one or for a file up to three.
    fn next_zstd(&mut self, random: &mut Random, format: Format) -> Result<(Case, Option<Vec<u8>>)> {
        let mut dictionary =
            if random.percent(40) { zstd::Dictionary::random(random) } else { zstd::Dictionary::none() };
        let count = if format == Format::ZstdFile { random.within(1, 3) } else { 1 };
        let (mut stream, mut content) = (Vec::new(), Some(Vec::new()));
        for _ in 0..count {
            let frame = if random.percent(75) {
                zstd::frame(random, &dictionary)
            } else {
                let known = (!dictionary.bytes.is_empty()).then(|| Hex(dictionary.bytes.clone()));
                let flush = random.percent(20).then(|| *random.pick(&ZSTD_FLUSHES));
                let (options, text) = (zstd_options(random), text(random));
                let bytes = self.theirs.encode(Format::Zstd, options, flush, known.as_ref(), text.clone())?;
                zstd::Frame { bytes, content: Some(text) }
            };
            stream.extend(frame.bytes);
            content = content.zip(frame.content).map(|(before, after)| [before, after].concat());
        }
        if random.percent(50) {
            stream = damage(random, &stream);
            content = None;
        }
        // Now and then the reader has another dictionary, or a damaged one.
        if random.percent(7) {
            content = None;
            match random.percent(50) {
                true => dictionary = zstd::Dictionary::random(random),
                false => dictionary.bytes = damage(random, &dictionary.bytes),
            }
        }
        let bytes = dictionary.bytes;
        let case = Case { format, data: Hex(stream), dictionary: (!bytes.is_empty()).then_some(Hex(bytes)) };
        Ok((case, content))
    }

    /// Whether a stream decodes to what it was written from, if that is known.
    fn gives(&mut self, case: &Case, content: Option<&[u8]>) -> Result<bool> {
        let Some(content) = content else { return Ok(true) };
        let ours = ask(&mut self.ours, case, "reference")?;
        Ok((ours.ended.as_str(), ours.size, ours.crc32) == ("done", content.len(), crc32(content)))
    }

    /// What both make of a case.
    fn ask(&mut self, case: &Case) -> Result<(Decoded, Decoded)> {
        Ok((ask(&mut self.ours, case, "reference")?, self.theirs.decode(case)?))
    }

    fn compare(&mut self, case: &Case) -> Result<Compared> {
        let (ours, theirs) = self.ask(case)?;
        let output = |decoded: &Decoded| (decoded.size, decoded.crc32);
        // Node takes what follows a member or a frame for the next one: it is asked about this one.
        let is_one = matches!(case.format, Format::Gzip | Format::Zstd);
        if is_one && ours.ended == "done" && ours.used < case.data.0.len() {
            return self.compare(&cut(case, ours.used));
        }
        let what = match ours.ended.as_str() {
            "error.literalsStream" | "error.windowOffset" | "error.tableEnd"
                if theirs.seen > ours.seen || !node::is_called(&ours.ended, &theirs.ended) =>
            {
                return Ok(Compared::Known(ours.ended));
            }
            ended if !node::is_called(ended, &theirs.ended) => "end",
            "done" if ours.used != theirs.used => "number of bytes used",
            "done" | "needsInput" if output(&ours) != output(&theirs) => "output",
            "done" | "needsInput" => return Ok(Compared::Alike(ours.ended)),
            _ if ours.seen != theirs.seen => "place where the error is seen",
            // The bytes before the one that shows the error ask for more, and give the same output.
            _ => {
                let before = cut(case, ours.seen.saturating_sub(1));
                let is_first = ours.seen == 0;
                match if is_first { Compared::Alike(String::new()) } else { self.compare(&before)? } {
                    Compared::Known(ended) => return Ok(Compared::Known(ended)),
                    // A part of a file may be a whole one.
                    Compared::Alike(ended)
                        if is_first
                            || ended == "needsInput"
                            || case.format == Format::ZstdFile && ended == "done" =>
                    {
                        return Ok(Compared::Alike(ours.ended));
                    }
                    Compared::Alike(_) => "end before the error",
                    Compared::Different(difference) => return Ok(Compared::Different(difference)),
                }
            }
        };
        Ok(Compared::Different(Difference { what, ours, theirs }))
    }

    /// The case with as little as shows the same difference, as far as that is found soon.
    fn smaller(&mut self, case: Case, difference: &Difference) -> Result<Case> {
        let end = Instant::now() + Duration::from_secs(10);
        let mut case = case;
        let mut size = case.data.0.len().div_ceil(2);
        while size > 0 {
            let mut place = 0;
            while place < case.data.0.len() && Instant::now() < end {
                let mut without = case.clone();
                without.data.0.drain(place..(place + size).min(case.data.0.len()));
                match self.compare(&without)? {
                    Compared::Different(other) if other.what == difference.what => case = without,
                    _ => place += size,
                }
            }
            size /= 2;
        }
        Ok(case)
    }
}

/// Settings for zlib's encoder.
fn zlib_options(random: &mut Random) -> Map<String, Value> {
    let options = [
        ("level", random.below(10)),
        ("strategy", random.below(5)),
        ("memLevel", random.within(1, 9)),
        ("windowBits", random.within(9, 15)),
    ];
    options.into_iter().map(|(name, value)| (name.to_string(), Value::from(value))).collect()
}

/// Settings for Zstandard's, by the names of Node's constants.
fn zstd_options(random: &mut Random) -> Map<String, Value> {
    let level = match random.below(10) {
        0 => -*random.pick(&[1, 5, 50]),
        _ => i32::try_from(random.within(1, 22)).unwrap_or(1),
    };
    let mut options = vec![("compressionLevel", level)];
    let others = [
        ("windowLog", 10, 20),
        ("strategy", 1, 9),
        ("minMatch", 3, 7),
        ("checksumFlag", 0, 1),
        ("contentSizeFlag", 0, 1),
    ];
    for (name, least, most) in others {
        if random.percent(35) {
            options.push((name, i32::try_from(random.within(least, most)).unwrap_or(0)));
        }
    }
    if random.percent(10) {
        options.push(("enableLongDistanceMatching", 1));
    }
    options.into_iter().map(|(name, value)| (format!("ZSTD_c_{name}"), Value::from(value))).collect()
}

/// Settings for Brotli's, by the names of Node's constants. With one of the two highest qualities, an encoder that does not
/// get all of a text at once takes memory for all of its window: 8 GB for one of 30 bits.
fn brotli_options(random: &mut Random, format: Format, is_flushed: bool) -> Map<String, Value> {
    let is_large = format == Format::BrotliLarge;
    let postfix = random.below(4);
    let options = [
        ("BROTLI_PARAM_QUALITY", random.below(if is_large && is_flushed { 10 } else { 12 })),
        ("BROTLI_PARAM_MODE", random.below(3)),
        ("BROTLI_PARAM_LGWIN", random.within(10, if is_large { 30 } else { 24 })),
        ("BROTLI_PARAM_LARGE_WINDOW", usize::from(is_large)),
        ("BROTLI_PARAM_NPOSTFIX", postfix),
        ("BROTLI_PARAM_NDIRECT", random.below(16) << postfix),
        ("BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING", random.below(2)),
    ];
    options.into_iter().map(|(name, value)| (name.to_string(), Value::from(value))).collect()
}

/// The case with only the first `size` bytes.
fn cut(case: &Case, size: usize) -> Case {
    let mut case = case.clone();
    case.data.0.truncate(size);
    case
}

/// A gzip member with other fields in its header (RFC 1952 §2.3), and most of the time their right CRC.
fn with_fields(random: &mut Random, member: &[u8]) -> Vec<u8> {
    let flags = u8::try_from(random.below(32)).unwrap_or(0);
    let mut header = vec![0x1f, 0x8b, 8, flags];
    header.extend((0..6).map(|_| random.byte()));
    if flags & 4 != 0 {
        let size = random.below(6);
        header.extend([u8::try_from(size).unwrap_or(0), 0]);
        header.extend((0..size).map(|_| random.byte()));
    }
    for flag in [8, 16] {
        if flags & flag != 0 {
            header.extend((0..random.below(6)).map(|_| random.byte().max(1)));
            header.push(0);
        }
    }
    if flags & 2 != 0 {
        header.extend(&crc32(&header).to_le_bytes()[..2]);
    }
    header.extend(&member[10..]);
    header
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: a case is written as it is read, so that `--case` runs what was found.
    #[test]
    fn cases_are_kept_whole() {
        let case = Case {
            format: Format::Zlib,
            data: Hex(vec![0x78, 0x9c, 0]),
            dictionary: Some(Hex(b"Hello".to_vec())),
        };
        let text = serde_json::to_string(&case).unwrap();
        assert_eq!(text, r#"{"format":"zlib","data":"789c00","dictionary":"48656c6c6f"}"#);
        assert_eq!(serde_json::from_str::<Case>(&text).unwrap(), case);
        assert_eq!(cut(&case, 1).data.0, [0x78]);
        assert!(crate::case::read_hex("0g").is_err() && crate::case::read_hex("000").is_err());
    }
}
