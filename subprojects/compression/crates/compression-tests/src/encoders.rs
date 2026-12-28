//! The streams that the encoders of a reference write, at every level and with every other setting (spec 062 FR5): each
//! has to decode to what went in. The texts are some that make an encoder do each thing that it does, and the ones that
//! Brotli's own tests have (FR15).

use std::borrow::Cow;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result, anyhow};
use conformance::{Case, Inputs, Limits, Program, Suite, Verdict};
use serde_json::{Map, Value, json};

use crate::case::{Format, Hex, crc32};
use crate::node::{self, Node};
use crate::random::Random;

/// A suite: its name, and where its texts come from.
pub struct Encoders {
    name: &'static str,
    texts: fn(&Inputs) -> Result<Vec<Text>>,
    kit: OnceLock<Kit>,
}

/// What the streams are made with. Together they are too much to have all of them at once, so each is made when it is asked
/// for.
struct Kit {
    jobs: Vec<Job>,
    node: Program,
    /// The programs that have nothing to do. There is one for each thread that asks.
    idle: Mutex<Vec<Node>>,
}

struct Job {
    format: Format,
    text: Arc<Vec<u8>>,
    options: Map<String, Value>,
    flush: Option<&'static str>,
    dictionary: Option<Hex>,
}

pub struct Text {
    name: String,
    bytes: Vec<u8>,
    /// The number of bits of the window that it is about, if it is about one.
    window: Option<usize>,
}

/// From this size on a text has only every level, and every large window: the other settings would take minutes. One that is about
/// a window has the settings with that.
const LARGE: usize = 1_000_000;

/// How an encoder can be told to give out what it has, by the names of Node's constants.
pub const ZLIB_FLUSHES: [&str; 4] = ["Z_PARTIAL_FLUSH", "Z_SYNC_FLUSH", "Z_FULL_FLUSH", "Z_BLOCK"];
pub const BROTLI_FLUSHES: [&str; 2] = ["BROTLI_OPERATION_FLUSH", "BROTLI_OPERATION_EMIT_METADATA"];

impl Encoders {
    pub fn of(name: &'static str, texts: fn(&Inputs) -> Result<Vec<Text>>) -> Encoders {
        Encoders { name, texts, kit: OnceLock::new() }
    }
}

impl Suite for Encoders {
    fn name(&self) -> &str {
        self.name
    }

    /// The cases, whose requests are the numbers of their jobs.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (mut jobs, mut cases) = (Vec::new(), Vec::new());
        for Text { name, bytes, window } in (self.texts)(inputs)? {
            let expected = json!({ "size": bytes.len(), "crc32": crc32(&bytes) });
            // A dictionary is something that the text has too.
            let from = bytes.len() / 3;
            let part = bytes[from..(from + 5_000).min(2 * from)].to_vec();
            let is_large = bytes.len() >= LARGE;
            let text = Arc::new(bytes);
            for (format, folder) in FORMATS {
                for setting in settings(format) {
                    let is_for_large = match window {
                        Some(bits) => setting.name.ends_with(&format!("window-{bits}")),
                        None => setting.is_for_large,
                    };
                    if is_large && !is_for_large {
                        continue;
                    }
                    let dictionary = setting.has_dictionary.then(|| Hex(part.clone()));
                    let id = format!("{folder}/{name}/{}", setting.name);
                    cases.push(Case { id, request: json!(jobs.len()), expected: expected.clone() });
                    let (options, flush) = (setting.options, setting.flush);
                    jobs.push(Job { format, text: Arc::clone(&text), options, flush, dictionary });
                }
            }
        }
        let node = node::program(inputs.directory("node")?)?;
        let kit = Kit { jobs, node, idle: Mutex::new(Vec::new()) };
        self.kit.set(kit).map_err(|_| anyhow!("the cases are read twice"))?;
        Ok(cases)
    }

    fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
        let kit = self.kit.get().context("no cases are read")?;
        let job = case.request.as_u64().and_then(|i| kit.jobs.get(usize::try_from(i).ok()?));
        let request = kit.request(job.context("no such job")?)?;
        Ok(Cow::Owned(Case { id: case.id.clone(), request, expected: case.expected.clone() }))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ended = answer.get("ended").and_then(Value::as_str).unwrap_or("no answer");
        if ended != "done" {
            return Verdict::fail(format!("ends with {ended}"));
        }
        let size = case.request["data"].as_str().map_or(0, str::len) / 2;
        if answer["used"].as_u64() != u64::try_from(size).ok() {
            return Verdict::fail("does not use all of the stream");
        }
        match ["size", "crc32"].iter().all(|field| answer[field] == case.expected[field]) {
            true => Verdict::pass(),
            false => Verdict::fail("is another output"),
        }
    }
}

impl Kit {
    /// What the Lean program is asked: to decode what Node's encoder writes.
    fn request(&self, job: &Job) -> Result<Value> {
        let idle = || self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        let limits = Limits { steps: 0, time: Duration::from_secs(300), memory: 4_096 };
        let waiting = idle().pop();
        let mut node = waiting.unwrap_or_else(|| Node::new(self.node.clone(), limits));
        let (options, dictionary) = (job.options.clone(), job.dictionary.as_ref());
        let stream = node.encode(job.format, options, job.flush, dictionary, job.text.to_vec())?;
        idle().push(node);
        let mut request = json!({ "format": job.format, "data": Hex(stream) });
        if let Some(dictionary) = dictionary {
            request["dictionary"] = json!(dictionary);
        }
        Ok(request)
    }
}

/// Texts that make an encoder do each thing that it does: nothing at all, what a stored block and one of Zstandard just hold and
/// just do not, what cannot be made smaller, what is one long repetition, and what is about as large as a window (`around`).
pub fn made(_: &Inputs) -> Result<Vec<Text>> {
    let mut random = Random(63);
    let mut words = Vec::new();
    while words.len() < 100_000 {
        let word = random.next() % 700;
        words.extend(format!("w{word} ").bytes());
    }
    let mut noise = |size: usize| -> Vec<u8> { (0..size).map(|_| random.byte()).collect() };
    let texts = [
        ("nothing", Vec::new()),
        ("one-byte", b"a".to_vec()),
        ("letters-65535", letters(65_535)),
        ("noise-70000", noise(70_000)),
        ("noise-131073", noise(131_073)),
        ("words-100000", words),
        ("zeros-300000", vec![0; 300_000]),
    ];
    let texts = texts.map(|(name, bytes)| Text { name: name.to_string(), bytes, window: None });
    Ok(texts.into_iter().chain((9..19).flat_map(around)).collect())
}

/// Some letters at random, a few of them more often.
fn letters(size: usize) -> Vec<u8> {
    let mut random = Random(62);
    (0..size).map(|_| *random.pick(b"aaaaaaaabbbbccde     \n")).collect()
}

/// Texts about a window of `1 << bits` bytes: as many letters, one more, and bytes that come again after about as many.
fn around(bits: usize) -> [Text; 3] {
    let window = 1 << bits;
    let text = |name: &str, size: usize, bytes: Vec<u8>| Text {
        name: format!("{name}-{size}"),
        bytes,
        window: Some(bits),
    };
    [
        text("letters", window, letters(window)),
        text("letters", window + 1, letters(window + 1)),
        text("again-after", window, again(window)),
    ]
}

/// Bytes of which 40 come again after each of these distances, with zeros between them.
fn again(window: usize) -> Vec<u8> {
    let mut random = Random(64);
    let mut bytes = vec![0; window + 600];
    for (i, distance) in distances(window).into_iter().enumerate() {
        for at in 100 * i..100 * i + 40 {
            bytes[at] = random.byte();
            bytes[at + distance] = bytes[at];
        }
    }
    bytes
}

/// The farthest that the encoders copy from in a window, and one byte farther: zlib's goes 262 bytes less far than the window
/// does, Brotli's 16, which a window has less there (RFC 7932 §9.1), and Zstandard's as far as the window.
fn distances(window: usize) -> [usize; 6] {
    [window - 262, window - 261, window - 16, window - 15, window, window + 1]
}

/// The texts and other files that Brotli's tests encode, and texts for the larger windows.
pub fn published(inputs: &Inputs) -> Result<Vec<Text>> {
    let directory = inputs.directory("brotli")?.join("tests/testdata");
    let mut texts = Vec::new();
    for entry in std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        let name = path.file_name().and_then(|name| name.to_str()).context("a name")?.to_string();
        if !name.contains(".compressed") {
            texts.push(Text { name, bytes: std::fs::read(&path)?, window: None });
        }
    }
    texts.sort_by(|a, b| a.name.cmp(&b.name));
    texts.extend((19..25).flat_map(around));
    Ok(texts)
}

const FORMATS: [(Format, &str); 5] = [
    (Format::Deflate, "deflate"),
    (Format::Zlib, "zlib"),
    (Format::Gzip, "gzip"),
    (Format::Brotli, "brotli"),
    (Format::BrotliLarge, "brotli-large"),
];

struct Setting {
    name: String,
    options: Map<String, Value>,
    has_dictionary: bool,
    flush: Option<&'static str>,
    /// Whether texts of a megabyte and more have it.
    is_for_large: bool,
}

impl Setting {
    fn of(name: impl Into<String>, options: &[(&str, usize)]) -> Setting {
        let options =
            options.iter().map(|(name, value)| ((*name).to_string(), Value::from(*value))).collect();
        Setting { name: name.into(), options, has_dictionary: false, flush: None, is_for_large: false }
    }

    fn for_large(self) -> Setting {
        Setting { is_for_large: true, ..self }
    }

    /// One for each kind of flush.
    fn flushed(kinds: &'static [&'static str], options: &[(&str, usize)]) -> Vec<Setting> {
        let of = |kind: &&'static str| {
            let name = kind.trim_start_matches("BROTLI_OPERATION_").trim_start_matches("Z_");
            let name = name.to_lowercase().replace('_', "-");
            Setting { flush: Some(kind), ..Setting::of(name, options) }
        };
        kinds.iter().map(of).collect()
    }
}

fn settings(format: Format) -> Vec<Setting> {
    let mut settings = match format {
        Format::Deflate | Format::Zlib | Format::Gzip => zlib_settings(),
        Format::Brotli => brotli_settings(),
        Format::BrotliLarge => large_settings(),
    };
    if format != Format::Gzip {
        let own: &[(&str, &str, usize)] = match format {
            Format::Deflate | Format::Zlib => {
                &[("dictionary", "level", 6), ("dictionary-level-1", "level", 1)]
            }
            _ => &[
                ("dictionary", "BROTLI_PARAM_QUALITY", 11),
                ("dictionary-quality-5", "BROTLI_PARAM_QUALITY", 5),
            ],
        };
        for (name, option, value) in own {
            let mut setting = Setting::of(*name, &[(option, *value)]);
            if format == Format::BrotliLarge {
                setting.options.insert("BROTLI_PARAM_LARGE_WINDOW".to_string(), Value::from(1));
            }
            settings.push(Setting { has_dictionary: true, ..setting });
        }
    }
    settings
}

/// Every level; every strategy with a level of each of zlib's three algorithms; every window and amount of memory; and every
/// kind of flush.
fn zlib_settings() -> Vec<Setting> {
    let levels = (0..10).map(|level| Setting::of(format!("level-{level}"), &[("level", level)]).for_large());
    let strategies = (1..5).flat_map(|strategy| {
        [1, 5, 9].map(|level| {
            let options = [("level", level), ("strategy", strategy)];
            Setting::of(format!("level-{level}-strategy-{strategy}"), &options)
        })
    });
    let windows = (9..15).map(|bits| Setting::of(format!("window-{bits}"), &[("windowBits", bits)]));
    let memory = (1..10).map(|level| Setting::of(format!("memory-{level}"), &[("memLevel", level)]));
    let flushes = Setting::flushed(&ZLIB_FLUSHES, &[("level", 6)]);
    levels.chain(strategies).chain(windows).chain(memory).chain(flushes).collect()
}

/// Every quality; and with one of those that look for repetitions, and one that weighs what they cost, every window and
/// block size, every kind of text, distances with every number of postfix bits, a size that is said before, and every
/// kind of flush.
fn brotli_settings() -> Vec<Setting> {
    let quality = |quality: usize| ("BROTLI_PARAM_QUALITY", quality);
    let qualities = (0..12).map(|q| Setting::of(format!("quality-{q}"), &[quality(q)]).for_large());
    let windows = (10..25)
        .map(|bits| Setting::of(format!("window-{bits}"), &[quality(5), ("BROTLI_PARAM_LGWIN", bits)]));
    let blocks = (16..25)
        .map(|bits| Setting::of(format!("block-{bits}"), &[quality(5), ("BROTLI_PARAM_LGBLOCK", bits)]));
    let modes = [(1, 5), (2, 5), (1, 10), (2, 10)].map(|(mode, q)| {
        Setting::of(format!("quality-{q}-mode-{mode}"), &[quality(q), ("BROTLI_PARAM_MODE", mode)])
    });
    let distances = (0..4).flat_map(|postfix| {
        [(0, 5), (15, 5), (15, 10)].map(|(direct, q)| {
            let options =
                [quality(q), ("BROTLI_PARAM_NPOSTFIX", postfix), ("BROTLI_PARAM_NDIRECT", direct << postfix)];
            Setting::of(format!("quality-{q}-postfix-{postfix}-direct-{}", direct << postfix), &options)
        })
    });
    let plain = [("BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING", 1), quality(5)];
    let plain = [Setting::of("no-context-modeling", &plain)];
    let hints = [(1, 5), (1 << 30, 5), (1 << 30, 9)].map(|(size, q)| {
        Setting::of(format!("quality-{q}-size-hint-{size}"), &[quality(q), ("BROTLI_PARAM_SIZE_HINT", size)])
    });
    let flushes = Setting::flushed(&BROTLI_FLUSHES, &[quality(5)]);
    let all = qualities.chain(windows).chain(blocks).chain(modes).chain(distances);
    all.chain(plain).chain(hints).chain(flushes).collect()
}

/// Large windows (RFC 9841 §6), as far as the reference decoder takes them.
fn large_settings() -> Vec<Setting> {
    let of = |(bits, quality): (usize, usize)| {
        let options = [
            ("BROTLI_PARAM_LARGE_WINDOW", 1),
            ("BROTLI_PARAM_LGWIN", bits),
            ("BROTLI_PARAM_QUALITY", quality),
        ];
        Setting::of(format!("quality-{quality}-window-{bits}"), &options).for_large()
    };
    [10, 16, 24, 25, 26, 27, 28, 29, 30].into_iter().flat_map(|bits| [(bits, 1), (bits, 9)]).map(of).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5, FR15: every setting is another one, and the texts are what their names say.
    #[test]
    fn settings_are_all_there_is() {
        let count = |format: Format| {
            let settings = settings(format);
            for (i, one) in settings.iter().enumerate() {
                let is_new = |other: &Setting| {
                    other.name != one.name
                        && (&other.options, other.has_dictionary, other.flush)
                            != (&one.options, one.has_dictionary, one.flush)
                };
                assert!(settings[..i].iter().all(is_new), "{}", one.name);
            }
            settings.len()
        };
        assert_eq!(FORMATS.map(|(format, _)| count(format)), [43, 43, 41, 60, 20]);
        let of_large = |format: Format| settings(format).iter().filter(|one| one.is_for_large).count();
        assert_eq!(FORMATS.map(|(format, _)| of_large(format)), [10, 10, 10, 12, 18]);
        for Text { name, bytes, window } in made(&Inputs::default()).unwrap() {
            let size = name.rsplit('-').next().and_then(|size| size.parse::<usize>().ok());
            if name.starts_with("again-after-") {
                let window = 1 << window.unwrap();
                assert_eq!((size, bytes.len()), (Some(window), window + 600), "{name}");
                for (i, distance) in distances(window).into_iter().enumerate() {
                    let first = &bytes[100 * i..][..40];
                    assert_eq!(first, &bytes[100 * i + distance..][..40], "{name}, {distance}");
                    // There is no other place that they could be copied from.
                    let places = bytes.windows(40).filter(|bytes| *bytes == first).count();
                    assert_eq!(places, 2, "{name}, {distance}");
                }
            } else if let Some(size) = size {
                assert!((size..size + 5).contains(&bytes.len()), "{name}: {}", bytes.len());
            }
        }
    }

    /// spec 062 FR5, spec 002 FR13: only the whole text is right, from all of the stream.
    #[test]
    fn another_output_is_no_pass() {
        let case = Case {
            id: "zlib/one-byte/level-6".to_string(),
            request: json!({ "format": "zlib", "data": "789c0300" }),
            expected: json!({ "size": 1, "crc32": 7 }),
        };
        let answer = json!({ "ended": "done", "used": 4, "seen": 4, "size": 1, "crc32": 7 });
        let passes = |field: &str, value: Value| {
            let mut answer = answer.clone();
            answer[field] = value;
            Encoders::of("encoders", made).judge(&case, &answer) == Verdict::pass()
        };
        assert!(passes("ended", json!("done")));
        assert!(!passes("ended", json!("needsInput")) && !passes("used", json!(3)));
        assert!(!passes("size", json!(2)) && !passes("crc32", json!(8)) && !passes("crc32", Value::Null));
    }
}
