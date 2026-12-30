//! The cases that the Autobahn test suite has for compressed messages (RFC 7692), 12.* and 13.* (spec 062 FR12, FR15).
//!
//! It sends a thousand messages of a size, which the other side sends back, and each has to come back as it was. It does so as a client and as a
//! server, so each of its cases is two here. There is no socket: what both sides agree on is by the text (`negotiation`), Autobahn's messages are
//! compressed by zlib with the settings that Autobahn has, in the fragments that it makes, and those that come back are decompressed by zlib.

use std::path::PathBuf;
use std::sync::{Mutex, PoisonError};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Asked, Case, Inputs, Over, Program, Suite, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::case::{Hex, crc32};
use crate::driver::{Driver, ZLIB, unword, word};
use crate::vectors::read;

/// zlib's settings in Autobahn's library for WebSocket: `Z_DEFAULT_COMPRESSION`, `Z_DEFAULT_STRATEGY` and `DEFAULT_MEM_LEVEL`.
const SETTINGS: &str = "-1 0 8";

/// How many bytes of messages one question has, but for one message that is longer.
const BATCH: usize = 1 << 18;

const SERVER_NO: &str = "server_no_context_takeover";
const CLIENT_NO: &str = "client_no_context_takeover";
const SERVER_BITS: &str = "server_max_window_bits";
const CLIENT_BITS: &str = "client_max_window_bits";

/// The parameters of an offer or a response, as the Lean program has them.
type Parameters = Vec<(String, Option<String>)>;

/// What both sides agree on for the messages of one of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Agreement {
    bits: usize,
    no_takeover: bool,
}

#[derive(Default)]
pub struct Autobahn {
    /// zlib's driver, once the cases are read, and the ones that have nothing to do.
    program: Mutex<Option<Program>>,
    idle: Mutex<Vec<Driver>>,
}

impl Suite for Autobahn {
    fn name(&self) -> &str {
        "messages"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let own = inputs.directory("autobahn-testsuite")?.join("autobahntestsuite/autobahntestsuite");
        let program = ZLIB.build(inputs.directory("zlib-source")?)?;
        *self.program.lock().unwrap_or_else(PoisonError::into_inner) = Some(program);
        let tests = Tests::read(&read(&own.join("case/case12_x_x.py"))?)?;
        let mut cases = Vec::new();
        let mut add = |section: String, text: &Text, offers: &[Request], accepts: &[Request]| {
            for (i, size) in tests.sizes.iter().enumerate() {
                for role in ["server", "client"] {
                    cases.push(Case {
                        id: format!("{section}/{}/{role}", i + 1),
                        request: json!({
                            "file": own.join("testdata").join(&text.file), "binary": text.is_binary, "length": size.length,
                            "count": size.count, "fragment": size.fragment, "offers": offers, "accepts": accepts, "role": role,
                        }),
                        expected: Value::Null,
                    });
                }
            }
        };
        for (i, text) in tests.texts.iter().enumerate() {
            add(format!("12/{}", i + 1), text, &[Request::default()], &[Request::default()]);
        }
        let text = tests.texts.first().context("no text")?;
        for (i, (offers, accepts)) in tests.agreements.iter().enumerate() {
            add(format!("13/{}", i + 1), text, offers, accepts);
        }
        Ok(cases)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let test: Test = serde_json::from_value(case.request.clone()).context("a case")?;
        let waiting = self.idle.lock().unwrap_or_else(PoisonError::into_inner).pop();
        let mut zlib = match waiting {
            Some(zlib) => zlib,
            None => {
                let program = self.program.lock().unwrap_or_else(PoisonError::into_inner);
                Driver::new(program.clone().context("no cases are read")?)
            }
        };
        let verdict = test.run(program, &mut zlib)?;
        self.idle.lock().unwrap_or_else(PoisonError::into_inner).push(zlib);
        Ok(verdict)
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

/// What Autobahn's client asks of the server in an offer, or its server of the client in a response: whether each message begins with an empty
/// window, and how large the window is, or 0.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
struct Request {
    no_takeover: bool,
    bits: usize,
}

struct Text {
    file: String,
    is_binary: bool,
}

struct Size {
    length: usize,
    count: usize,
    fragment: usize,
}

/// What `case12_x_x.py` says: the sizes of messages, the texts, and the offers and answers of the cases 13.*.
struct Tests {
    sizes: Vec<Size>,
    texts: Vec<Text>,
    agreements: Vec<(Vec<Request>, Vec<Request>)>,
}

/// What is between two texts, after the first place where the first one is.
fn between<'a>(source: &'a str, from: &str, to: &str) -> Result<&'a str> {
    let (_, rest) = source.split_once(from).with_context(|| format!("no `{from}`"))?;
    Ok(rest.split_once(to).with_context(|| format!("no `{to}` after `{from}`"))?.0)
}

/// A constant of Python's.
fn truth(word: &str) -> Result<bool> {
    match word.trim() {
        "True" => Ok(true),
        "False" => Ok(false),
        other => bail!("`{other}` is neither True nor False"),
    }
}

impl Tests {
    fn read(source: &str) -> Result<Tests> {
        let size = |line: &str| -> Result<Size> {
            let numbers = between(line, "(", ")")?.split(',').map(|n| n.trim().parse());
            let numbers: Vec<usize> = numbers.collect::<Result<_, _>>()?;
            let [length, count, _, fragment] = numbers[..] else { bail!("`{line}` is no size") };
            Ok(Size { length, count, fragment })
        };
        let text = |key: &str| -> Result<Text> {
            let of = between(source, &format!("{}:", key.trim()), "}")?;
            let is_binary = truth(between(of, "'binary': ", "\n")?)?;
            Ok(Text { file: between(of, "'file': '", "'")?.to_string(), is_binary })
        };
        // `(accept3, [PerMessageDeflateOffer(requestNoContextTakeover = False, requestMaxWindowBits = 9)]),`
        let agreement = |line: &str| -> Result<(Vec<Request>, Vec<Request>)> {
            let (accept, offers) =
                line.trim().trim_start_matches('(').split_once(", [").context("no offers")?;
            let offers = offers.split("PerMessageDeflateOffer(").skip(1).map(|offer| {
                let named = offer.split_once(')').context("an offer without its end")?.0;
                let mut request = Request::default();
                for (name, value) in named.split(',').filter_map(|named| named.split_once('=')) {
                    match name.trim() {
                        "requestNoContextTakeover" => request.no_takeover = truth(value)?,
                        "requestMaxWindowBits" => request.bits = value.trim().parse()?,
                        name => bail!("no parameter `{name}`"),
                    }
                }
                Ok(request)
            });
            // What it accepts, in the order in which it asks, is in the line of text below its name.
            let said = between(source, &format!("def {accept}(self, offers):"), "]\n")?;
            let (_, said) = said.split_once("): [").context("no list of what it accepts")?;
            let accepts = said.split('(').skip(1).map(|one| {
                let (no_takeover, bits) =
                    one.split_once(')').and_then(|(one, _)| one.split_once(',')).context("no pair")?;
                Ok(Request { no_takeover: truth(no_takeover)?, bits: bits.trim().parse()? })
            });
            Ok((offers.collect::<Result<_>>()?, accepts.collect::<Result<_>>()?))
        };
        let sizes = between(source, "MSG_SIZES = [\n", "\n]")?.lines().filter(|line| line.contains('('));
        let texts = between(source, "WS_COMPRESSION_TESTDATA_KEYS = [", "]")?.split(',');
        let agreements = between(source, "DEFLATE_PARAMS = [\n", "\n]\n")?.lines();
        let tests = Tests {
            sizes: sizes.map(size).collect::<Result<_>>()?,
            texts: texts.map(text).collect::<Result<_>>()?,
            agreements: agreements.map(agreement).collect::<Result<_>>()?,
        };
        let has_all =
            tests.agreements.iter().all(|(offers, accepts)| !offers.is_empty() && !accepts.is_empty());
        ensure!(
            !tests.sizes.is_empty() && !tests.agreements.is_empty() && has_all,
            "no sizes, or no agreements"
        );
        Ok(tests)
    }
}

/// One of the cases, with one of the two sides here.
#[derive(Debug, Deserialize)]
struct Test {
    file: PathBuf,
    binary: bool,
    length: usize,
    count: usize,
    fragment: usize,
    offers: Vec<Request>,
    accepts: Vec<Request>,
    /// `server` or `client`: what is tested, so Autobahn is the other one.
    role: String,
}

impl Test {
    /// The messages, one after the other out of the text and from its start again: by characters for a text, and by bytes otherwise.
    fn messages(&self) -> Result<Vec<Vec<u8>>> {
        let data = std::fs::read(&self.file).with_context(|| format!("reading {}", self.file.display()))?;
        // Where each of them begins, and the end.
        let starts: Vec<usize> = if self.binary {
            (0..=data.len()).collect()
        } else {
            let text = std::str::from_utf8(&data)?;
            text.char_indices().map(|(at, _)| at).chain([text.len()]).collect()
        };
        let size = starts.len() - 1;
        ensure!(self.length < size, "a message is longer than the text");
        let mut from = 0;
        let mut message = || {
            let to = (from + self.length) % size;
            let message = match to > from {
                true => data[starts[from]..starts[to]].to_vec(),
                false => [&data[starts[from]..], &data[..starts[to]]].concat(),
            };
            from = to;
            message
        };
        Ok((0..self.count).map(|_| message()).collect())
    }

    /// What Autobahn's client sends as an offer, by its library.
    fn offer(request: Request) -> Parameters {
        let mut offer = vec![(CLIENT_NO.to_string(), None), (CLIENT_BITS.to_string(), None)];
        if request.no_takeover {
            offer.push((SERVER_NO.to_string(), None));
        }
        if request.bits != 0 {
            offer.push((SERVER_BITS.to_string(), Some(request.bits.to_string())));
        }
        offer
    }

    /// What Autobahn's server answers: what it asks of the client.
    fn response(request: Request) -> Parameters {
        let mut response = Vec::new();
        if request.no_takeover {
            response.push((CLIENT_NO.to_string(), None));
        }
        if request.bits != 0 {
            response.push((CLIENT_BITS.to_string(), Some(request.bits.to_string())));
        }
        response
    }

    /// What is agreed on for the server's messages and for the client's. Autobahn takes the first offer that is accepted, and a server here accepts
    /// the first one; a client here offers all that a server may ask for, so Autobahn's asks for what it would like most.
    fn agreed(&self, program: &mut Asked<'_>) -> Result<(Agreement, Agreement), Over> {
        let (offer, response) = if self.role == "server" {
            let offer = Test::offer(*self.offers.first().context("no offer")?);
            let answer = program.ask(&json!({ "format": "negotiation", "offer": offer }))?;
            let response: Parameters = serde_json::from_value(answer["answer"].clone())
                .with_context(|| format!("{offer:?} is answered with {answer}"))?;
            (offer, response)
        } else {
            let offer = vec![(CLIENT_NO.to_string(), None), (CLIENT_BITS.to_string(), None)];
            (offer, Test::response(*self.accepts.first().context("nothing is accepted")?))
        };
        let agreed =
            program.ask(&json!({ "format": "negotiation", "offer": offer, "response": response }))?;
        let both: [Agreement; 2] = serde_json::from_value(agreed["agreed"].clone())
            .with_context(|| format!("{response:?} is answered with {agreed}"))?;
        Ok((both[0], both[1]))
    }

    fn run(&self, program: &mut Asked<'_>, zlib: &mut Driver) -> Result<Verdict, Over> {
        let (server, client) = self.agreed(program)?;
        let (own, theirs) = if self.role == "server" { (server, client) } else { (client, server) };
        // zlib has no window of 8 bits to write with, and nobody asks for one here.
        if theirs.bits < 9 {
            return Err(anyhow::anyhow!("a window that zlib cannot write with").into());
        }
        let mut opening = format!("deflate {} {} {SETTINGS}", theirs.bits, u8::from(theirs.no_takeover));
        let (mut past, mut before) = (String::new(), Vec::new());
        let messages = self.messages()?;
        let mut rest = &messages[..];
        while !rest.is_empty() {
            let mut size = 0;
            let is_near = |message: &&Vec<u8>| {
                size += message.len();
                size <= BATCH || size == message.len()
            };
            let (batch, others) = rest.split_at(rest.iter().take_while(is_near).count());
            let sent: Vec<String> = batch.iter().map(|message| word(message)).collect();
            let payloads = zlib.ask(&format!("{opening} {}", sent.join(" ")))?;
            opening = "deflate-more".to_string();
            let payloads: Vec<Vec<Hex>> = payloads
                .split(' ')
                .map(|payload| Ok(self.fragments(&unword(payload)?)))
                .collect::<Result<_>>()?;
            if payloads.len() != batch.len() {
                return Err(anyhow::anyhow!(
                    "zlib has {} payloads for {} messages",
                    payloads.len(),
                    batch.len()
                )
                .into());
            }
            let answer = program.ask(&json!({
                "format": "messages", "bits": theirs.bits, "noTakeover": theirs.no_takeover, "past": past, "payloads": payloads,
            }))?;
            let expected =
                batch.iter().map(|m| json!({ "ended": "done", "size": m.len(), "crc32": crc32(m) }));
            if answer["messages"] != Value::Array(expected.collect()) {
                return Ok(Verdict::fail("a message is read as another one"));
            }
            past = answer["past"].as_str().context("no window")?.to_string();
            let answer = program.ask(&json!({
                "format": "compress-messages", "bits": own.bits, "noTakeover": own.no_takeover,
                "inputs": batch.iter().map(|message| Hex(message.clone())).collect::<Vec<_>>(),
            }))?;
            let payloads: Vec<Hex> =
                serde_json::from_value(answer["payloads"].clone()).context("no payloads")?;
            let payloads: Vec<String> = payloads.iter().map(|Hex(payload)| word(payload)).collect();
            let agreement = format!("{} {} {}", own.bits, u8::from(own.no_takeover), word(&before));
            let echoes = zlib.ask(&format!("inflate {agreement} {}", payloads.join(" ")))?;
            let expected: Vec<String> = sent.iter().map(|message| format!("done {message}")).collect();
            if echoes != expected.join("|") {
                return Ok(Verdict::fail("a message comes back as another one"));
            }
            before.extend(batch.concat());
            before.drain(..before.len().saturating_sub(1 << own.bits));
            rest = others;
        }
        Ok(Verdict::pass())
    }

    /// A payload in the fragments that Autobahn makes, or whole.
    fn fragments(&self, payload: &[u8]) -> Vec<Hex> {
        match self.fragment {
            0 => vec![Hex(payload.to_vec())],
            size => payload.chunks(size).map(|part| Hex(part.to_vec())).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    /// The published cases, if they are there.
    fn published() -> Option<String> {
        let versions = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../external/autobahn-testsuite");
        let version = std::fs::read_dir(versions).ok()?.flatten().find(|entry| entry.path().is_dir())?;
        let file = version.path().join("autobahntestsuite/autobahntestsuite/case/case12_x_x.py");
        std::fs::read_to_string(file).ok()
    }

    const fn request(no_takeover: bool, bits: usize) -> Request {
        Request { no_takeover, bits }
    }

    /// spec 062 FR15: the cases are those that the published file makes: five texts and seven agreements, each with 18 sizes.
    #[test]
    fn cases_are_read_as_python_has_them() {
        let Some(source) = published() else { return };
        let tests = Tests::read(&source).unwrap();
        assert_eq!((tests.sizes.len(), tests.texts.len(), tests.agreements.len()), (18, 5, 7));
        assert!(tests.sizes.iter().all(|size| size.count == 1_000));
        assert_eq!(
            (tests.sizes[0].length, tests.sizes[17].length, tests.sizes[17].fragment),
            (16, 131_072, 32_768)
        );
        let texts: Vec<(&str, bool)> =
            tests.texts.iter().map(|text| (text.file.as_str(), text.is_binary)).collect();
        assert_eq!(texts[..2], [("data1.json", false), ("lena512.bmp", true)]);
        assert_eq!(tests.agreements[0], (vec![request(false, 0)], vec![request(false, 0)]));
        assert_eq!(tests.agreements[3], (vec![request(false, 15)], vec![request(false, 15)]));
        assert_eq!(tests.agreements[4], (vec![request(true, 9)], vec![request(true, 9)]));
        let all = vec![request(true, 9), request(true, 0), request(false, 0)];
        assert_eq!(tests.agreements[6], (all.clone(), all));
    }

    /// spec 062 FR12, FR15: an offer and a response have the parameters that Autobahn's library writes for them.
    #[test]
    fn offers_have_the_parameters_of_autobahn() {
        let names = |parameters: Parameters| -> Vec<String> {
            parameters
                .into_iter()
                .map(|(name, value)| name + &value.map_or(String::new(), |value| format!("={value}")))
                .collect()
        };
        assert_eq!(
            names(Test::offer(request(true, 9))),
            [CLIENT_NO, CLIENT_BITS, SERVER_NO, "server_max_window_bits=9"]
        );
        assert_eq!(names(Test::offer(request(false, 0))), [CLIENT_NO, CLIENT_BITS]);
        assert_eq!(names(Test::response(request(true, 15))), [CLIENT_NO, "client_max_window_bits=15"]);
        assert!(Test::response(request(false, 0)).is_empty());
    }

    /// spec 062 FR15: a message begins where the one before it ended, and goes on at the start of the text; characters count, not bytes.
    #[test]
    fn messages_go_around_the_text() {
        let file = std::env::temp_dir().join(format!("lean-web-messages-{}", std::process::id()));
        std::fs::write(&file, "aéc".as_bytes()).unwrap();
        let mut test = Test {
            file: file.clone(),
            binary: false,
            length: 2,
            count: 2,
            fragment: 2,
            offers: Vec::new(),
            accepts: Vec::new(),
            role: "server".into(),
        };
        assert_eq!(test.messages().unwrap(), ["aé".as_bytes(), b"ca"]);
        test.binary = true;
        assert_eq!(test.messages().unwrap(), [&[b'a', 0xc3][..], &[0xa9, b'c'][..]]);
        std::fs::remove_file(&file).unwrap();
        assert_eq!(test.fragments(&[1, 2, 3]), [Hex(vec![1, 2]), Hex(vec![3])]);
        test.fragment = 0;
        assert_eq!(test.fragments(&[1, 2, 3]), [Hex(vec![1, 2, 3])]);
    }
}
