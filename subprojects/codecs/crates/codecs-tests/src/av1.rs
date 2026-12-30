//! `codecs/av1`: streams that others publish with the MD5 of what they decode to (spec 068 FR19), decoded by the program that is made of AV1's specification.
//!
//! dav1d's test data has streams of its own, those of libaom and six of Argon's. Its files `meson.build` say what is decoded of each, and how. The
//! sums are those of libaom's decoder without film grain, and of dav1d's with it. Streams that were found by changing bytes until dav1d failed
//! have no sum: a decoder has to come to an end that has a name.
//!
//! The cases of `tests/profiles/av1-spec/` are here too (spec 004 FR20): streams for which decoders do otherwise than the text, each with the sum
//! that the text gives and that of the decoders.

use std::borrow::Cow;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, GIVEN, Given, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value as Json, json};

use crate::ivf;
use crate::meson::{self, Test, Value};

pub struct Av1;

const DAV1D: &str = "dav1d-test-data";

/// The cases of the whole project about AV1, from the directory of this sub-project's tests.
const PROFILES: &str = "../../../tests/profiles/av1-spec";

/// The program that decodes a stream and compares its sum, and those that only decode, for whoever looks for faults in it.
const DECODER: &str = "dav1d";
const FUZZERS: [&str; 2] = ["dav1d_fuzzer", "dav1d_fuzzer_mt"];

/// The most samples of a frame that those take: theirs is four times as many, which are hours here.
const SAMPLES: u64 = 2048 * 2048;

/// An option of dav1d alone, for frames that it does not decode at all: `intra`, `reference`, `key`.
const OF_A_TYPE: &str = "--decodeframetype";

/// Streams that ask for variables before anything has set them: `OrderHints` the one, and `RefFrameId` the other.
const FIRST: [&str; 2] = ["dav1d/12-bit/argon/test15240", "dav1d/10-bit/argon/test5606_grain"];

impl Suite for Av1 {
    fn name(&self) -> &str {
        "av1"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.directory(DAV1D)?;
        let of = |own: &Test| {
            Ok(case(own)?.map(|(id, mut request, sum)| {
                request["file"] = json!(root.join(request["file"].as_str().unwrap_or_default()));
                Case { id, request, expected: json!({ "md5": sum }) }
            }))
        };
        let mut all: Vec<Case> =
            tests(inputs)?.iter().filter_map(|own| of(own).transpose()).collect::<Result<_>>()?;
        let again: Vec<Case> =
            all.iter().filter(|own| FIRST.contains(&&*own.id)).map(with_other_first_values).collect();
        ensure!(again.len() == FIRST.len(), "a stream for the first values of variables is gone");
        all.extend(again);
        all.extend(of_profiles(&inputs.own().join(PROFILES))?);
        Ok(all)
    }

    /// The stream itself, in the pieces in which its container has it.
    fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
        let Some(path) = case.request["file"].as_str() else { return Ok(Cow::Borrowed(case)) };
        let data = std::fs::read(path).with_context(|| format!("reading {path}"))?;
        let is_whole = !case.expected["md5"].is_null();
        let mut request = case.request.clone();
        let (pieces, framing) = match path.ends_with(".obu") {
            true => (vec![&data[..]], framing(&data)),
            false if is_whole => {
                ensure!(ivf::codec(&data)? == "AV01", "{path} has another codec");
                (ivf::pieces(&data).with_context(|| path.to_string())?, "plain")
            }
            false => (ivf::pieces_of_anything(&data), "plain"),
        };
        request["framing"] = json!(framing);
        request["pieces"] = pieces.into_iter().map(hexadecimal).collect();
        request.as_object_mut().context("a request")?.remove("file");
        Ok(Cow::Owned(Case { id: case.id.clone(), request, expected: case.expected.clone() }))
    }

    fn judge(&self, case: &Case, answer: &Json) -> Verdict {
        let Some(ended) = answer["ended"].as_str() else { return Verdict::fail("no answer") };
        let Some(sum) = case.expected["md5"].as_str() else {
            // Whatever is in the bytes, the end has a name.
            return Verdict::pass();
        };
        if ended != "done" {
            return Verdict::fail(format!("ends with {ended}"));
        }
        if answer["md5"] == sum { Verdict::pass() } else { Verdict::fail("other samples") }
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let mut all = Vec::new();
        for own in tests(inputs)? {
            if case(&own)?.is_none() {
                let why = "it is about an option of dav1d, to decode only frames of one type";
                all.push((name(&own)?, Cause::left_out(why, Some(NO_TEST))));
            }
        }
        Ok(all)
    }
}

/// The same stream, with other numbers where the text gives a variable no first value: nobody can see them (docs/spec-issues/av1-first-values.md).
fn with_other_first_values(own: &Case) -> Case {
    let mut request = own.request.clone();
    request["first"] = json!(5);
    Case { id: own.id.replacen("dav1d/", "first/", 1), request, expected: own.expected.clone() }
}

/// The cases of `tests/profiles/`, each once for a profile: `av1 <stream>`, and `done <sum>` for each. What is asked is by the rules of the text or by
/// those of the libraries.
fn of_profiles(folder: &Path) -> Result<Vec<Case>> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
        ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
        let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.to_string())?;
        all.extend(of_given(name, &given).with_context(|| name.to_string())?);
    }
    Ok(all)
}

fn of_given(name: &str, given: &Given) -> Result<Vec<Case>> {
    let stream = given.input.strip_prefix("av1 ").context("no stream")?;
    let mut all = Vec::new();
    for (profile, gives) in &given.gives {
        let rules = match &**profile {
            "standard" => "text",
            "dav1d" | "libaom" => "libraries",
            other => bail!("nobody knows the profile `{other}`"),
        };
        let [line] = &gives[..] else { bail!("{profile} gives more than a line") };
        let sum = line.strip_prefix("done ").with_context(|| format!("`{line}` has no sum"))?;
        all.push(Case {
            id: format!("profiles/{name}/{profile}"),
            request: json!({ "codec": "av1", "pieces": [stream], "grain": false, "rules": rules }),
            expected: json!({ "md5": sum }),
        });
    }
    Ok(all)
}

fn tests(inputs: &Inputs) -> Result<Vec<Test>> {
    let program = |name: &str| Value::Program(name.to_string());
    let depths = ["8", "16"].map(|own| Value::Text(own.into())).to_vec();
    let mut variables = vec![
        ("dav1d_bitdepths", Value::List(depths)),
        ("enable_tools", Value::Flag(true)),
        ("enable_seek_stress", Value::Flag(false)),
        ("dav1d_fuzzer_sources", Value::Flag(true)),
        (DECODER, program(DECODER)),
    ];
    variables.extend(FUZZERS.map(|name| (name, program(name))));
    meson::tests(inputs.directory(DAV1D)?, &variables)
}

/// `dav1d/8-bit/size/av1-1-b8-01-size-16x16`: by the directory of its file, for a test has that of the list with it. One with film grain has the name of
/// the one without.
fn name(own: &Test) -> Result<String> {
    let path =
        own.arguments.iter().find_map(|one| if let Value::File(path) = one { Some(path) } else { None });
    let directory = path.context("no file")?.rsplit_once('/').map_or("", |(directory, _)| directory);
    let grain = if texts(own).any(|one| one == "--filmgrain") { "_grain" } else { "" };
    Ok(format!("dav1d/{directory}/{}{grain}", own.name))
}

fn texts(own: &Test) -> impl Iterator<Item = &str> {
    own.arguments.iter().filter_map(|one| if let Value::Text(text) = one { Some(&**text) } else { None })
}

/// The name of a test, what is asked and the sum; nothing for one that is left out.
fn case(own: &Test) -> Result<Option<(String, Json, Option<String>)>> {
    let name = name(own)?;
    let mut request = json!({ "codec": "av1", "grain": false, "rules": "libraries" });
    let mut sum = None;
    if FUZZERS.contains(&&*own.program) {
        let [Value::File(path)] = &own.arguments[..] else { bail!("{name}: {:?}", own.arguments) };
        request["file"] = json!(path);
        request["samples"] = json!(SAMPLES);
        return Ok(Some((name, request, sum)));
    }
    ensure!(own.program == DECODER, "{name}: what does `{}` do?", own.program);
    // It gives the frames of all layers unless it is told otherwise.
    request["layers"] = json!("all");
    let mut all = own.arguments.iter();
    while let Some(option) = all.next() {
        let Value::Text(option) = option else { bail!("{name}: {option:?}") };
        if option == "-q" {
            continue;
        }
        if let Some((option, value)) = option.split_once('=') {
            ensure!(option == "--limit", "{name}: `{option}`");
            request["frames"] = json!(value.parse::<u64>()?);
            continue;
        }
        let value = all.next().with_context(|| format!("{name}: `{option}` without a value"))?;
        match (&**option, value) {
            ("-i", Value::File(path)) => request["file"] = json!(path),
            ("--threads", _) => {}
            ("--verify", Value::Text(own)) => sum = Some(own.clone()),
            ("--alllayers", Value::Text(own)) => {
                request["layers"] = json!(if own == "0" { "highest" } else { "all" });
            }
            ("--oppoint", Value::Text(own)) => request["point"] = json!(own.parse::<u64>()?),
            ("--filmgrain", Value::Text(own)) => request["grain"] = json!(own != "0"),
            (OF_A_TYPE, _) => return Ok(None),
            _ => bail!("{name}: `{option}`"),
        }
    }
    ensure!(sum.is_some() && !request["file"].is_null(), "{name}: no file or no sum");
    Ok(Some((name, request, sum)))
}

/// Whether OBUs stand one after the other, or in units with their lengths (Annex B). Both begin with a temporal delimiter, whose header has its size of
/// zero in one and its own length before it in the other.
fn framing(data: &[u8]) -> &'static str {
    if data.starts_with(&[0x12, 0x00]) { "plain" } else { "delimited" }
}

fn hexadecimal(data: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut all = String::with_capacity(2 * data.len());
    for byte in data {
        let _ = write!(all, "{byte:02x}");
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(own: &str) -> Value {
        Value::Text(own.into())
    }

    /// spec 068 FR19: a test of dav1d is asked for as dav1d is told, one without a sum only has to end, and what is not known is refused.
    #[test]
    fn tests_of_dav1d_are_cases() {
        let test = |program: &str, arguments: Vec<Value>| Test {
            name: "x".into(),
            program: program.into(),
            arguments,
        };
        let file = Value::File("8-bit/a/x.ivf".into());
        let plain = vec![
            text("-q"),
            text("--threads"),
            text("1"),
            text("-i"),
            file.clone(),
            text("--verify"),
            text("12"),
        ];
        let (id, request, sum) = case(&test(DECODER, plain.clone())).unwrap().unwrap();
        assert_eq!((&*id, sum.as_deref()), ("dav1d/8-bit/a/x", Some("12")));
        let own = json!({ "codec": "av1", "file": "8-bit/a/x.ivf", "grain": false, "layers": "all", "rules": "libraries" });
        assert_eq!(request, own);
        let more = ["--alllayers", "0", "--oppoint", "2", "--filmgrain", "1", "--limit=3"].map(text);
        let (id, request, _) =
            case(&test(DECODER, [plain.clone(), more.to_vec()].concat())).unwrap().unwrap();
        assert_eq!(id, "dav1d/8-bit/a/x_grain");
        let own = (&request["layers"], &request["point"], &request["grain"]);
        assert_eq!(own, (&json!("highest"), &json!(2), &json!(true)));
        assert_eq!(request["frames"], 3);
        let of_a_type = [plain.clone(), vec![text(OF_A_TYPE), text("key")]].concat();
        assert_eq!(case(&test(DECODER, of_a_type)).unwrap(), None);
        assert!(case(&test(DECODER, [plain, vec![text("--other"), text("1")]].concat())).is_err());
        assert!(case(&test(DECODER, vec![text("-i"), file.clone()])).is_err());
        let (_, request, sum) = case(&test(FUZZERS[0], vec![file])).unwrap().unwrap();
        assert_eq!((&request["samples"], sum), (&json!(SAMPLES), None));
        assert_eq!((framing(&[0x12, 0, 0x0A]), framing(&[0x12, 0x10, 1])), ("plain", "delimited"));
        assert_eq!(hexadecimal(&[0, 0xAF]), "00af");
    }

    /// spec 068 FR19: a case for the profiles is asked once for each, by the text's rules or by those of the libraries (spec 004 FR20).
    #[test]
    fn profiles_have_their_rules() {
        let read = |gives: &str| {
            of_given("x", &Given::read(&format!("# About it.\n\nav1 1200\n\n{gives}\n")).unwrap())
        };
        let all = read("standard:\ndone 12\ndav1d, libaom:\ndone 34").unwrap();
        let own: Vec<_> =
            all.iter().map(|own| (&*own.id, &own.request["rules"], &own.expected["md5"])).collect();
        let (text, libraries) = (json!("text"), json!("libraries"));
        let (one, two) = (json!("12"), json!("34"));
        assert_eq!(
            own,
            [
                ("profiles/x/dav1d", &libraries, &two),
                ("profiles/x/libaom", &libraries, &two),
                ("profiles/x/standard", &text, &one)
            ]
        );
        assert!(read("standard:\nerror").is_err());
        assert!(read("another:\ndone 12").is_err());
    }

    /// spec 068 FR19: any end is right for a stream that nobody promises to be one, and the sum counts only when all is decoded.
    #[test]
    fn ends_are_judged() {
        let case = |sum: Json| Case { id: "x".into(), request: json!({}), expected: json!({ "md5": sum }) };
        let judge = |sum: Json, answer: Json| Av1.judge(&case(sum), &answer).why;
        assert_eq!(judge(json!("12"), json!({ "ended": "done", "md5": "12" })), "");
        assert_eq!(judge(json!("12"), json!({ "ended": "done", "md5": "13" })), "other samples");
        assert_eq!(judge(json!("12"), json!({ "ended": "needsInput", "md5": "12" })), "ends with needsInput");
        assert_eq!(judge(Json::Null, json!({ "ended": "error.undefined.x" })), "");
        assert_eq!(judge(Json::Null, json!({})), "no answer");
    }
}
