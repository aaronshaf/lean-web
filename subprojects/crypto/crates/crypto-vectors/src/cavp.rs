//! NIST's vectors: the response files of the Cryptographic Algorithm Validation System.

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::files::{self, Found, Sorted, Use};
use crate::judge::{judge, no_result};
use crate::response::{self, Group};

pub struct Cavp;

/// What makes the cases of a file.
type Reader = fn(&File) -> Result<Vec<Case>>;

/// Who reads the files of a directory whose names end so.
const READ: &[(&str, &str, Reader)] = &[
    ("sha-bytes/", ".rsp", digests),
    ("sha-bytes/", "Monte.txt", steps),
    ("sha-bits/", ".rsp", digests),
    ("sha-bits/", "Monte.txt", steps),
    ("sha3-bytes/", ".rsp", digests),
    ("sha3-bits/", ".rsp", digests),
    ("shake-bytes/", ".rsp", outputs),
    ("shake-bits/", ".rsp", outputs),
    ("hmac/", ".rsp", macs),
    ("aes-kat/", ".rsp", aes),
    ("aes-mmt/", ".rsp", aes),
    ("aes-mct/", ".rsp", aes),
    ("gcm/", ".rsp", gcm),
    ("kw/", ".txt", key_wrap),
];

/// The files without a reader, by a directory and what stands in the name after it, and why. The first line that fits counts,
/// before `READ`.
const LEFT_OUT: &[(&str, &str, &str)] = &[
    ("", "Readme", "it says what the files are"),
    ("", "readme", "it says what the files are"),
    ("aes-", "CFB", "AES in CFB mode is not there yet (spec 063 FR19)"),
    ("aes-", "OFB", "AES in OFB mode is not there yet (spec 063 FR19)"),
    ("aes-kat/", ".html", "it says what the files are"),
    ("kw/", "KWP_", "key wrap with padding is not there yet (spec 063 FR19)"),
    ("kw/", "TKW_", "nothing in scope wraps keys with Triple DES as SP 800-38F does (spec 063 DEC-3)"),
    ("ecccdh/", "", "the curves are not there yet"),
    ("ecdsa/", "", "the curves are not there yet"),
    ("rsa/", "", "RSA is not there yet"),
    ("rsa-186-2/", "", "RSA is not there yet"),
];

fn what(name: &str) -> Option<Use<Reader>> {
    let fits = |start: &str, part: &str| name.strip_prefix(start).is_some_and(|rest| rest.contains(part));
    if let Some((_, _, why)) = LEFT_OUT.iter().find(|(start, part, _)| fits(start, part)) {
        return Some(Use::LeftOut(why));
    }
    let reads = |(start, end, _): &&(&str, &str, Reader)| name.starts_with(start) && name.ends_with(end);
    READ.iter().find(reads).map(|(_, _, reader)| Use::Read(*reader))
}

fn sorted(inputs: &Inputs) -> Result<Sorted<Reader>> {
    files::sort(inputs.directory("cavp")?, what)
}

impl Suite for Cavp {
    fn name(&self) -> &str {
        "cavp"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for found in sorted(inputs)?.read {
            let file = File::read(&found)?;
            cases.extend((found.reader)(&file).with_context(|| format!("in {}", found.name))?);
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, String)>> {
        Ok(sorted(inputs)?.left_out)
    }
}

/// A response file.
struct File {
    /// The directory and the file's name without its ending: how the cases of the file are called.
    id: String,
    name: String,
    groups: Vec<Group>,
}

impl File {
    fn read(found: &Found<Reader>) -> Result<File> {
        let directory = found.name.split('/').next().unwrap_or_default();
        let name = found.path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
        let groups = response::read(&found.path)?;
        ensure!(!groups.is_empty(), "nothing in {}", found.name);
        Ok(File { id: format!("{directory}/{name}"), name: name.to_string(), groups })
    }

    /// The case of a number.
    fn case(&self, i: usize, request: Value, expected: Value) -> Case {
        Case { id: format!("{}/{i}", self.id), request, expected }
    }
}

/// The hash function that a file is named for, as `SHA512_224LongMsg`.
fn hash(name: &str) -> Result<&'static str> {
    let names = [
        ("SHA1", "SHA-1"),
        ("SHA224", "SHA-224"),
        ("SHA256", "SHA-256"),
        ("SHA384", "SHA-384"),
        ("SHA512_224", "SHA-512/224"),
        ("SHA512_256", "SHA-512/256"),
        ("SHA512", "SHA-512"),
        ("SHA3_224", "SHA3-224"),
        ("SHA3_256", "SHA3-256"),
        ("SHA3_384", "SHA3-384"),
        ("SHA3_512", "SHA3-512"),
    ];
    let found = names.iter().find(|(start, _)| name.starts_with(start));
    found.map(|(_, name)| *name).with_context(|| format!("which hash function is `{name}`?"))
}

/// Messages and their digests, and digests of digests (SHAVS, 6; SHA3VS, 6.2).
fn digests(file: &File) -> Result<Vec<Case>> {
    let hash = hash(&file.name)?;
    let mut cases = Vec::new();
    if file.name.ends_with("Monte") {
        let mut seed = file.groups[0].get("Seed")?;
        for (i, group) in file.groups[1..].iter().enumerate() {
            let digest = group.get("MD")?;
            let request = json!({ "op": "digest chain", "hash": hash, "seed": seed });
            cases.push(file.case(i, request, json!({ "digest": digest })));
            seed = digest;
        }
        ensure!(cases.len() == 100, "{} checkpoints", cases.len());
    } else {
        for (i, group) in file.groups.iter().enumerate() {
            let length = group.number("Len")?;
            let request =
                json!({ "op": "digest", "hash": hash, "message": group.get("Msg")?, "length": length });
            cases.push(file.case(i, request, json!({ "digest": group.get("MD")? })));
        }
    }
    Ok(cases)
}

/// Some of the steps before the first checkpoints of the file with the same name: a message and its digest each.
fn steps(file: &File) -> Result<Vec<Case>> {
    let hash = hash(&file.name)?;
    let steps = file.groups.iter().filter(|group| group.has("MDi")).enumerate();
    let case = |(i, group): (usize, &Group)| -> Result<Case> {
        let request = json!({ "op": "digest", "hash": hash, "message": group.get("M")? });
        let mut case = file.case(i, request, json!({ "digest": group.get("MDi")? }));
        case.id = format!("{}-steps/{i}", file.id);
        Ok(case)
    };
    steps.map(case).collect()
}

/// The rightmost 16 bits of an output, as a number.
fn last_16_bits(hex: &str) -> Result<usize> {
    let last = hex.get(hex.len().saturating_sub(4)..).context("an output that is no hexadecimal number")?;
    Ok(usize::from_str_radix(last, 16)?)
}

/// Messages and outputs of any length (SHA3VS, 6.3).
fn outputs(file: &File) -> Result<Vec<Case>> {
    let function = if file.name.starts_with("SHAKE128") { "SHAKE128" } else { "SHAKE256" };
    let mut cases = Vec::new();
    if file.name.ends_with("Monte") {
        let least = file.groups[0].section("Minimum Output Length (bits)")?.parse::<usize>()?.div_ceil(8);
        let most = file.groups[0].section("Maximum Output Length (bits)")?.parse::<usize>()? / 8;
        let mut previous = file.groups[0].get("Msg")?;
        let mut size = most;
        for (i, group) in file.groups[1..].iter().enumerate() {
            let output = group.get("Output")?;
            let request = json!({ "op": "xof chain", "function": function, "seed": previous, "size": size,
                                  "least": least, "most": most });
            cases.push(file.case(i, request, json!({ "output": output })));
            previous = output;
            size = least + last_16_bits(output)? % (most - least + 1);
        }
        ensure!(cases.len() == 100, "{} checkpoints", cases.len());
        return Ok(cases);
    }
    for (i, group) in file.groups.iter().enumerate() {
        let bits =
            if group.has("Outputlen") { group.get("Outputlen")? } else { group.section("Outputlen")? };
        let bits: usize = bits.parse()?;
        let message = group.get("Msg")?;
        let length =
            if group.has("Len") { group.number("Len")? } else { group.section("Input Length")?.parse()? };
        let request =
            json!({ "op": "xof", "function": function, "message": message, "length": length, "bits": bits });
        cases.push(file.case(i, request, json!({ "output": group.get("Output")? })));
    }
    Ok(cases)
}

/// Keys, texts and their codes, of which only the first bytes are given (HMACVS, 5).
fn macs(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let hash = match group.section("L")? {
            "20" => "SHA-1",
            "28" => "SHA-224",
            "32" => "SHA-256",
            "48" => "SHA-384",
            "64" => "SHA-512",
            other => bail!("which hash function has digests of {other} bytes?"),
        };
        let request = json!({ "op": "hmac", "hash": hash, "key": group.get("Key")?, "text": group.get("Msg")?,
                              "bits": 8 * group.number("Tlen")? });
        cases.push(file.case(i, request, json!({ "mac": group.get("Mac")? })));
    }
    Ok(cases)
}

/// Blocks one by one and in CBC mode, encrypted and decrypted: known answers, longer texts, and the last text of 1,000
/// (AESAVS, 6).
fn aes(file: &File) -> Result<Vec<Case>> {
    let is_chain = file.name.contains("MCT");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let decrypt = match (group.is_under("ENCRYPT"), group.is_under("DECRYPT")) {
            (true, false) => false,
            (false, true) => true,
            _ => bail!("neither encryption nor decryption: {:?}", group.sections),
        };
        let (from, to) = if decrypt { ("CIPHERTEXT", "PLAINTEXT") } else { ("PLAINTEXT", "CIPHERTEXT") };
        let mut request =
            json!({ "op": "aes", "key": group.get("KEY")?, "text": group.get(from)?, "decrypt": decrypt });
        if file.name.starts_with("CBC") {
            request["op"] = json!("aes-cbc");
            request["iv"] = json!(group.get("IV")?);
        } else {
            ensure!(file.name.starts_with("ECB"), "which mode is `{}`?", file.name);
        }
        if is_chain {
            request["op"] = json!("aes chain");
        }
        cases.push(file.case(i, request, json!({ "text": group.get(to)? })));
    }
    Ok(cases)
}

/// Authenticated encryption, and decryption of texts of which some are not authentic (GCMVS, 6).
fn gcm(file: &File) -> Result<Vec<Case>> {
    let decrypt = file.name.starts_with("gcmDecrypt");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let size = group.section("Taglen")?.parse::<usize>()? / 8;
        let mut request = json!({ "op": "aes-gcm", "key": group.get("Key")?, "iv": group.get("IV")?,
                                  "aad": group.get("AAD")?, "tag size": size, "decrypt": decrypt });
        let expected = if decrypt {
            request["text"] = json!(group.get("CT")?);
            request["tag"] = json!(group.get("Tag")?);
            if group.has("FAIL") { no_result() } else { json!({ "text": group.get("PT")? }) }
        } else {
            request["text"] = json!(group.get("PT")?);
            json!({ "text": group.get("CT")?, "tag": group.get("Tag")? })
        };
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Key wrap, with the cipher and with its inverse as the function that wraps (KWVS, 6).
fn key_wrap(file: &File) -> Result<Vec<Case>> {
    let decrypt = file.name.starts_with("KW_AD");
    let inverse = file.name.ends_with("_inv");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let (from, to) = if decrypt { ("C", "P") } else { ("P", "C") };
        let request = json!({ "op": "aes-kw", "key": group.get("K")?, "text": group.get(from)?, "decrypt": decrypt,
                              "inverse": inverse });
        let expected = if group.has("FAIL") { no_result() } else { json!({ "text": group.get(to)? }) };
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}
