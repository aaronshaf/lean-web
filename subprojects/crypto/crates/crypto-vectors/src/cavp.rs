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
    ("ecdsa/", "KeyPair.rsp", ec_key_pairs),
    ("ecdsa/", "PKV.rsp", ec_public_keys),
    ("ecdsa/", "SigGen.txt", ecdsa_signatures),
    ("ecdsa/", "SigGen_TruncatedSHAs.txt", ecdsa_signatures),
    ("ecdsa/", "SigGen.rsp", ecdsa_verify),
    ("ecdsa/", "SigGen_TruncatedSHAs.rsp", ecdsa_verify),
    ("ecdsa/", "SigVer.rsp", ecdsa_verify),
    ("ecdsa/", "SigVer_TruncatedSHAs.rsp", ecdsa_verify),
    ("ecccdh/", ".txt", ecc_cdh),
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

/// A number in hexadecimal digits, as the runner answers it: without zeros in front.
pub fn number(hex: &str) -> String {
    let digits = hex.trim_start_matches('0').to_ascii_lowercase();
    if digits.is_empty() { "0".to_string() } else { digits }
}

/// Hexadecimal digits in pairs, as the runner reads bytes: one zero in front of an odd number of them.
pub fn even(hex: &str) -> String {
    if hex.len() % 2 == 1 { format!("0{hex}") } else { hex.to_string() }
}

/// The groups of a file of ECDSA. Some files have a line that lists their sections before the first one, without `#` and
/// without `=`: it is no group. Any other group outside a section is an error.
fn ecdsa_groups(file: &File) -> Result<Vec<&Group>> {
    let mut groups = Vec::new();
    for group in &file.groups {
        if group.sections.is_empty() {
            let is_list = group.values.len() == 1
                && group.values.iter().all(|(name, value)| value.is_empty() && name.contains(",SHA-"));
            ensure!(is_list, "a group outside a section: {:?}", group.values);
        } else {
            groups.push(group);
        }
    }
    Ok(groups)
}

/// The curve and the hash function of a group of NIST's files of ECDSA, from a section such as `P-256,SHA-512224`.
fn curve_and_hash(group: &Group) -> Result<(&str, Option<&'static str>)> {
    let section = group.sections.first().context("no section with the curve")?;
    let (curve, hash) = match section.split_once(',') {
        Some((curve, hash)) => (curve, Some(hash)),
        None => (section.as_str(), None),
    };
    let hash = match hash {
        None => None,
        Some("SHA-1") => Some("SHA-1"),
        Some("SHA-224") => Some("SHA-224"),
        Some("SHA-256") => Some("SHA-256"),
        Some("SHA-384") => Some("SHA-384"),
        Some("SHA-512") => Some("SHA-512"),
        Some("SHA-512224") => Some("SHA-512/224"),
        Some("SHA-512256") => Some("SHA-512/256"),
        Some(other) => bail!("which hash function is `{other}`?"),
    };
    Ok((curve, hash))
}

/// The public keys of private keys (FIPS 186-4, B.4.2).
fn ec_key_pairs(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().filter(|group| group.has("d")).enumerate() {
        let (curve, _) = curve_and_hash(group)?;
        let request = json!({ "op": "ec public key", "curve": curve, "d": even(group.get("d")?) });
        let expected = json!({ "x": number(group.get("Qx")?), "y": number(group.get("Qy")?) });
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Whether public keys are valid (SEC 1, 3.2.2.1), as `Result` says: P, or F with why.
fn ec_public_keys(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, _) = curve_and_hash(group)?;
        let request = json!({ "op": "ec check", "curve": curve, "x": even(group.get("Qx")?), "y": even(group.get("Qy")?) });
        cases.push(file.case(i, request, json!({ "valid": passes(group)? })));
    }
    Ok(cases)
}

/// Whether `Result` says that a test passes.
fn passes(group: &Group) -> Result<bool> {
    match group.get("Result")?.chars().next() {
        Some('P') => Ok(true),
        Some('F') => Ok(false),
        _ => bail!("a result {:?}", group.get("Result")?),
    }
}

/// Signatures with the private key and the number k that the file gives (FIPS 186-5, 6.4.1).
fn ecdsa_signatures(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, hash) = curve_and_hash(group)?;
        let request = json!({ "op": "ecdsa sign", "curve": curve, "hash": hash.context("no hash function")?,
                              "d": even(group.get("d")?), "k": even(group.get("k")?), "message": group.get("Msg")? });
        cases.push(file.case(
            i,
            request,
            json!({ "r": number(group.get("R")?), "s": number(group.get("S")?) }),
        ));
    }
    Ok(cases)
}

/// Whether signatures are right (FIPS 186-5, 6.4.2): those of the files of signing all are, the others say so in `Result`.
fn ecdsa_verify(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, hash) = curve_and_hash(group)?;
        let request = json!({ "op": "ecdsa verify", "curve": curve, "hash": hash.context("no hash function")?,
                              "x": even(group.get("Qx")?), "y": even(group.get("Qy")?), "message": group.get("Msg")?,
                              "r": even(group.get("R")?), "s": even(group.get("S")?) });
        let valid = if group.has("Result") { passes(group)? } else { true };
        let mut case = file.case(i, request, json!({ "valid": valid }));
        // The signatures of the files of signing are those of the files of the same name with `k`, which `ecdsa_signatures`
        // reads.
        if file.name.starts_with("SigGen") {
            case.id = format!("{}/verify", case.id);
        }
        cases.push(case);
    }
    Ok(cases)
}

/// Shared secrets of ECDH (SEC 1, 3.3.1), and the public keys of the private keys that compute them.
fn ecc_cdh(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, _) = curve_and_hash(group)?;
        let d = even(group.get("dIUT")?);
        let request = json!({ "op": "ecdh", "curve": curve, "d": d, "x": even(group.get("QCAVSx")?),
                              "y": even(group.get("QCAVSy")?) });
        cases.push(file.case(i, request, json!({ "secret": group.get("ZIUT")?.to_ascii_lowercase() })));
        let request = json!({ "op": "ec public key", "curve": curve, "d": d });
        let expected = json!({ "x": number(group.get("QIUTx")?), "y": number(group.get("QIUTy")?) });
        let mut case = file.case(i, request, expected);
        case.id = format!("{}/public", case.id);
        cases.push(case);
    }
    Ok(cases)
}
