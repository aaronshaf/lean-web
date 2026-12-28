//! Project Wycheproof's vectors.

use anyhow::{Context as _, Result, bail};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::files::{self, Sorted, Use};
use crate::judge::{judge, no_result};

pub struct Wycheproof;

/// What a test and its group ask, each with what it is called besides the test's number, the request, and what is
/// expected.
type Asked = Vec<(&'static str, Value, Value)>;
type Reader = fn(&File, group: &Value, test: &Value) -> Result<Asked>;

struct File {
    hash: Option<&'static str>,
}

/// Who reads the files whose names begin so. The first line that fits counts, here and below, before `NOT_YET` and `LEFT_OUT`.
const READ: &[(&str, Reader)] = &[("hmac_sha", mac), ("hkdf_sha", hkdf), ("pbkdf2_hmacsha", pbkdf2)];

/// The files whose algorithms spec 063 has, and the library not yet.
const NOT_YET: &[(&str, &str)] = &[
    ("aes_cbc_pkcs5", "AES is not there yet"),
    ("aes_gcm_test", "AES is not there yet"),
    ("aes_gmac", "AES is not there yet"),
    ("aes_wrap", "AES is not there yet"),
    ("chacha20_", "ChaCha20 is not there yet"),
    ("ec_prime_order_curves", "the curves are not there yet"),
    ("ecdh_secp256r1", "the curves are not there yet"),
    ("ecdh_secp384r1", "the curves are not there yet"),
    ("ecdh_secp521r1", "the curves are not there yet"),
    ("ecdsa_secp256r1", "the curves are not there yet"),
    ("ecdsa_secp384r1", "the curves are not there yet"),
    ("ecdsa_secp521r1", "the curves are not there yet"),
    ("ed25519_test", "Ed25519 and Ed448 are not there yet"),
    ("ed25519_to_x25519", "Ed25519 and Ed448 are not there yet"),
    ("ed448", "Ed25519 and Ed448 are not there yet"),
    ("x25519", "X25519 and X448 are not there yet"),
    ("x448", "X25519 and X448 are not there yet"),
    ("rsa_", "RSA is not there yet"),
    ("primality", "RSA is not there yet"),
    ("mlkem_", "ML-KEM is not there yet"),
    ("mldsa_", "ML-DSA is not there yet"),
    ("hpke_", "HPKE is not there yet"),
    ("json_web_", "the formats of keys are not there yet"),
    ("kmac", "KMAC is not there yet"),
];

/// The files whose algorithms are not in spec 063: no pinned browser uses them with its default settings (DEC-3).
const LEFT_OUT: &[&str] = &[
    "a128cbc_hs256",
    "a192cbc_hs384",
    "a256cbc_hs512",
    "aead_aes_siv_cmac",
    "aegis",
    "aes_ccm",
    "aes_cmac",
    "aes_eax",
    "aes_ff1_",
    "aes_gcm_siv",
    "aes_kwp",
    "aes_siv_cmac",
    "aes_xts",
    "aria_",
    "ascon",
    "bls_",
    "c2sp_chunked_encryption_",
    "camellia_",
    "dsa_",
    "ecdh_brainpool",
    "ecdh_secp224r1",
    "ecdh_secp256k1",
    "ecdh_sect",
    "ecdsa_brainpool",
    "ecdsa_secp160",
    "ecdsa_secp192",
    "ecdsa_secp224",
    "ecdsa_secp256k1",
    "hmac_sm3",
    "morus",
    "pbes2_",
    "ristretto255_",
    "seed_",
    "siphash",
    "sm4_",
    "vmac_",
    "xchacha20_",
];

fn what(name: &str) -> Option<Use<Reader>> {
    let Some(file) = name.strip_prefix("testvectors_v1/") else {
        return (name == "LICENSE").then_some(Use::LeftOut("it is the license"));
    };
    if let Some((_, reader)) = READ.iter().find(|(start, _)| file.starts_with(start)) {
        return Some(Use::Read(*reader));
    }
    if let Some((_, why)) = NOT_YET.iter().find(|(start, _)| file.starts_with(start)) {
        return Some(Use::LeftOut(why));
    }
    LEFT_OUT
        .iter()
        .any(|start| file.starts_with(start))
        .then_some(Use::LeftOut("the algorithm is not in spec 063 (DEC-3)"))
}

fn sorted(inputs: &Inputs) -> Result<Sorted<Reader>> {
    files::sort(inputs.directory("wycheproof")?, what)
}

impl Suite for Wycheproof {
    fn name(&self) -> &str {
        "wycheproof"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for found in sorted(inputs)?.read {
            let stem =
                found.path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
            let name = stem.strip_suffix("_test").unwrap_or(stem);
            let text =
                std::fs::read_to_string(&found.path).with_context(|| format!("reading {}", found.name))?;
            let whole: Value =
                serde_json::from_str(&text).with_context(|| format!("reading {}", found.name))?;
            let file = File { hash: hash(name) };
            for group in list(&whole, "testGroups")? {
                for test in list(group, "tests")? {
                    let number = test["tcId"].as_u64().context("a test without a number")?;
                    let id = format!("{name}/{number}");
                    for (part, request, expected) in
                        (found.reader)(&file, group, test).with_context(|| format!("in {id}"))?
                    {
                        let id = if part.is_empty() { id.clone() } else { format!("{id}/{part}") };
                        cases.push(Case { id, request, expected });
                    }
                }
            }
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

fn list<'a>(value: &'a Value, name: &str) -> Result<&'a Vec<Value>> {
    value[name].as_array().with_context(|| format!("no list `{name}`"))
}

/// The hash function in the name of a file.
fn hash(name: &str) -> Option<&'static str> {
    let names = [
        ("sha1", "SHA-1"),
        ("sha224", "SHA-224"),
        ("sha256", "SHA-256"),
        ("sha384", "SHA-384"),
        ("sha512_224", "SHA-512/224"),
        ("sha512_256", "SHA-512/256"),
        ("sha512", "SHA-512"),
        ("sha3_224", "SHA3-224"),
        ("sha3_256", "SHA3-256"),
        ("sha3_384", "SHA3-384"),
        ("sha3_512", "SHA3-512"),
    ];
    names.iter().find(|(part, _)| name.contains(part)).map(|(_, name)| *name)
}

/// Whether a test says that its inputs are valid.
fn is_valid(test: &Value) -> Result<bool> {
    match test["result"].as_str() {
        Some("valid") => Ok(true),
        Some("invalid") => Ok(false),
        other => bail!("a result {other:?}"),
    }
}

/// What a test says of its answer: that it is `right`, or that there is none.
fn right_or_error(test: &Value, right: Value) -> Result<Value> {
    Ok(if is_valid(test)? { right } else { no_result() })
}

fn bits(group: &Value, name: &str) -> Result<u64> {
    group[name].as_u64().with_context(|| format!("no `{name}`"))
}

fn mac(file: &File, group: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "hmac verify", "hash": file.hash, "key": test["key"], "text": test["msg"],
                          "mac": test["tag"], "size": bits(group, "tagSize")? / 8 });
    Ok(vec![("", request, json!({ "valid": is_valid(test)? }))])
}

fn hkdf(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "hkdf", "hash": file.hash, "ikm": test["ikm"], "salt": test["salt"],
                          "info": test["info"], "size": test["size"] });
    Ok(vec![("", request, right_or_error(test, json!({ "key": test["okm"] }))?)])
}

fn pbkdf2(file: &File, _: &Value, test: &Value) -> Result<Asked> {
    let request = json!({ "op": "pbkdf2", "hash": file.hash, "password": test["password"], "salt": test["salt"],
                          "iterations": test["iterationCount"], "size": test["dkLen"] });
    Ok(vec![("", request, right_or_error(test, json!({ "key": test["dk"] }))?)])
}
