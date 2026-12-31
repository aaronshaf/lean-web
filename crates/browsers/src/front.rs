//! TLS in front of a server on this machine, for what a browser does only over `https`. Node takes the connections, since nothing else that is pinned here can,
//! with a certificate that is in its own tests.

use std::io::{BufRead as _, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};

use anyhow::{Context as _, Result, ensure};
use sha2::{Digest as _, Sha256};

use crate::server::Server;

const FRONT: &str = include_str!("front.js");

/// Who the server says that it is, and the program that says it.
#[derive(Clone, Debug)]
pub struct Certificate {
    /// The program of Node.
    pub node: PathBuf,
    /// Files in PEM.
    pub certificate: PathBuf,
    pub key: PathBuf,
}

/// It runs until it is dropped.
pub struct Front {
    child: Child,
    port: u16,
}

impl Front {
    /// Begin to take connections for a server, and have the profile of a browser take the certificate for the address, as if somebody had said so there.
    pub fn start(own: &Certificate, server: &Server, profile: &Path) -> Result<Front> {
        let text = std::fs::read_to_string(&own.certificate)
            .with_context(|| format!("reading {}", own.certificate.display()))?;
        let fingerprint = fingerprint(&text).with_context(|| own.certificate.display().to_string())?;
        let mut child = Command::new(&own.node)
            .args(["-e", FRONT, &server.port().to_string()])
            .args([&own.certificate, &own.key])
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .with_context(|| format!("starting {}", own.node.display()))?;
        let mut line = String::new();
        let said = child.stdout.take().map(|said| BufReader::new(said).read_line(&mut line));
        let mut front = Front { child, port: 0 };
        said.context("its output is not there")??;
        front.port = line.trim().parse().with_context(|| format!("`{}` is no port", line.trim()))?;
        // The file in which Firefox keeps for which addresses it takes which certificates: the address, the number of SHA-256, and the digest.
        let taken = format!("localhost:{}:\tOID.2.16.840.1.101.3.4.2.1\t{fingerprint}\t\n", front.port);
        std::fs::write(profile.join("cert_override.txt"), taken).context("writing cert_override.txt")?;
        Ok(front)
    }

    /// `https://localhost:<port>`.
    pub fn address(&self) -> String {
        format!("https://localhost:{}", self.port)
    }
}

impl Drop for Front {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The SHA-256 of the first certificate of a file in PEM (RFC 7468 §5.1), as `3E:E5:…`.
fn fingerprint(text: &str) -> Result<String> {
    let (_, rest) = text.split_once("-----BEGIN CERTIFICATE-----").context("no certificate")?;
    let (own, _) = rest.split_once("-----END CERTIFICATE-----").context("a certificate without an end")?;
    let digest = Sha256::digest(base64(own)?);
    Ok(digest.iter().map(|byte| format!("{byte:02X}")).collect::<Vec<_>>().join(":"))
}

/// What some digits in base64 stand for (RFC 4648 §4), with white space between them.
fn base64(text: &str) -> Result<Vec<u8>> {
    const DIGITS: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let digits: Vec<char> = text.chars().filter(|c| !c.is_ascii_whitespace() && *c != '=').collect();
    let mut bytes = Vec::with_capacity(digits.len() * 3 / 4);
    for group in digits.chunks(4) {
        ensure!(group.len() > 1, "a digit too many");
        let mut number = 0;
        for i in 0..4 {
            let digit = group.get(i).map_or(Some(0), |c| DIGITS.find(*c));
            number = number << 6 | digit.with_context(|| format!("`{}` is no digit of base64", group[i]))?;
        }
        let three =
            [number >> 16, number >> 8, number].map(|byte| u8::try_from(byte & 0xff).unwrap_or_default());
        bytes.extend(&three[..group.len() - 1]);
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: a certificate is known by the digest of its bytes: the examples of RFC 4648 §10, and SHA-256 of "abc" (FIPS 180-4).
    #[test]
    fn certificates_have_fingerprints() {
        let read = |text: &str| base64(text).map(|bytes| String::from_utf8(bytes).unwrap()).ok();
        let all = ["", "Zg==", "Zm8=", "Zm9v", "Zm9v\nYg==", "Zm9vYmE=", "Zm9vYmFy"].map(read);
        assert_eq!(all, ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map(|text| Some(text.to_string())));
        assert!(read("Z").is_none() && read("Zm9_").is_none());
        let shown = fingerprint("x\n-----BEGIN CERTIFICATE-----\nYWJj\n-----END CERTIFICATE-----\n").unwrap();
        assert!(shown.starts_with("BA:78:16:BF:8F:01:CF:EA:") && shown.len() == 95, "{shown}");
        assert!(fingerprint("nothing").is_err());
    }
}
