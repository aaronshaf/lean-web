//! The examples of RFC 7692, §7.2.3: payloads of WebSocket messages, which are streams of DEFLATE without the four bytes that
//! end them (spec 062 FR15).

use anyhow::{Context as _, Result, ensure};
use conformance::Case;
use serde_json::json;

use crate::case::{Format, crc32, read_hex};
use crate::vectors::case;

/// "Append 4 octets of 0x00 0x00 0xff 0xff to the tail end of the payload of the message" (§7.2.2).
const TAIL: [u8; 4] = [0x00, 0x00, 0xff, 0xff];

/// The text of all of them but the last, which has none.
const HELLO: &str = "Hello";

/// The examples, each with the number of its section. A message that is sent in two frames is there as one of them, and a frame
/// has two bytes before its payload.
pub fn cases(text: &str) -> Result<Vec<Case>> {
    let (_, examples) = text.split_once("\n7.2.3.  Examples\n").context("no examples in RFC 7692")?;
    let (examples, _) = examples.split_once("\n7.3.  Implementation Notes\n").context("no end of them")?;
    let mut cases = Vec::new();
    for section in 1..=6 {
        let (_, part) =
            examples.split_once(&format!("\n7.2.3.{section}.  ")).context("a section is missing")?;
        let part = part.split(&format!("\n7.2.3.{}.  ", section + 1)).next().unwrap_or(part);
        let mut lines = part.lines().filter(|line| line.trim_start().starts_with("0x"));
        let mut payload = |is_frame: bool| -> Result<Vec<u8>> {
            let line = lines.next().with_context(|| format!("not enough bytes in {section}"))?;
            let digits: String = line.split_whitespace().map(|byte| byte.trim_start_matches("0x")).collect();
            let bytes = read_hex(&digits)?;
            Ok(if is_frame { bytes.get(2..).context("a frame without a payload")?.to_vec() } else { bytes })
        };
        // The payloads of the messages of a section, one after the other.
        let messages = match section {
            1 => {
                // What is compressed, the payload, a frame with it, and the two frames that it can be split into.
                let whole = payload(false)?;
                let sent = [payload(false)?, payload(true)?, [payload(true)?, payload(true)?].concat()];
                ensure!(sent.iter().all(|sent| [&sent[..], &TAIL].concat() == whole), "other payloads in 1");
                vec![sent[0].clone()]
            }
            // The first message, the same again, and the second one as a copy of the first.
            2 => {
                let [first, again, copy] = [payload(false)?, payload(false)?, payload(false)?];
                ensure!(first == again, "another second message in 2");
                vec![first, copy]
            }
            3 => vec![payload(true)?],
            _ => vec![payload(false)?],
        };
        ensure!(lines.next().is_none(), "more bytes in {section}");
        let output = if section == 6 { String::new() } else { HELLO.repeat(messages.len()) };
        let stream: Vec<u8> = messages.iter().flat_map(|payload| [&payload[..], &TAIL].concat()).collect();
        // The block of the fourth one is the last of a stream, which ends there. The byte after it and the four bytes make a
        // block more, which is no part of that stream.
        let (ended, used) =
            if section == 4 { ("done", stream.len() - TAIL.len() - 1) } else { ("needsInput", stream.len()) };
        let expected =
            json!({ "ended": ended, "used": used, "size": output.len(), "crc32": crc32(output.as_bytes()) });
        cases.push(case(format!("rfc7692/7.2.3.{section}"), Format::Deflate, stream, expected));
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A text with sections like those of RFC 7692, §7.2.3.
    fn text(second: &str) -> String {
        let sections = [
            "0x01 0x02 0x00 0x00 0xff 0xff\n\n       0x01 0x02\n\n  0xc1 0x02 0x01 0x02\n 0x41 0x01 0x01\n 0x80 0x01 0x02",
            second,
            "0xc1 0x01 0x07",
            "0x08 0x00",
            "0x09",
            "0x00",
        ];
        let mut text = "\n7.2.3.  Examples\n".to_string();
        for (i, section) in sections.iter().enumerate() {
            text += &format!("\n7.2.3.{}.  Title\n\n   Some words\n\n       {section}\n", i + 1);
        }
        text + "\n7.3.  Implementation Notes\n"
    }

    /// spec 062 FR15: the payloads of the examples get the four bytes that end them, and two messages are one stream.
    #[test]
    fn examples_are_streams() {
        let cases = cases(&text("0x03\n 0x03\n 0x04")).unwrap();
        let data = |i: usize| cases[i].request["data"].as_str().unwrap();
        assert_eq!((data(0), data(1), data(2)), ("01020000ffff", "030000ffff040000ffff", "070000ffff"));
        let expected =
            |i: usize| (&cases[i].expected["ended"], &cases[i].expected["used"], &cases[i].expected["size"]);
        assert_eq!(expected(1), (&json!("needsInput"), &json!(10), &json!(10)));
        assert_eq!(expected(3), (&json!("done"), &json!(1), &json!(5)));
        assert_eq!(expected(5), (&json!("needsInput"), &json!(5), &json!(0)));
    }

    /// spec 062 FR15: other bytes than the text has are no examples of it.
    #[test]
    fn other_examples_are_refused() {
        assert!(cases(&text("0x03\n 0x05\n 0x04")).is_err());
        assert!(cases(&text("0x03\n 0x03\n 0x04\n 0x06")).is_err());
        assert!(cases(&text("0x03\n 0x03\n 0x04").replace("7.2.3.5.", "7.2.3.9.")).is_err());
    }
}
