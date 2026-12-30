//! RFC 7692 §7, for what it says formally (spec 062 FR1, FR12): the names and values of the parameters of "permessage-deflate" (§7.1), the
//! octets that a message goes without (§7.2), and the examples of both (§7.1.3, §7.2.3). Headers and frames are spec 069's.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::{Module, list};
use crate::reasons::*;

const NAMES_OF_PARAMETERS: [(&str, &str); 4] = [
    ("serverNoContextTakeover", "server_no_context_takeover"),
    ("clientNoContextTakeover", "client_no_context_takeover"),
    ("serverMaxWindowBits", "server_max_window_bits"),
    ("clientMaxWindowBits", "client_max_window_bits"),
];

/// The Lean files, by their names in the directory.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let about = "The parameters of \"permessage-deflate\", and the octets that a message goes without (RFC 7692 §7.1, §7.2).";
    let mut out = Module::new("Deflate", "Messages", "7692", about).within("Messages");
    let mut examples =
        Module::new("Deflate", "MessageExamples", "7692", "The examples of RFC 7692 (§7.1.3, §7.2.3).")
            .within("MessageExamples");
    parameters(rfc, &mut out)?;
    headers(rfc, &mut examples)?;
    let removed = octets(rfc, "§7.2.1", "Remove 4 octets (that are {rest}) from the tail end.")?;
    let tail =
        octets(rfc, "§7.2.2", "Append 4 octets of {rest} to the tail end of the payload of the message.")?;
    ensure!(tail == removed && tail.len() == 4, "{tail:02x?} are not {removed:02x?}");
    let about =
        "\"4 octets of 0x00 0x00 0xff 0xff\", which end a block without compression (§7.2.1, §7.2.2).";
    out.define("tail", about, "ByteArray", bytes(&tail));
    payloads(rfc, &tail, &mut examples)?;
    left_out(rfc)?;
    Ok(vec![out.file(), examples.file()])
}

fn bytes(bytes: &[u8]) -> String {
    let shown: Vec<String> = bytes.iter().map(|byte| format!("0x{byte:02X}")).collect();
    format!("⟨#{}⟩", list(&shown, 16))
}

/// `0xf2 0x48`, some octets and nothing else.
fn parsed(text: &str) -> Result<Vec<u8>> {
    let octet = |word: &str| -> Result<u8> {
        let digits = word.strip_prefix("0x").filter(|digits| digits.len() == 2);
        Ok(u8::from_str_radix(digits.with_context(|| format!("`{word}` is no octet"))?, 16)?)
    };
    text.split_whitespace().map(octet).collect()
}

/// The octets in the hole of a sentence.
fn octets(rfc: &mut Reading, section: &str, sentence: &str) -> Result<Vec<u8>> {
    let (before, after) = sentence.split_once("{rest}").context("no hole")?;
    let said = rfc.says(section, &format!("{before}{{w}} {{w}} {{w}} {{w}}{after}"))?;
    parsed(&said.join(" "))
}

/// §7 and §7.1: the names, which are in a list, and the values of the last two.
fn parameters(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let name = &rfc.says("§7", "The registered extension name for this extension is \"{w}\".")?[0];
    ensure!(name == "permessage-deflate", "the extension is `{name}`");
    out.define(
        "extension",
        "\"The registered extension name for this extension\" (§7).",
        "String",
        format!("{name:?}"),
    );
    let [count] =
        [rfc.says("§7", "{w} extension parameters are defined for \"permessage-deflate\"")?[0].clone()];
    ensure!(count == "Four", "{count} parameters");
    for (own, name) in NAMES_OF_PARAMETERS {
        let item = rfc.paragraph("§7", &format!("o  \"{name}\""))?.text();
        ensure!(item.trim() == format!("o  \"{name}\""), "the parameter is `{item}`");
        out.define(own, &format!("The parameter \"{name}\" (§7)."), "String", format!("{name:?}"));
    }
    // Each value has the rule of its grammar behind it.
    let rule = |rfc: &mut Reading, section: &str, name: &str| -> Result<()> {
        let rule = rfc.paragraph(section, name)?.text();
        ensure!(rule.trim() == format!("{name} = 1*DIGIT"), "the rule is `{rule}`");
        Ok(())
    };
    let of_offer = "This parameter has a decimal integer value without leading zeroes between {n} to {n}, inclusive, indicating the \
                    base-2 logarithm of the LZ77 sliding window size, and MUST conform to the ABNF below.";
    let [least, most] = rfc.numbers::<2>("§7.1.2.1", of_offer)?;
    rule(rfc, "§7.1.2.1", "server-max-window-bits")?;
    // What there is without the parameter is the largest value.
    let absent = "Absence of this parameter in an extension negotiation offer indicates that the client can receive messages \
                  compressed using an LZ77 sliding window of up to {n} bytes.";
    ensure!(rfc.numbers::<1>("§7.1.2.1", absent)? == [1 << most], "another window without the parameter");
    let of_response = "The \"server_max_window_bits\" extension parameter in an extension negotiation response has a decimal integer \
                       value without leading zeroes between {n} to {n}, inclusive, indicating the base-2 logarithm of the LZ77 sliding \
                       window size, and MUST conform to the ABNF below.";
    ensure!(rfc.numbers::<2>("§7.1.2.1", of_response)? == [least, most], "a response has other values");
    rule(rfc, "§7.1.2.1", "server-max-window-bits")?;
    let of_offer = "This parameter has no value or a decimal integer value without leading zeroes between {n} to {n} inclusive \
                    indicating the base-2 logarithm of the LZ77 sliding window size.";
    ensure!(rfc.numbers::<2>("§7.1.2.2", of_offer)? == [least, most], "a client's window has other values");
    rule(rfc, "§7.1.2.2", "client-max-window-bits")?;
    let of_response = "The \"client_max_window_bits\" extension parameter in an extension negotiation response has a decimal integer \
                       value without leading zeroes between {n} to {n} inclusive indicating the base-2 logarithm of the LZ77 sliding \
                       window size and MUST conform to the ABNF below.";
    ensure!(rfc.numbers::<2>("§7.1.2.2", of_response)? == [least, most], "a response has other values");
    rule(rfc, "§7.1.2.2", "client-max-window-bits")?;
    let absent = "Absence of this extension parameter in an extension negotiation response indicates that the server can receive \
                  messages compressed using an LZ77 sliding window of up to {n} bytes.";
    ensure!(rfc.numbers::<1>("§7.1.2.2", absent)? == [1 << most], "another window without the parameter");
    let about = "\"a decimal integer value without leading zeroes between 8 to 15\" (§7.1.2.1, §7.1.2.2): the first one.";
    out.define("leastWindowBits", about, "Nat", least);
    out.define("mostWindowBits", "The last one of these values (§7.1.2.1, §7.1.2.2).", "Nat", most);
    let useful =
        "To obtain a useful compression ratio, an LZ77 sliding window size of {n} or more is RECOMMENDED.";
    let [window] = rfc.numbers::<1>("§7.3", useful)?;
    out.define("recommendedWindow", "The least window that is recommended (§7.3).", "Nat", window);
    Ok(())
}

/// The values of `Sec-WebSocket-Extensions` in §7.1.3: each a list of extensions, and each of these a list of a name and parameters.
fn headers(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let mut found = Vec::new();
    for _ in 0..6 {
        let text = rfc.paragraph("§7.1.3", "Sec-WebSocket-Extensions:")?.text();
        let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let value = line.strip_prefix("Sec-WebSocket-Extensions: ").context("no header")?;
        let extension = |text: &str| -> Result<String> {
            let mut parts = text.split(';').map(str::trim);
            ensure!(parts.next() == Some("permessage-deflate"), "`{text}` is another extension");
            let parameter = |part: &str| match part.split_once('=') {
                Some((name, value)) => format!("({name:?}, some {value:?})"),
                None => format!("({part:?}, none)"),
            };
            Ok(format!("[{}]", parts.map(parameter).collect::<Vec<_>>().join(", ")))
        };
        let all: Vec<String> = value.split(',').map(extension).collect::<Result<_>>()?;
        found.push(format!("[{}]", all.join(", ")));
    }
    let about = "The six values of \"Sec-WebSocket-Extensions\" (§7.1.3), each with the parameters of its extensions, all of which are \
                 \"permessage-deflate\": the simplest offer and its response, an offer with two parameters, one with two extensions, and \
                 the responses that accept its first and its second one.";
    out.define("headers", about, "List (List (List (String × Option String)))", list(&found, 1));
    Ok(())
}

/// The octets of a paragraph.
fn read(rfc: &mut Reading, section: &str, beginning: &str) -> Result<Vec<u8>> {
    parsed(&rfc.paragraph(section, beginning)?.text())
}

/// What the text says of the first two octets of a frame that has a whole message.
fn header(rfc: &mut Reading, section: &str, octets: &str, frame: &[u8]) -> Result<()> {
    let bits = "(FIN={n}, RSV1={n}, RSV2={n}, RSV3={n}, opcode=text, MASK={n}, Payload length={n}).";
    let sentence = format!("The first 2 octets ({octets}) are the WebSocket frame header {bits}");
    let said = rfc.numbers::<6>(section, &sentence)?;
    let bit = |octet: u8, i: u32| u64::from(octet >> i & 1);
    let flags = [bit(frame[0], 7), bit(frame[0], 6), bit(frame[0], 5), bit(frame[0], 4), bit(frame[1], 7)];
    ensure!(
        said[..5] == flags && frame[0] & 15 == 1,
        "{section}: a header with {flags:?} is said to have {said:?}"
    );
    let length = u64::from(frame[1] & 127);
    ensure!(said[5] == length, "{section}: a length of {length} is said to be {}", said[5]);
    ensure!(
        usize::try_from(length)? == frame.len() - 2,
        "{section}: the payload has {} octets",
        frame.len() - 2
    );
    Ok(())
}

/// The fields of a drawing of two octets, each with its name, how many bits it has, and its value: two lines that count the bits, and between
/// lines of `+` and `-` the names, which go on from one line to the next, and the values.
fn cells(lines: &[String]) -> Result<Vec<(String, usize, u64)>> {
    let edge = lines.get(2).context("a drawing without an edge")?;
    let start = edge.find('+').context("an edge without a corner")?;
    let counted = |of: &dyn Fn(usize) -> Option<usize>| -> String {
        let digits = (0..16).map(|bit| of(bit).map_or(' ', |digit| char::from(b'0' + digit as u8)));
        let line = digits.flat_map(|digit| [digit, ' ']).collect::<String>();
        format!("{}{}", " ".repeat(start + 1), line.trim_end())
    };
    let tens = counted(&|bit| (bit % 10 == 0).then_some(bit / 10));
    ensure!(
        lines[0] == tens && lines[1] == counted(&|bit| Some(bit % 10)),
        "the bits are counted otherwise:\n{}",
        lines[..2].join("\n")
    );
    ensure!(edge[start..].bytes().all(|sign| b"+-".contains(&sign)), "`{edge}` is no edge");
    let corners: Vec<usize> = edge.match_indices('+').map(|(at, _)| at).collect();
    let rows: Vec<&[String]> = lines[3..].split(|line| line == edge).collect();
    let [names, [values], []] = rows[..] else { bail!("the drawing has {} rows", rows.len()) };
    let inside = |line: &String, field: &[usize]| -> Result<String> {
        let [from, to] = field else { bail!("no field") };
        ensure!(
            line.len() == edge.len() && &line[*from..=*from] == "|" && &line[*to..=*to] == "|",
            "`{line}` has other fields"
        );
        Ok(line[from + 1..*to].trim().to_string())
    };
    let field = |field: &[usize]| -> Result<(String, usize, u64)> {
        let width = field[1] - field[0];
        ensure!(width % 2 == 0, "a field that ends inside of a bit");
        let parts = names.iter().map(|line| inside(line, field)).collect::<Result<Vec<_>>>()?;
        // Letters below each other are one word.
        let between = if width == 2 { "" } else { " " };
        Ok((parts.join(between).trim().to_string(), width / 2, number(&inside(values, field)?)?))
    };
    corners.windows(2).map(field).collect()
}

/// The octets of §7.2.3, in their order.
fn payloads(rfc: &mut Reading, tail: &[u8], out: &mut Module) -> Result<()> {
    let mut define =
        |name: &str, about: &str, octets: &[u8]| out.define(name, about, "ByteArray", bytes(octets));
    let flushed = read(rfc, "§7.2.3.1", "0xf2 0x48 0xcd 0xc9 0xc9 0x07 0x00 0x00")?;
    let hello = read(rfc, "§7.2.3.1", "0xf2")?;
    ensure!(
        flushed.strip_suffix(tail) == Some(&hello[..]),
        "the payload is not what is flushed without {tail:02x?}"
    );
    define("hello", "\"Hello\" in one block with the fixed codes (§7.2.3.1).", &hello);
    let frame = read(rfc, "§7.2.3.1", "0xc1 0x07")?;
    ensure!(frame[2..] == hello, "the frame has another payload");
    define("helloFrame", "The frame that has all of it (§7.2.3.1).", &frame);
    header(rfc, "§7.2.3.1", "0xc1 0x07", &frame)?;
    let drawing = rfc.paragraph("§7.2.3.1", "0                   1")?;
    let cells = cells(&drawing.lines)?;
    let shown =
        [("FIN", 1), ("RSV1", 1), ("RSV2", 1), ("RSV3", 1), ("opcode", 4), ("MASK", 1), ("Payload len", 7)];
    let mut left = u32::from(frame[0]) << 8 | u32::from(frame[1]);
    for ((name, width, value), of) in cells.iter().zip(shown) {
        ensure!((name.as_str(), *width) == of, "the drawing has `{name}` with {width} bits");
        // The first bit of an octet is its highest one.
        let own = left >> (16 - width);
        left = left << width & 0xffff;
        ensure!(*value == u64::from(own), "the frame has {own} for `{name}`, and the drawing {value}");
    }
    ensure!(cells.len() == shown.len(), "the drawing has {} fields", cells.len());
    let parts = [read(rfc, "§7.2.3.1", "0x41 0x03")?, read(rfc, "§7.2.3.1", "0x80 0x04")?];
    ensure!([&parts[0][2..], &parts[1][2..]].concat() == hello, "the fragments have another payload");
    define(
        "firstFragment",
        "\"if the fragments are 3 and 4 octets, the first frame\" (§7.2.3.1).",
        &parts[0],
    );
    define("secondFragment", "\"the second frame\" (§7.2.3.1).", &parts[1]);

    ensure!(read(rfc, "§7.2.3.2", "0xf2 0x48")? == hello, "the first message is another one");
    ensure!(
        read(rfc, "§7.2.3.2", "0xf2 0x48")? == hello,
        "the same message is another one without the window"
    );
    let again = read(rfc, "§7.2.3.2", "0xf2 0x00")?;
    let [saved] = rfc.numbers::<1>("§7.2.3.2", "So, {n} bytes are saved in total.")?;
    ensure!(usize::try_from(saved)? + again.len() == hello.len(), "{saved} bytes are not what is saved");
    define(
        "again",
        "The same message \"by referencing the history in the LZ77 sliding window\" (§7.2.3.2).",
        &again,
    );
    let stored = read(rfc, "§7.2.3.3", "0xc1 0x0b")?;
    header(rfc, "§7.2.3.3", "0xc1 0x0b", &stored)?;
    define(
        "storedFrame",
        "A frame with \"Hello\" in \"a DEFLATE block with no compression\" (§7.2.3.3).",
        &stored,
    );
    let last = read(rfc, "§7.2.3.4", "0xf3")?;
    define("helloLast", "\"Hello\" in \"a DEFLATE block with \"BFINAL\" set to 1\" (§7.2.3.4).", &last);
    let two = read(rfc, "§7.2.3.5", "0xf2")?;
    define("twoBlocks", "\"Hello\" in two blocks, with an empty one between them (§7.2.3.5).", &two);
    let empty = read(rfc, "§7.2.3.6", "0x00")?;
    define("empty", "\"an empty uncompressed DEFLATE block\" (§7.2.3.6).", &empty);
    Ok(())
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    // The payloads and frames of these examples are read, and `Deflate.MessagesTest` decodes them.
    let examples: &[(&str, &[&str])] = &[
        (
            "§7.2.3.1",
            &[
                "Suppose that an endpoint sends",
                "If the endpoint uses one compressed",
                "The endpoint compresses \"Hello\"",
                "By stripping",
                "Suppose that the endpoint sends this",
                "The endpoint builds one frame",
                "The following figure",
                "Suppose that the endpoint sends the",
                "The endpoint splits",
                "For example, if the fragments",
                "and the second frame is",
                "Note that the RSV1 bit is set only",
            ],
        ),
        (
            "§7.2.3.2",
            &[
                "Suppose that a client has sent",
                "The above is the payload",
                "If the \"agreed parameters\" contain",
                "So, the payload of the second",
                "If the \"agreed parameters\" did not",
            ],
        ),
        ("§7.2.3.3", &["This is a frame", "The 3rd to 13th octets"]),
        ("§7.2.3.4", &["This is the payload", "The first 7 octets", "The last 1 octet"]),
        (
            "§7.2.3.5",
            &[
                "The first 3 octets",
                "The rest of the 4th octet",
                "Together with the following",
                "A DEFLATE block containing \"llo\"",
            ],
        ),
        ("§7.2.3.6", &["The single octet 0x00"]),
    ];
    for (section, beginnings) in examples {
        rfc.skip(section, EXAMPLE, beginnings)?;
    }
    rfc.skip("§7", INTRODUCES, &["This section defines a specific PMCE"])?;
    for section in ["§1", "§2", "§3", "§4", "§5", "§5.1", "§5.2", "§6", "§6.1", "§6.2", "§8", "§9.1", "§9.2"]
    {
        rfc.skip_section(section, OF_NET)?;
    }
    rfc.skip(
        "§7.1.3",
        EXAMPLE,
        &[
            "The simplest \"Sec-WebSocket-Extensions\" header in a client's",
            "The simplest \"Sec-WebSocket-Extensions\" header in a server's",
            "The following extension negotiation offer",
            "This extension negotiation offer might",
            "This is fine if the client",
            "The server can accept",
            "To accept the first option",
            "To accept the second option",
        ],
    )?;
    rfc.skip_section("§7.2.3", INTRODUCES)?;
    Ok(())
}
