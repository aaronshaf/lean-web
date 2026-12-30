//! The packets and frames of QUIC, HTTP/2 and HTTP/3, and the capsules of HTTP, which RFCs draw in QUIC's notation (spec 069 FR1, FR2,
//! FR8, FR9). The notation says how long a field is, but not which field says how long another one is, nor when an optional one is
//! there: "The purpose of this format is to summarize, not define, protocol elements" (RFC 9000, 1.3). Sentences say it, and each of
//! them is found in its text and quoted where it is used (`sentences`).

mod frames;
mod packet;
mod sentences;

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use rfc_text::layouts::Structure;
use rfc_text::reading::Reading;

use self::packet::{Filled, Others, Packet, fixed};
use self::sentences::Sentence;
use crate::lean::{self, Files};
use crate::whole;

/// The texts, each with the namespace for what it draws.
pub const SOURCES: [(&str, &str); 10] = [
    ("rfc8999", "Quic.Invariants"),
    ("rfc9000", "Quic"),
    ("rfc9221", "Quic"),
    ("rfc9287", "Quic"),
    ("rfc9368", "Quic"),
    ("rfc9001", "Quic.Protected"),
    ("rfc9113", "Http2"),
    ("rfc9114", "Http3"),
    ("rfc9218", "Http3"),
    ("rfc9297", "Http"),
];

/// Structures that say in their name where they belong. There they are called without that.
const PREFIXES: [(&str, &str); 2] = [("HTTP/2 ", "Http2"), ("HTTP/3 ", "Http3")];

/// The namespaces, each with its module and what it has.
const SPACES: [(&str, &str, &str); 6] = [
    ("Quic.Invariants", "QuicInvariants", "What packets of every version of QUIC have (RFC 8999)."),
    ("Quic", "Quic", "The packets and frames of QUIC version 1 (RFC 9000), with those that other RFCs add."),
    (
        "Quic.Protected",
        "QuicProtected",
        "Packets of QUIC as RFC 9001 sees them: where the bytes are that protect a header, and what the tag of a Retry packet is \
         computed from.",
    ),
    ("Http2", "Http2", "The frames of HTTP/2 (RFC 9113), with the one that RFC 9218 adds."),
    ("Http3", "Http3", "The frames of HTTP/3 (RFC 9114), with the one that RFC 9218 adds."),
    ("Http", "Capsules", "The capsules that a stream of any version of HTTP can have (RFC 9297)."),
];

/// Structures that are none of a packet: those that show how the notation is written, and the one that says what every frame of QUIC
/// begins with, which is one of all kinds of them.
const SHOWN: [(&str, &str); 3] = [
    (
        "rfc8999",
        "Example Structure { One-bit Field (1), 7-bit Field with Fixed Value (7) = 61, Arbitrary-Length Field (..), \
         Variable-Length Field (8..24), Repeated Field (8) ..., }",
    ),
    (
        "rfc9000",
        "Example Structure { One-bit Field (1), 7-bit Field with Fixed Value (7) = 61, Field with Variable-Length Integer (i), \
         Arbitrary-Length Field (..), Variable-Length Field (8..24), Field With Minimum Length (16..), Field With Maximum Length \
         (..128), [Optional Field (64)], Repeated Field (8) ..., }",
    ),
    ("rfc9000", "Frame { Frame Type (i), Type-Dependent Fields (..), }"),
];

/// What the frames of all kinds are together.
const ANY_FRAME: &str = "Frame";

/// Names that a text has for a field, and what the sentences call it.
const CALLED: [(&str, &str, &str); 5] = [
    ("rfc9001", "DCID Len", "Destination Connection ID Length"),
    ("rfc9001", "SCID Len", "Source Connection ID Length"),
    ("rfc9001", "ODCID Length", "Original Destination Connection ID Length"),
    ("rfc9113", "Unused Flag", "Unused Flags"),
    ("rfc9297", "Length", "Capsule Length"),
];

/// What RFC 9001 calls three fields that are one after the other, and that only comments tell apart.
const IN_PARTS: &str = "Protected Payload";

/// A field with the name of a structure that is not read as one: the frames of a packet are encrypted in it.
const ENCRYPTED: &str = "Packet Payload";

/// What a frame ends with that says nothing, and that is not there when nobody gives it.
const PADDING: &str = "Padding";

/// What a text says: its structures by section, and what stands in the holes of the sentences.
pub struct Said {
    structures: Vec<(String, Vec<Structure>)>,
    values: Vec<Vec<String>>,
}

pub fn read(name: &str, text: &mut Reading) -> Result<Said> {
    let structures = text.structures()?;
    let of = |own: &Sentence| text.says(&format!("§{}", own.place.section), &own.words);
    let values =
        sentences::all()?.iter().filter(|own| own.place.text == name).map(of).collect::<Result<_>>()?;
    let sentences = sentences::all()?;
    let of_sentences = sentences.iter().filter(|own| own.place.text == name).map(|own| &own.place.section);
    whole::check(name, text, structures.iter().map(|(section, _)| section).chain(of_sentences))?;
    text.ask_for_no_more();
    Ok(Said { structures, values })
}

/// What was read, in words.
pub fn count(all: &[Said]) -> String {
    let structures: usize = all.iter().flat_map(|said| &said.structures).map(|(_, own)| own.len()).sum();
    let sentences: usize = all.iter().map(|said| said.values.len()).sum();
    format!(
        "QUIC's notation: {structures} structures in {} texts, with {sentences} sentences about their fields",
        all.len()
    )
}

/// `RFC 9000`
fn cited(text: &str) -> String {
    format!("RFC {}", text.trim_start_matches("rfc"))
}

/// `RFC 9000, 17.2.2`, and `see RFC 9000, 17.2` for a section that says more, so that nobody takes it for done.
fn at(text: &str, section: &str) -> String {
    let see = if whole::has(text, section) { "" } else { "see " };
    format!("{see}{}, {section}", cited(text))
}

/// `NEW_CONNECTION_ID Frame` is `NewConnectionIdFrame`, and `1-RTT Packet` is `OneRttPacket`.
fn camel(own: &str) -> String {
    let words = own.split([' ', '_', '-', '/']).map(|word| match word {
        "0" => "Zero".to_string(),
        "1" => "One".to_string(),
        _ if word.chars().any(|c| c.is_ascii_lowercase()) => word.to_string(),
        _ => word[..1].to_string() + &word[1..].to_lowercase(),
    });
    words.collect()
}

/// The namespace of a structure, and its name there.
fn placed<'a>(space: &'static str, own: &'a str) -> (&'static str, &'a str) {
    let mut prefixes = PREFIXES.iter();
    prefixes.find_map(|(prefix, space)| Some((*space, own.strip_prefix(prefix)?))).unwrap_or((space, own))
}

/// The structures of all texts, by their namespaces.
fn packets<'a, T: Borrow<Said>>(
    all: &'a [T],
    sentences: &'a [Sentence],
) -> Result<BTreeMap<&'static str, Vec<Packet<'a>>>> {
    let mut filled: Filled = Vec::new();
    for ((text, _), said) in SOURCES.iter().zip(all) {
        let own = sentences.iter().filter(|own| own.place.text == *text);
        filled.extend(own.zip(said.borrow().values.iter().map(Vec::as_slice)));
    }
    ensure!(filled.len() == sentences.len(), "a sentence is in a text that nobody reads");
    let mut found: BTreeMap<&str, Vec<Packet>> = BTreeMap::new();
    let mut shown = 0;
    for ((text, space), said) in SOURCES.iter().zip(all) {
        for (section, structures) in &said.borrow().structures {
            for drawn in structures {
                if SHOWN.contains(&(*text, &drawn.print().join(" "))) {
                    shown += 1;
                    continue;
                }
                let (space, own) = placed(space, &drawn.name);
                let of_text = said.borrow().structures.iter().flat_map(|(_, own)| own);
                let packet =
                    Packet::new((text, section, drawn), camel(own), &filled, &of_text.collect::<Vec<_>>())?;
                found.entry(space).or_default().push(packet);
            }
        }
    }
    ensure!(shown == SHOWN.len(), "a structure that only shows something is another one");
    let is_used = |own: &Sentence| found.values().flatten().any(|packet| packet.uses(own));
    if let Some(unused) = sentences.iter().find(|own| !is_used(own)) {
        anyhow::bail!("no structure has the field of {unused:?}");
    }
    Ok(found)
}

/// The modules, each with its path. When `is_shown` is false, the comments do not show how the texts draw what is written: then a change
/// of a drawing is only seen in what is made of it.
pub fn files<T: Borrow<Said>>(all: &[T], is_shown: bool) -> Result<Files> {
    let sentences = sentences::all()?;
    let packets = packets(all, &sentences)?;
    let mut files = Vec::new();
    for (space, module, about) in SPACES {
        let own = packets.get(space).with_context(|| format!("{space} is empty"))?;
        let body = body(space, own, is_shown).with_context(|| space.to_string())?;
        let imports = ["Net.Wire.VarInt".to_string()];
        files.push(lean::module(
            &format!("Packets/{module}"),
            &imports,
            about,
            &format!("Net.{space}"),
            &[],
            &body,
        ));
    }
    Ok(files)
}

/// The structures of a namespace, each behind those that it uses, with all its frames as one type.
fn body(space: &str, packets: &[Packet], is_shown: bool) -> Result<String> {
    let of = |packet: &Packet| (packet.drawn.name.clone(), (packet.name.clone(), fixed(packet.drawn)));
    let mut others: Others = packets.iter().map(of).collect();
    // The structures whose bytes another one counts, and which do not always have as many.
    let counted = packets.iter().filter(|packet| packet.counts_all()).flat_map(|packet| packet.used(&others));
    let counted: BTreeSet<String> = counted.filter(|own| others[own].1.is_none()).collect();
    let mut frames = frames::Frames::of(space, packets)?;
    if frames.is_some() {
        others.insert(ANY_FRAME.into(), (ANY_FRAME.into(), None));
    }
    let mut body = String::new();
    let mut shapes = BTreeMap::new();
    let mut waiting: Vec<&Packet> = packets.iter().collect();
    while !waiting.is_empty() || frames.is_some() {
        let is_ready = |packet: &&Packet| packet.used(&others).iter().all(|own| shapes.contains_key(own));
        if let Some(next) = waiting.iter().position(is_ready) {
            let packet = waiting.remove(next);
            let own = || format!("{}, {}: {}", packet.text, packet.section, packet.drawn.name);
            let layout = packet.layout(&others, is_shown).with_context(own)?;
            body += &layout.lean().with_context(own)?;
            if counted.contains(&packet.drawn.name) {
                body += &layout.size()?;
            }
            shapes.insert(packet.drawn.name.clone(), layout.shape()?);
        } else {
            let frames = frames.take().context("structures use each other")?;
            body += &frames.lean(&shapes)?;
            shapes.insert(ANY_FRAME.into(), crate::layout::Shape::Part);
        }
    }
    Ok(body)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What Lean has of the structures of a section 1, with these sentences and the numbers in them. The drawings are left out.
    fn written(space: &str, drawn: &str, sentences: &str, numbers: &[&str]) -> Result<String> {
        let text = "rfc9000";
        let indented: String = drawn.lines().map(|line| format!("   {line}\n")).collect();
        let mut reading = Reading::new(&format!("\n1.  A\n\n{indented}"));
        let structures = reading.structures()?;
        let sentences = sentences::read(sentences)?;
        let mut numbers = numbers.iter().map(|number| vec![(*number).to_string()]);
        let values: Vec<Vec<String>> = sentences
            .iter()
            .map(|own| if own.words.contains("{n}") { numbers.next().unwrap() } else { Vec::new() })
            .collect();
        let filled: Filled = sentences.iter().zip(values.iter().map(Vec::as_slice)).collect();
        let all = structures.iter().flat_map(|(section, all)| all.iter().map(move |own| (section, own)));
        let of_text: Vec<&Structure> = structures.iter().flat_map(|(_, all)| all).collect();
        let packets: Vec<Packet> = all
            .map(|(section, own)| Packet::new((text, section, own), camel(&own.name), &filled, &of_text))
            .collect::<Result<_>>()?;
        body(space, &packets, false)
    }

    /// spec 069 FR1: a field can be that of another structure, and is as long as it is there (RFC 9000, 18.2).
    #[test]
    fn a_field_can_be_that_of_another_structure() {
        let drawn = "A {\n  Length (8),\n  ID (..),\n}\n\nB {\n  Size (8),\n  ID (8..160),\n}\n";
        let sentences = "rfc9000 1\n  Length: bytes of ID\n    The length of ID.\n  Size: bytes of ID\n    The size of ID.\n";
        let (_, own) = drawn.split_once("\n\n").unwrap();
        let lean =
            |drawn: &str, more: &str| written("Other", drawn, &format!("{sentences}{more}"), &[]).unwrap();
        let limit = "(fun bytes => 1 ≤ bytes.size ∧ bytes.size ≤ 20)";
        let count = |lean: &str| lean.matches(limit).count();
        assert_eq!((count(&lean(own, "")), count(&lean(drawn, ""))), (1, 1));
        assert_eq!(count(&lean(drawn, "  ID: as in B\n    As in B.\n")), 2);
    }

    /// spec 069 FR1: what a packet says of its own is in Lean, and what is always the same or follows from the rest is not: a constant, the
    /// flag of an optional field, and the length of another one. A number of variable length is there, with a default.
    #[test]
    fn a_packet_is_what_it_says() {
        let drawn = "Own Packet {\n  Form (1) = 1,\n  Extra Flag (1),\n  Rest (6),\n  Name Length (8),\n  Name (0..160),\n  [Extra (16)],\n  \
                     Data Length (i),\n  Data (..),\n}\n";
        let sentences = "rfc9000 1\n  Name Length: bytes of Name\n    The length of Name.\n  Extra: with Extra Flag\n    If the flag is set.\n  \
                         Data Length: bytes of Data\n    The length of Data.\n";
        let lean = written("Other", drawn, sentences, &[]).unwrap();
        let expected = "
/-- Own Packet (see RFC 9000, 1). Name Length: \"The length of Name.\" -/
structure OwnPacket where
  rest : Nat
  name : Bytes
  /-- \"If the flag is set.\" -/
  extra : Option Nat := none
  data : Bytes
  /-- \"The length of Data.\" -/
  data_length : VarInt := .of data.size
deriving DecidableEq, Repr

/-- How OwnPacket is written. -/
def OwnPacket.codec : Codec OwnPacket :=
  (((((Bits.flag.constant true).called \"Form\").and ((Bits.flag.called \"Extra Flag\").and ((Bits.number 6).called \"Rest\"))).on (Codec.number 1)).and fun ((), extra_flag, rest) =>
  ((Codec.number 1).called \"Name Length\").and fun name_length =>
  (((Codec.bytes name_length).only (·.size ≤ 20) .length).called \"Name\").and fun name =>
  (((Codec.number 2).when extra_flag).called \"Extra\").and fun extra =>
  (VarInt.codec.called \"Data Length\").and fun data_length =>
  ((Codec.bytes data_length.value).called \"Data\")).without
";
        assert_eq!(lean.lines().take(20).collect::<Vec<_>>(), expected.lines().collect::<Vec<_>>());
        for more in [
            "    (fun (((), extra_flag, rest), name_length, name, extra, data_length, data) => { rest, name, extra, data_length, data })\n",
            "    (fun x => (((), x.extra.isSome, x.rest), x.name.size, x.name, x.extra, x.data_length, x.data))\n",
            " => (extra_flag, name_length))\n",
        ] {
            assert!(lean.contains(more), "{more}: {lean}");
        }
    }

    /// spec 069 FR1: what is behind a length is as long as that says, a field without a length goes to the end, and one that is there more than once
    /// is a list.
    #[test]
    fn lengths_say_where_a_field_ends() {
        let sentences = "rfc9000 1\n  Length: bytes behind Length\n    Of the rest.\n";
        let sized = written("Other", "A {\n  Length (8),\n  B (8),\n  C (..),\n}\n", sentences, &[]).unwrap();
        for own in [
            "  ((\n    ((Codec.number 1).called \"B\").andAll fun b =>\n    (Whole.rest.called \"C\")).sized length)).without\n",
            "    (fun x => (1 + x.c.size, x.b, x.c))\n",
            "def A.codec : Codec A :=\n",
        ] {
            assert!(sized.contains(own), "{own}: {sized}");
        }
        let many = written("Other", "A {\n  B (8),\n  D (16) ...,\n}\n", "", &[]).unwrap();
        assert!(many.contains("def A.codec : Whole A :=\n") && many.contains("  d : List Nat\n"), "{many}");
        assert!(many.contains("(Whole.many (Codec.number 2))"), "{many}");
        let counted = "rfc9000 1\n  N: times D\n    How often D is there.\n";
        let counted = written("Other", "A {\n  N (i),\n  D (16) ...,\n}\n", counted, &[]).unwrap();
        assert!(
            counted.contains("  n : VarInt := .of d.length\n") && counted.contains(".times n.value"),
            "{counted}"
        );
        // The first bits of a field without a length fill up a byte.
        let bits = written("Other", "A {\n  Fixed (2) = 1,\n  Random (38..),\n}\n", "", &[]).unwrap();
        assert!(bits.contains("  random : Nat\n  random_rest : Bytes\n"), "{bits}");
        assert!(bits.contains("(Whole.rest.only (4 ≤ ·.size) .length)"), "{bits}");
    }

    /// spec 069 FR1: frames are one type, which their numbers tell apart, and one that goes to the end can only be the last.
    #[test]
    fn frames_are_one_type() {
        let drawn = "ONE Frame {\n  Type (i) = 0x01,\n}\n\nTWO Frame {\n  Type (i) = 0x02..0x03,\n  [Length (i)],\n  Data (..),\n}\n\nPacket Payload \
                     {\n  Frame (8..) ...,\n}\n";
        let sentences = "rfc9000 1\n  Type: shortest\n    The shortest.\n  Length: with type {n}\n    In type {n}.\n  Length: bytes of \
                         Data\n    The length of Data.\n  Data: to the end\n    To the end.\n";
        let lean = written("Quic", drawn, sentences, &["0x03"]).unwrap();
        for own in [
            "inductive Frame where\n  | one (frame : OneFrame)\n  | two (frame : TwoFrame)\n",
            "  if type = 0x01 then some 0x01\n  else if 0x02 ≤ type ∧ type ≤ 0x03 then some 0x02\n  else none\n",
            "    | some 0x01 => (OneFrame.codec.part.called \"ONE Frame\").map .one (fun | .one frame => some frame | _ => none)\n",
            "    | some 0x02 => (TwoFrame.codec.called \"TWO Frame\").map .two (fun | .two frame => some frame | _ => none)\n",
            "    | _ => .never .variant\n",
            "def TwoFrame.codec : Part TwoFrame :=\n",
            "((Part.upTo (length.map (·.value))).called \"Data\")",
            "bif x.length.isSome then 0x03 else 0x02",
            "(Part.many Frame.codec)",
        ] {
            assert!(lean.contains(own), "{own}: {lean}");
        }
        let twice = "ONE Frame {\n  Type (i) = 0x01,\n}\n\nTWO Frame {\n  Type (i) = 0x01,\n}\n";
        let shortest = "rfc9000 1\n  Type: shortest\n    The shortest.\n";
        assert!(
            format!("{:#}", written("Quic", twice, shortest, &[]).unwrap_err())
                .contains("two frames have the same type")
        );
    }

    /// spec 069 FR1: a structure that says too little, or that contradicts what a sentence says of it, is refused.
    #[test]
    fn what_nobody_can_read_is_refused() {
        for (drawn, sentences, why) in [
            ("A {\n  B (3),\n}\n", "", "it ends inside of a byte"),
            ("A {\n  B (3),\n  C (8..16),\n}\n", "", "nobody says its least"),
            ("A {\n  B (3),\n  C (i),\n}\n", "", "begins inside of a byte"),
            ("A {\n  B (..),\n  C (..),\n}\n", "", "nobody says where a field ends"),
            ("A {\n  B (9..),\n}\n", "", "9 bits are no bytes"),
            ("A {\n  [B (8)],\n}\n", "", "nobody says when B is there"),
            (
                "A {\n  L (8),\n  B (0..4000),\n}\n",
                "rfc9000 1\n  L: bytes of B\n    Of B.\n",
                "B can have a length that nobody can say",
            ),
            (
                "A {\n  L (8) = 3,\n  B (16),\n}\n",
                "rfc9000 1\n  L: bytes behind L\n    Of B.\n",
                "it has 2 bytes, and says 3",
            ),
            ("A {\n  L (8),\n}\n", "rfc9000 1\n  L: bytes of B\n    Of B.\n", "it has no B"),
            ("A {\n  B (..),\n}\n\nB {\n  A (..),\n}\n", "", "structures use each other"),
            (
                "A {\n  B (8),\n}\n\nC {\n  B (16),\n}\n",
                "rfc9000 1\n  B: as in C\n    As there.\n",
                "B is another field in C",
            ),
            ("A {\n  B (8),\n}\n", "rfc9000 1\n  B: as in C\n    As there.\n", "there is no C"),
        ] {
            let found = format!(
                "{:#}",
                written("Other", drawn, sentences, &[])
                    .err()
                    .map_or_else(String::new, |why| format!("{why:#}"))
            );
            assert!(found.contains(why), "{drawn}: `{found}`");
        }
    }

    /// spec 069 FR1: names of the texts are those of types in Lean.
    #[test]
    fn names_of_packets_are_types() {
        for (own, expected) in [
            ("NEW_CONNECTION_ID Frame", "NewConnectionIdFrame"),
            ("1-RTT Packet", "OneRttPacket"),
            ("Retry Pseudo-Packet", "RetryPseudoPacket"),
            ("ACK Range", "AckRange"),
        ] {
            assert_eq!(camel(own), expected);
        }
        assert_eq!(placed("Http3", "HTTP/2 PRIORITY_UPDATE Frame"), ("Http2", "PRIORITY_UPDATE Frame"));
        assert_eq!(placed("Http3", "DATA Frame"), ("Http3", "DATA Frame"));
    }
}
