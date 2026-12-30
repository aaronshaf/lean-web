//! All frames of a protocol as one type, and all capsules, chunks and parameters: which one stands somewhere is told by its type, a number at
//! its beginning.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};

use super::packet::{Packet, snake};
use super::{camel, cited};
use crate::layout::Shape;
use crate::lean::{self, comment};

/// What the frames are called, the field with their type, how the type of one is read, what it is of that, and what stands for a frame of a type
/// that nobody knows, in Lean and in the text.
struct Protocol {
    space: &'static str,
    name: &'static str,
    /// The names of those that it has, when these are not all with its own at their end.
    only: &'static [&'static str],
    field: &'static str,
    look: &'static str,
    of_type: &'static str,
    unknown: Option<(&'static str, &'static str)>,
}

const PROTOCOLS: [Protocol; 9] = [
    Protocol {
        space: "Quic",
        name: "Frame",
        only: &[],
        field: "Type",
        look: "VarInt.least",
        of_type: "firstType",
        unknown: None,
    },
    Protocol {
        space: "Http2",
        name: "Frame",
        only: &[],
        field: "Type",
        look: "((Codec.number 3).and fun _ => Codec.number 1)",
        of_type: "(fun (_, type) => firstType type)",
        unknown: Some(("HttpFrame", "HTTP Frame")),
    },
    Protocol {
        space: "Http3",
        name: "Frame",
        only: &[],
        field: "Type",
        look: "VarInt.codec",
        of_type: "(fun type => firstType type.value)",
        unknown: Some(("FrameFormat", "HTTP/3 Frame Format")),
    },
    Protocol {
        space: "WebTransport",
        name: "Capsule",
        only: &[],
        field: "Type",
        look: "VarInt.codec",
        of_type: "(fun type => firstType type.value)",
        unknown: Some(("Http.Capsule", "Capsule")),
    },
    Protocol {
        space: "Sctp",
        name: "Chunk",
        only: &[],
        field: "Chunk Type",
        look: "(Codec.number 1)",
        of_type: "firstType",
        unknown: Some(("AnyChunk", "Any Chunk")),
    },
    Protocol {
        space: "Sctp",
        name: "Parameter",
        only: &[],
        field: "Parameter Type",
        look: "(Codec.number 2)",
        of_type: "firstType",
        unknown: Some(("AnyParameter", "Any Parameter")),
    },
    Protocol {
        space: "Sctp",
        name: "Address Parameter",
        only: &["IPv4 Address Parameter", "IPv6 Address Parameter"],
        field: "Parameter Type",
        look: "(Codec.number 2)",
        of_type: "firstType",
        unknown: None,
    },
    Protocol {
        space: "Sctp",
        name: "Cause",
        only: &[],
        field: "Cause Code",
        look: "(Codec.number 2)",
        of_type: "firstType",
        unknown: Some(("AnyCause", "Any Cause")),
    },
    Protocol {
        space: "Dcep",
        name: "Message",
        only: &[],
        field: "Message Type",
        look: "(Codec.number 1)",
        of_type: "firstType",
        unknown: None,
    },
];

/// The frames of a protocol.
pub struct Frames<'a> {
    protocol: &'static Protocol,
    kinds: Vec<Kind<'a>>,
}

/// The frames of one kind, and their first and last type.
struct Kind<'a> {
    packet: &'a Packet<'a>,
    /// Its type in Lean.
    path: String,
    /// How the whole calls it.
    name: String,
    first: u64,
    last: u64,
}

impl<'a> Frames<'a> {
    /// Those of each kind among the structures of a namespace, and among some of others.
    pub fn of(
        space: &str,
        packets: &'a [Packet<'a>],
        elsewhere: &[(&str, &'a Packet<'a>)],
    ) -> Result<Vec<Frames<'a>>> {
        let of = PROTOCOLS.iter().filter(|own| own.space == space);
        of.map(|protocol| Frames::one(protocol, packets, elsewhere)).collect()
    }

    fn one(
        protocol: &'static Protocol,
        packets: &'a [Packet<'a>],
        elsewhere: &[(&str, &'a Packet<'a>)],
    ) -> Result<Frames<'a>> {
        let kind = |packet: &'a Packet<'a>, path: String| {
            let own = packet.called.strip_suffix(protocol.name)?.strip_suffix(' ')?;
            let is_unknown = protocol.unknown.is_some_and(|(_, said)| said == packet.drawn.name);
            if is_unknown || !protocol.only.is_empty() && !protocol.only.contains(&packet.called) {
                return None;
            }
            let name = lean::name(&snake(own));
            // Nobody would look for one that is left out here.
            let types = packet.types(protocol.field);
            let types =
                types.with_context(|| format!("{} does not say its {}", packet.called, protocol.field));
            Some(types.map(|(first, last)| Kind { packet, path, name, first, last }))
        };
        let own = packets.iter().filter_map(|packet| kind(packet, packet.name.clone()));
        let others =
            elsewhere.iter().filter_map(|(of, packet)| kind(packet, format!("{of}.{}", packet.name)));
        let mut kinds: Vec<Kind> = own.chain(others).collect::<Result<_>>()?;
        kinds.sort_by_key(|kind| kind.first);
        ensure!(kinds.is_sorted_by(|one, next| one.last < next.first), "two frames have the same type");
        Ok(Frames { protocol, kinds })
    }

    /// Whether all of them are written that `shapes` knows, so that the whole can be. What stands for one that nobody knows can be of another
    /// namespace.
    pub fn is_ready(&self, shapes: &BTreeMap<String, Shape>, is_here: impl Fn(&str) -> bool) -> bool {
        let unknown = self.protocol.unknown.map(|(_, own)| own);
        let all = self.kinds.iter().map(|kind| kind.packet.called).chain(unknown);
        all.filter(|own| is_here(own)).all(|own| shapes.contains_key(own))
    }

    /// What one of them is called.
    pub fn name(&self) -> &'static str {
        self.protocol.name
    }

    /// The type, and how it is written. `shapes` says which frames have no end of their own.
    pub fn lean(&self, shapes: &BTreeMap<String, Shape>) -> Result<(String, Shape)> {
        let Protocol { name: whole, look, of_type, unknown, .. } = self.protocol;
        let word = whole.rsplit(' ').next().unwrap_or(whole).to_lowercase();
        let whole = &camel(whole);
        // One frame that has no end of its own is enough for the whole to have none.
        let is_part = |kind: &Kind| shapes.get(kind.packet.called) == Some(&Shape::Part);
        let has_part = self.kinds.iter().any(is_part);
        let (mut cases, mut kinds, mut types, mut forms) =
            (String::new(), String::new(), String::new(), String::new());
        let form = |structure: &str, said: &str, own: &str, part: &str| {
            let codec = format!("({structure}.codec{part}.called \"{said}\")");
            format!(" {codec}.map .{own} (fun | .{own} {word} => some {word} | _ => none)\n")
        };
        for kind in &self.kinds {
            let Kind { packet, path, name, first, last } = kind;
            let _ = writeln!(cases, "  | {name} ({word} : {path})");
            let _ = writeln!(kinds, "  | .{name} _ => some {first:#04x}");
            let is = match first == last {
                true => format!("type = {first:#04x}"),
                false => format!("{first:#04x} ≤ type ∧ type ≤ {last:#04x}"),
            };
            let word = if types.is_empty() { "if" } else { "else if" };
            let _ = writeln!(types, "  {word} {is} then some {first:#04x}");
            let part = if has_part && !is_part(kind) { ".part" } else { "" };
            let _ = write!(forms, "    | some {first:#04x} =>{}", form(path, &packet.drawn.name, name, part));
        }
        match unknown {
            Some((own, said)) => {
                let _ = writeln!(
                    cases,
                    "  /-- One of a type that is none of these. -/\n  | unknown ({word} : {own})"
                );
                kinds += "  | .unknown _ => none\n";
                let _ = write!(forms, "    | _ =>{}", form(own, said, "unknown", ""));
            }
            None => forms += "    | _ => .never .variant\n",
        }
        let texts: BTreeSet<String> = self.kinds.iter().map(|kind| cited(kind.packet.text)).collect();
        let texts: Vec<String> = texts.into_iter().collect();
        let doc = comment(&format!("A {word} of any kind ({}).", lean::listed(&texts)), 0);
        let form = if has_part { "Part" } else { "Codec" };
        let lean = format!(
            "\n{doc}inductive {whole} where\n{cases}deriving DecidableEq, Repr\n\nnamespace {whole}\n\n\
             /-- The first type of the {word}s of the same kind. -/\ndef kind : {whole} → Option Nat\n{kinds}\n\
             /-- The first type of the {word}s that are of the same kind as one with this type. -/\n\
             def firstType (type : Nat) : Option Nat :=\n{types}  else none\n\n\
             /-- How a {word} is written. -/\ndef codec : {form} {whole} :=\n  .among {look} {of_type} kind fun\n{forms}\n\
             end {whole}\n"
        );
        Ok((lean, if has_part { Shape::Part } else { Shape::Codec }))
    }
}
