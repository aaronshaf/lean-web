//! All frames of a protocol as one type: which one stands somewhere is told by its type, a number at its beginning.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Result, ensure};

use super::packet::{Packet, snake};
use super::{cited, placed};
use crate::layout::Shape;
use crate::lean::{self, comment};

/// How the type of a frame is read, what it is of that, and what stands for a frame of a type that nobody knows, in Lean and in the text.
struct Protocol {
    space: &'static str,
    look: &'static str,
    of_type: &'static str,
    unknown: Option<(&'static str, &'static str)>,
}

const PROTOCOLS: [Protocol; 3] = [
    Protocol { space: "Quic", look: "VarInt.least", of_type: "firstType", unknown: None },
    Protocol {
        space: "Http2",
        look: "((Codec.number 3).and fun _ => Codec.number 1)",
        of_type: "(fun (_, type) => firstType type)",
        unknown: Some(("HttpFrame", "HTTP Frame")),
    },
    Protocol {
        space: "Http3",
        look: "VarInt.codec",
        of_type: "(fun type => firstType type.value)",
        unknown: Some(("FrameFormat", "HTTP/3 Frame Format")),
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
    /// How the whole calls it.
    name: String,
    first: u64,
    last: u64,
}

impl<'a> Frames<'a> {
    /// Those among the structures of a namespace, if it is one of a protocol with frames.
    pub fn of(space: &str, packets: &'a [Packet<'a>]) -> Result<Option<Frames<'a>>> {
        let Some(protocol) = PROTOCOLS.iter().find(|own| own.space == space) else { return Ok(None) };
        let kind = |packet: &'a Packet<'a>| {
            let (_, own) = placed(protocol.space, &packet.drawn.name);
            let name = lean::name(&snake(own.strip_suffix(" Frame")?));
            let (first, last) = packet.types()?;
            Some(Kind { packet, name, first, last })
        };
        let mut kinds: Vec<Kind> = packets.iter().filter_map(kind).collect();
        kinds.sort_by_key(|kind| kind.first);
        ensure!(kinds.is_sorted_by(|one, next| one.last < next.first), "two frames have the same type");
        Ok(Some(Frames { protocol, kinds }))
    }

    /// The type, and how it is written. `shapes` says which frames have no end of their own.
    pub fn lean(&self, shapes: &BTreeMap<String, Shape>) -> Result<String> {
        let Protocol { look, of_type, unknown, .. } = self.protocol;
        // One frame that has no end of its own is enough for the whole to have none.
        let is_part = |kind: &Kind| shapes.get(&kind.packet.drawn.name) == Some(&Shape::Part);
        let has_part = self.kinds.iter().any(is_part);
        let (mut cases, mut kinds, mut types, mut forms) =
            (String::new(), String::new(), String::new(), String::new());
        let form = |structure: &str, said: &str, own: &str, part: &str| {
            let codec = format!("({structure}.codec{part}.called \"{said}\")");
            format!(" {codec}.map .{own} (fun | .{own} frame => some frame | _ => none)\n")
        };
        for kind in &self.kinds {
            let Kind { packet, name, first, last } = kind;
            let _ = writeln!(cases, "  | {name} (frame : {})", packet.name);
            let _ = writeln!(kinds, "  | .{name} _ => some {first:#04x}");
            let is = match first == last {
                true => format!("type = {first:#04x}"),
                false => format!("{first:#04x} ≤ type ∧ type ≤ {last:#04x}"),
            };
            let word = if types.is_empty() { "if" } else { "else if" };
            let _ = writeln!(types, "  {word} {is} then some {first:#04x}");
            let part = if has_part && !is_part(kind) { ".part" } else { "" };
            let _ = write!(
                forms,
                "    | some {first:#04x} =>{}",
                form(&packet.name, &packet.drawn.name, name, part)
            );
        }
        match unknown {
            Some((own, said)) => {
                let _ = writeln!(
                    cases,
                    "  /-- One of a type that is none of these. -/\n  | unknown (frame : {own})"
                );
                kinds += "  | .unknown _ => none\n";
                let _ = write!(forms, "    | _ =>{}", form(own, said, "unknown", ""));
            }
            None => forms += "    | _ => .never .variant\n",
        }
        let texts: BTreeSet<String> = self.kinds.iter().map(|kind| cited(kind.packet.text)).collect();
        let texts: Vec<String> = texts.into_iter().collect();
        let doc = comment(&format!("A frame of any kind ({}).", lean::listed(&texts)), 0);
        let word = if has_part { "Part" } else { "Codec" };
        Ok(format!(
            "\n{doc}inductive Frame where\n{cases}deriving DecidableEq, Repr\n\nnamespace Frame\n\n\
             /-- The first type of the frames of the same kind. -/\ndef kind : Frame → Option Nat\n{kinds}\n\
             /-- The first type of the frames that are of the same kind as one with this type. -/\n\
             def firstType (type : Nat) : Option Nat :=\n{types}  else none\n\n\
             /-- How a frame is written. -/\ndef codec : {word} Frame :=\n  .among {look} {of_type} kind fun\n{forms}\n\
             end Frame\n"
        ))
    }
}
