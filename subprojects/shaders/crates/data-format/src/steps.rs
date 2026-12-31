//! The steps that the text has as code, as functions with the names that they have there: those of BC6H (§20.2), and those of ASTC (§23).

use anyhow::{Context as _, Result};

use crate::code::{self, Function, Functions, Type};
use crate::lean::{Module, Text};
use crate::wires;

/// Pieces of code that become a function: their section and their places among the pieces of code there, its name, what it takes, and what it gives.
struct Piece {
    section: &'static str,
    places: &'static [usize],
    name: &'static str,
    takes: &'static str,
    gives: (&'static str, &'static str),
}

/// The names of the values that a color endpoint mode takes.
const V2: &str = "v0 v1";
const V4: &str = "v0 v1 v2 v3";
const V6: &str = "v0 v1 v2 v3 v4 v5";
const V8: &str = "v0 v1 v2 v3 v4 v5 v6 v7";

/// An integer with this name.
const fn int(name: &'static str) -> (&'static str, &'static str) {
    ("Int32", name)
}
const ENDPOINTS: (&str, &str) = ("Color × Color", "(e0, e1)");
const TWO: (&str, &str) = ("Int32 × Int32", "(C0, C1)");
/// What the head of a function says.
const ITSELF: (&str, &str) = ("", "");

const fn piece(
    section: &'static str,
    places: &'static [usize],
    name: &'static str,
    takes: &'static str,
    gives: (&'static str, &'static str),
) -> Piece {
    Piece { section, places, name, takes, gives }
}

const PIECES: &[Piece] = &[
    piece("20.2", &[1], "unquantizedUnsigned", "EPB x", int("unq")),
    piece("20.2", &[2], "unquantizedSigned", "EPB x", int("unq")),
    piece("20.2", &[3], "finishedUnsigned", "i", int("out")),
    piece("20.2", &[4], "finishedSigned", "i", int("out")),
    piece("23.13", &[1], "unquantizedColor", "A B C D", int("unq")),
    piece("23.16", &[1], "unquantizedWeight", "A B C D", int("unq")),
    piece("23.16", &[2], "upTo64", "unq", int("unq")),
    piece("23.14.1", &[11], "bit_transfer_signed", "", ITSELF),
    piece("23.14.1", &[12], "blue_contract", "", ITSELF),
    piece("23.14.1", &[13], "clamp_unorm8", "", ITSELF),
    piece("23.14.1", &[1], "mode0", V2, ENDPOINTS),
    piece("23.14.1", &[2], "mode1", V2, ENDPOINTS),
    piece("23.14.1", &[3], "mode4", V4, ENDPOINTS),
    piece("23.14.1", &[4], "mode5", V4, ENDPOINTS),
    piece("23.14.1", &[5], "mode6", V4, ENDPOINTS),
    piece("23.14.1", &[6], "mode8", V6, ENDPOINTS),
    piece("23.14.1", &[7], "mode9", V6, ENDPOINTS),
    piece("23.14.1", &[8], "mode10", V6, ENDPOINTS),
    piece("23.14.1", &[9], "mode12", V8, ENDPOINTS),
    piece("23.14.1", &[10], "mode13", V8, ENDPOINTS),
    piece("23.14.2", &[1], "mode2", V2, ENDPOINTS),
    piece("23.14.2", &[2], "mode3", V2, ENDPOINTS),
    piece("23.14.2", &[3], "mode7", V4, ENDPOINTS),
    piece("23.14.2", &[4], "decode_mode_11", V6, ENDPOINTS),
    piece("23.14.2", &[5], "mode14", V8, ENDPOINTS),
    piece("23.14.2", &[6], "mode15", V8, ENDPOINTS),
    piece(
        "23.17",
        &[1, 2, 3, 4, 5],
        "infilled",
        "Ds Dt Dr bs bt br Wwidth Wheight Wdepth decode_weight",
        int("i"),
    ),
    piece("23.18.1", &[1], "widened", "C0 C1", TWO),
    piece("23.18.1", &[2], "widenedForSRGB", "C0 C1", TWO),
    piece("23.18.1", &[3], "interpolated", "C0 C1 i", int("C")),
    piece("23.18.2", &[1], "interpolatedHDR", "C0 C1 i", int("Cf")),
    piece("23.20", &[2], "hash52", "", ITSELF),
    piece("23.20", &[1], "select_partition", "", ITSELF),
    piece(
        "23.21",
        &[1],
        "dataSizes",
        "num_partitions single_CEM Wwidth Wheight Wdepth dual_plane trits_in_weight_range quints_in_weight_range \
         bits_in_weight_range base_CEM_class extra_CEM_bits",
        ("Int32 × Int32 × Int32 × Int32", "(num_weights, weight_bits, remaining_bits, num_CEM_pairs)"),
    ),
];

/// The functions that the text uses and does not write down, with how many integers each takes. The library has them.
const OF_THE_LIBRARY: &[(&str, usize)] = &[("clamp", 3), ("signextend", 2), ("count_bits", 1), ("floor", 1)];

pub fn write(text: &Text, out: &mut Module) -> Result<()> {
    let integers = |count: usize| Function { takes: vec![Type::Int; count], gives: Some(Type::Int) };
    let of_the_library = OF_THE_LIBRARY.iter().map(|(name, count)| (name.to_string(), integers(*count)));
    let mut known: Functions = of_the_library.collect();
    // What some steps get: the weight with a number.
    known.insert("decode_weight".to_string(), integers(1));
    for own in PIECES {
        let codes = text.codes(own.section);
        let all = own.places.iter().map(|i| codes.get(i - 1).copied());
        let all: Option<Vec<&str>> = all.collect();
        let all =
            all.with_context(|| format!("§{} has {} pieces of code", own.section, codes.len()))?.join("\n");
        let of = |name| (name, if name == "decode_weight" { Type::Function } else { Type::Int });
        let takes: Vec<(&str, Type)> = own.takes.split_whitespace().map(of).collect();
        let lean = || -> Result<_> {
            let read = code::read(&all)?;
            Ok((code::lean(own.name, &takes, own.gives, &read, &known)?, read))
        };
        let (lean, read) = lean().with_context(|| format!("§{}, {}", own.section, own.name))?;
        let places: Vec<String> = own.places.iter().map(usize::to_string).collect();
        out.define(&format!("§{}, code {}.", own.section, places.join(", ")), &lean);
        let gives = if own.gives == ENDPOINTS { Type::Color } else { Type::Int };
        let own_types = match read.takes {
            Some(own) => {
                Function { takes: own.into_iter().map(|(_, of, _)| of).collect(), gives: read.gives }
            }
            None => Function { takes: takes.iter().map(|(_, of)| *of).collect(), gives: Some(gives) },
        };
        known.insert(own.name.to_string(), own_types);
    }
    let of_wires =
        [("trits", "T", &["t0", "t1", "t2", "t3", "t4"][..]), ("quints", "Q", &["q0", "q1", "q2"][..])];
    for (i, (name, takes, gives)) in of_wires.into_iter().enumerate() {
        let own = text.codes("23.12").get(i).copied().with_context(|| format!("no code for {name}"))?;
        out.define(&format!("§23.12, code {}.", i + 1), &wires::lean(name, takes, gives, own)?);
    }
    Ok(())
}
