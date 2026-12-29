//! What is not generated, and why: the functions that are written by hand, what is not there yet, and what the
//! library has no use for.

use spectec::env::Outcome;
use spectec::il::*;

use super::exp::Fun;

/// The functions of the source without a clause, which the document defines in its prose, are to be written by
/// hand. Those that are not there yet are constants without a value (`opaque`), so that what uses them is there. A
/// partial one gives an `Option`.
const PARTIAL: &[&str] = &[
    // The parts of a sequence, whose lengths have to add up.
    "inv_concat_",
    "inv_concatn_",
    // Values from their bits and bytes, of which there have to be as many as the type has.
    "inv_ibits_",
    "inv_fbits_",
    "inv_ibytes_",
    "inv_fbytes_",
    "inv_nbytes_",
    "inv_vbytes_",
    "inv_zbytes_",
    "inv_cbytes_",
    "inv_lanes_",
    // A type index has no sign.
    "s33_to_u32",
    // Between types of one size, and to a floating-point format that there is.
    "reinterpret__",
    "convert__",
    "ieee_",
];

/// Functions with clauses that do not say how to compute them. The generator writes what the clauses say as a
/// proposition, `Spec.<name>_clauses`, and the library proves that the function is the one that satisfies them.
const DEFINED: &[(&str, Fun, &str)] = &[(
    "utf8single",
    Fun::Total,
    "by hand, since its clauses only say of which bytes a character is the number",
)];

/// What cannot become of a clause, or only for arguments that are too large to compute with, by its function and its place from 1.
/// The generator does not find these out; whatever else no example shows stops it, and so does one of these that an example shows.
/// Each reason is a theorem in `Wasm.Test.Never`.
const NEVER: &[(&str, usize, Outcome, &str)] = &[
    ("imin_", 2, Outcome::False, "it holds wherever the clause before it does not (`min_and_max_are_whole`)"),
    ("imax_", 2, Outcome::False, "it holds wherever the clause before it does not (`min_and_max_are_whole`)"),
    ("allocmodule", 1, Outcome::False, "it always holds (`functions_get_the_next_addresses`)"),
    ("unrolldt", 1, Outcome::Undefined, "it is always defined (`unrollrt_defined`)"),
    ("clos_deftypes", 2, Outcome::Undefined, TYPES),
    ("clos_valtype", 1, Outcome::Undefined, TYPES),
    ("clos_deftype", 1, Outcome::Undefined, TYPES),
    ("clos_tagtype", 1, Outcome::Undefined, TYPES),
    ("clos_externtype", 1, Outcome::Undefined, TYPES),
    ("clos_moduletype", 1, Outcome::Undefined, TYPES),
    ("alloctypes", 2, Outcome::Undefined, "it takes 2^32 types or more (`alloctypes_defined`)"),
    ("growtable", 1, Outcome::Undefined, "it takes a table of 2^64 elements (`growing_too_far`)"),
];

const TYPES: &str = "it takes more than 2^32 types (`clos_deftypes_defined`)";

/// Why no example shows something, where it is in the list.
pub fn never(x: &str, clause: usize, outcome: Outcome) -> Option<&'static str> {
    NEVER.iter().find(|(y, i, o, _)| *y == x && *i == clause + 1 && *o == outcome).map(|(.., why)| *why)
}

/// Everything that is said to be impossible, with places from 0.
pub fn impossible() -> impl Iterator<Item = (Name, usize, Outcome)> {
    NEVER.iter().map(|(x, i, outcome, _)| (Name::from(*x), i - 1, *outcome))
}

/// Whether a type is a letter that stands for another one. The document writes values with it.
pub fn is_letter(x: &Id) -> bool {
    x.it.len() == 1
}

/// What a function without clauses is.
pub fn builtin(x: &str) -> Fun {
    if PARTIAL.contains(&x) { Fun::Partial } else { Fun::Total }
}

pub fn defined(x: &str) -> Option<Fun> {
    DEFINED.iter().find(|(y, _, _)| *y == x).map(|(_, kind, _)| *kind)
}

/// What becomes of a definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Status {
    /// It is in the generated modules.
    Generated(&'static str),
    /// Something else stands for it.
    Replaced(&'static str),
    NotYet(&'static str),
    LeftOut(&'static str),
}

/// What becomes of a definition of the file, if the generator can write it.
pub fn status(d: &DefK, file: &str) -> Option<Status> {
    let file = file.rsplit('/').next().unwrap_or(file);
    let known = match d {
        // Hints say how the document shows a definition.
        HintD(..) | RecD(_) => return None,
        _ if file.starts_with("X.") => {
            Status::LeftOut("the document shows its notation with it, in the chapter on conventions")
        }
        GramD(..) if file.starts_with("6.") => Status::NotYet("the grammars of the text format"),
        GramD(..) => Status::Generated("grammars"),
        RelD(..) => Status::Generated("relations"),
        TypD(x, ..) if super::types::own(&x.it).is_some() => Status::Replaced("a type that Lean has"),
        TypD(x, ..) if is_letter(x) => Status::Replaced("a letter for a type, which is written itself"),
        TypD(..) => Status::Generated("types"),
        DecD(x, ..) if defined(&x.it).is_some() => {
            Status::Replaced(DEFINED.iter().find(|(y, ..)| **y == *x.it).map_or("", |(_, _, why)| why))
        }
        DecD(x, _, _, clauses) if clauses.is_empty() && !super::is_open(x, d) => {
            Status::NotYet("the functions that the document defines in its prose")
        }
        DecD(..) => Status::Generated("functions"),
    };
    Some(known)
}
