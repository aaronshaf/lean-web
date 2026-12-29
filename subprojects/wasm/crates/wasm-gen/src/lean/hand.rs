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

/// How many single mistakes in a clause no example finds, by its function and its place from 1, and why: the function is the same with
/// them, or a theorem of `Wasm.Test.Large` says what it is for all arguments. Another number stops the generator.
const NOT_FOUND: &[(&str, usize, usize, &str)] = &[
    ("allocdatas", 2, 1, "there is only one type of data segments"),
    ("allocmem", 1, 7, "`allocating_a_memory`"),
    ("binop_", 1, 1, "a sum is the same in either order"),
    ("binop_", 3, 1, "a product is the same in either order"),
    ("cont", 1, 2, "below 0x80 the difference is undefined"),
    ("free_instr", 30, 2, NOTHING_FREE),
    ("free_instr", 45, 2, NOTHING_FREE),
    ("free_instr", 46, 2, NOTHING_FREE),
    ("free_instr", 47, 2, NOTHING_FREE),
    ("free_instr", 48, 2, NOTHING_FREE),
    ("free_instr", 49, 2, NOTHING_FREE),
    ("growmem", 1, 29, "`growing_a_memory`"),
    ("growtable", 1, 14, "`growing_a_table`"),
    ("iabs_", 1, 3, "0 is its own negative"),
    ("idiv_", 1, 2, "`division_has_no_result`"),
    ("idiv_", 4, 19, "`division_has_no_result`"),
    ("imax_", 2, 3, EQUAL),
    ("imax_", 3, 2, EQUAL),
    ("imin_", 2, 3, EQUAL),
    ("imin_", 3, 2, EQUAL),
    ("ineg_", 1, 1, "it is taken modulo 2^N"),
    ("inv_signed_", 2, 3, "the clause before it has the number 0"),
    ("irelaxed_swizzle_lane_", 1, 1, "only the length matters there"),
    ("irelaxed_swizzle_lane_", 2, 4, "`relaxed_swizzle_lane`"),
    ("isub_", 1, 1, "it is taken modulo 2^N"),
    ("iswizzle_lane_", 1, 1, "only the length matters there"),
    ("ivmul_", 1, 1, "a product is the same in either order"),
    ("min", 1, 2, EQUAL),
    ("minat", 1, 3, EQUAL),
    ("relop_", 1, 1, "whether two numbers are equal is the same in either order"),
    ("relop_", 2, 1, "whether two numbers are equal is the same in either order"),
    ("sat_s_", 1, 2, AT_THE_END),
    ("sat_s_", 2, 4, AT_THE_END),
    ("sat_u_", 1, 3, AT_THE_END),
    ("sat_u_", 2, 4, AT_THE_END),
    ("signed_", 2, 1, "the clause before it has that number"),
    ("subst_all_memtype", 1, 2, "a memory's type has no variables"),
];
const NOTHING_FREE: &str = "no index is free in a type of numbers or in a shape";
const EQUAL: &str = "it only matters which of two equal ones is given, or the condition always holds";
const AT_THE_END: &str = "the last number that is not cut off is what it would be cut off to";
const TYPES: &str = "it takes more than 2^32 types (`clos_deftypes_defined`)";

/// Why no example shows something, where it is in the list.
pub fn never(x: &str, clause: usize, outcome: Outcome) -> Option<&'static str> {
    NEVER.iter().find(|(y, i, o, _)| *y == x && *i == clause + 1 && *o == outcome).map(|(.., why)| *why)
}

/// How many mistakes in a clause no example has to find, and why.
pub fn not_found(x: &str, clause: usize) -> Option<(usize, &'static str)> {
    NOT_FOUND.iter().find(|(y, i, ..)| *y == x && *i == clause + 1).map(|(_, _, n, why)| (*n, *why))
}

/// Everything that is said to be impossible, with places from 0.
pub fn impossible() -> impl Iterator<Item = (Name, usize, Outcome)> {
    NEVER.iter().map(|(x, i, outcome, _)| (Name::from(*x), i - 1, *outcome))
}

/// The clauses that have mistakes which no example finds, by their function and their place from 0.
pub fn with_mistakes() -> impl Iterator<Item = (&'static str, usize)> {
    NOT_FOUND.iter().map(|(x, i, ..)| (*x, i - 1))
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

/// Whether a grammar of the text format is about characters. The document: "The productions defining lexical syntax and the syntax of
/// values are considered lexical, all others are syntactic", which are about tokens (`text/conventions.rst`). The source has some of
/// the others in its file of values: the document shows lists with its conventions, and indices with modules. And "an `offset` or
/// `align` phrase is considered a single keyword token" (`text/instructions.rst`).
pub fn is_lexical(x: &str, file: &str) -> bool {
    let file = file.rsplit('/').next().unwrap_or(file);
    let is_index = x == "Tlist" || x.trim_end_matches('_').ends_with("idx");
    file.starts_with("6.0-") || file.starts_with("6.1-") && !is_index || ["Toffset", "Talign_"].contains(&x)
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
