//! What is not generated, and why: the functions that are written by hand, what is not there yet, and what the
//! library has no use for.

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
