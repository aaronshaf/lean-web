//! What is not generated, and why: the functions that are written by hand, what is not there yet, and what the
//! library has no use for.

use std::collections::BTreeSet;
use std::ops::RangeInclusive;

use spectec::env::Outcome;
use spectec::il::*;

use super::exp::Fun;

/// The functions of the source without a clause, which the document defines in its chapter on numerics, have clauses from there
/// (`numerics.rs`). One that has none yet is a constant without a value (`opaque`), so that what uses it is there. A partial one gives an
/// `Option`.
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

/// The functions on numbers that no clause can compute. They are in `Wasm.Base`, each with a theorem that says what it is.
const NUMBERS: &[(&str, Fun)] = &[("floorz", Fun::Total), ("log2z", Fun::Partial), ("sqrtz", Fun::Partial)];

/// Whether a function without clauses is written by hand, and what it is.
pub fn number(x: &str) -> Option<Fun> {
    NUMBERS.iter().find(|(y, _)| *y == x).map(|(_, kind)| *kind)
}

/// What cannot become of a clause, or only for arguments that are too large to compute with, by its function and its places from 1.
/// The generator does not find these out; whatever else no example shows stops it, and so does one of these that an example shows.
/// Each reason names a theorem.
const NEVER: &[(&str, RangeInclusive<usize>, Outcome, &str)] = &[
    (
        "imin_",
        2..=2,
        Outcome::False,
        "it holds wherever the clause before it does not (`min_and_max_are_whole`)",
    ),
    (
        "imax_",
        2..=2,
        Outcome::False,
        "it holds wherever the clause before it does not (`min_and_max_are_whole`)",
    ),
    ("allocmodule", 1..=1, Outcome::False, "it always holds (`functions_get_the_next_addresses`)"),
    ("unrolldt", 1..=1, Outcome::Undefined, "it is always defined (`unrollrt_defined`)"),
    ("clos_deftypes", 2..=2, Outcome::Undefined, TYPES),
    ("clos_valtype", 1..=1, Outcome::Undefined, TYPES),
    ("clos_deftype", 1..=1, Outcome::Undefined, TYPES),
    ("clos_tagtype", 1..=1, Outcome::Undefined, TYPES),
    ("clos_externtype", 1..=1, Outcome::Undefined, TYPES),
    ("clos_moduletype", 1..=1, Outcome::Undefined, TYPES),
    ("alloctypes", 2..=2, Outcome::Undefined, "it takes 2^32 types or more (`alloctypes_defined`)"),
    ("growtable", 1..=1, Outcome::Undefined, "it takes a table of 2^64 elements (`growing_too_far`)"),
    ("mem", 1..=1, Outcome::Undefined, SHARED),
    ("sharedmem", 1..=1, Outcome::Undefined, SHARED),
    ("with_mem", 1..=1, Outcome::Undefined, SHARED),
    // Numbers. The clauses for infinities, NaNs and zeroes come first.
    ("fceil_", 7..=9, Outcome::Undefined, VALUE),
    ("ffloor_", 7..=9, Outcome::Undefined, VALUE),
    ("ftrunc_", 7..=10, Outcome::Undefined, VALUE),
    ("fnearest_", 7..=10, Outcome::Undefined, VALUE),
    ("trunc__", 5..=6, Outcome::Undefined, VALUE),
    ("relaxed_trunc__", 1..=2, Outcome::Undefined, VALUE),
    ("fmin_", 11..=12, Outcome::Undefined, VALUE),
    ("fmax_", 11..=12, Outcome::Undefined, VALUE),
    ("fmin_", 12..=12, Outcome::False, ORDERED),
    ("fmax_", 12..=12, Outcome::False, ORDERED),
    (
        "fpmin_",
        1..=1,
        Outcome::Undefined,
        "whether one number is below another always has an answer (`flt_some`)",
    ),
    (
        "fpmax_",
        1..=1,
        Outcome::Undefined,
        "whether one number is below another always has an answer (`flt_some`)",
    ),
    ("frelaxed_madd_", 1..=1, Outcome::Undefined, "a product always has a result (`fmul_defined`)"),
    ("fsqrt_near_", 1..=1, Outcome::Undefined, "a power of two is always defined (`pow2_eq`)"),
    ("promote__", 1..=2, Outcome::Undefined, "a width with a NaN has a canonical one (`nan_canon`)"),
    ("demote__", 1..=2, Outcome::Undefined, "a width with a NaN has a canonical one (`nan_canon`)"),
    ("nans_", 2..=2, Outcome::Taken, "the results are too many to compute (`mem_nans`)"),
    ("cvtop__", 9..=9, Outcome::False, SAME_SIZE),
    ("lcvtop__", 1..=6, Outcome::Undefined, "every lane can be converted (`conversions_defined`)"),
    (
        "idiv_",
        4..=4,
        Outcome::Undefined,
        "both numbers have a sign where the divisor is not 0 (`divisors_have_a_sign`)",
    ),
    (
        "irem_",
        4..=4,
        Outcome::Undefined,
        "both numbers have a sign where the divisor is not 0 (`divisors_have_a_sign`)",
    ),
    ("inot_", 1..=1, Outcome::Undefined, "every width has the number with only ones (`ones_are_a_number`)"),
    ("irev_", 1..=1, Outcome::False, BITS),
    ("ishl_", 1..=1, Outcome::False, BITS),
    ("ishr_", 1..=2, Outcome::False, BITS),
    ("irotl_", 1..=1, Outcome::False, BITS),
    ("irotr_", 1..=1, Outcome::False, BITS),
    ("lanes_", 1..=2, Outcome::Undefined, "every vector has its bytes (`ibytes_isSome`)"),
    ("ivbitmaskop_", 1..=1, Outcome::Undefined, "every vector has its lanes (`lanes_isSome`)"),
];
const SHARED: &str = "whether a memory is shared always has an answer (`is_shared_defined`)";
const VALUE: &str = "what is no infinity and no NaN has a value (`number_cases`)";
const ORDERED: &str = "of two numbers one is not above the other (`values_are_ordered`)";
const BITS: &str =
    "a number of N bits has N of them, which can be taken apart at each place (`bits_have_the_width`)";
const SAME_SIZE: &str = "the type of the operation says the same (`reinterpreting_keeps_the_size`)";

/// Where a number stays one of a larger type that the official form converts to a smaller one, by the definition: the conversion, and the
/// theorem of `Wasm.Test.Conversions` that nothing changes, or says what does (`docs/spec-issues/wasm-conversions-in-sums.md`).
const LARGER: &[(&str, &str, &str)] = &[
    (
        "BsN",
        "(((n : nat <:> int) - ((2 ^ 7) : nat <:> int)) : int <:> nat)",
        "the source is meant and not the official form (`sN_agrees_from_zero`, `sN_differs`)",
    ),
    (
        "BsN",
        "(i!`%`_sN.0 : int <:> nat)",
        "the source is meant and not the official form (`sN_agrees_from_zero`, `sN_differs`)",
    ),
    ("BuN", "(((n : nat <:> int) - ((2 ^ 7) : nat <:> int)) : int <:> nat)", "`uN_agrees`"),
    ("Step", "((($size(nt) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step", "((($vsize(V128_vectype) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step", "(((N : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step", "(((n : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_read", "((($size(nt) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_read", "((($vsize(V128_vectype) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_read", "((($zsize(zt) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    (
        "Step_read",
        "((((K * M!`%`_M.0) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)",
        "every width has whole bytes, and so have several (`bounds_agree`, `products_are_whole`)",
    ),
    ("Step_read", "((((k * K) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", "`lanes_are_whole`"),
    (
        "Step_read",
        "((((n * $zsize(zt)) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)",
        "every width has whole bytes, and so have several (`bounds_agree`, `products_are_whole`)",
    ),
    ("Step_read", "(((N : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_read", "(((n : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_shared", "((($size(nt) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_shared", "((($vsize(V128_vectype) : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_shared", "(((N : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Step_shared", "(((n : nat <:> rat) / (8 : nat <:> rat)) : rat <:> nat)", BYTES),
    ("Tfrac", "(p : rat <:> nat)", "the source is meant and not the official form (`rest_of_a_fraction`)"),
    ("Thexfrac", "(p : rat <:> nat)", "the source is meant and not the official form (`rest_of_a_fraction`)"),
    (
        "Thexmant",
        "(q : rat <:> nat)",
        "the source is meant and not the official form (`fraction_of_a_number`)",
    ),
    ("Tmant", "(q : rat <:> nat)", "the source is meant and not the official form (`fraction_of_a_number`)"),
    (
        "document_idiv_",
        "((($signed_(N, i_1!`%`_iN.0) : int <:> rat) / ($signed_(N, i_2!`%`_iN.0) : int <:> rat)) : rat <:> nat)",
        EQUATION,
    ),
    (
        "document_irem_",
        "($truncz(((i_1!`%`_iN.0 : nat <:> rat) / (i_2!`%`_iN.0 : nat <:> rat))) : int <:> nat)",
        REMAINDER,
    ),
    (
        "irem_",
        "($truncz(((i_1!`%`_iN.0 : nat <:> rat) / (i_2!`%`_iN.0 : nat <:> rat))) : int <:> nat)",
        REMAINDER,
    ),
    ("irotl_", "(((N : nat <:> int) - (n : nat <:> int)) : int <:> nat)", EQUATION),
    ("irotr_", "(((N : nat <:> int) - (n : nat <:> int)) : int <:> nat)", EQUATION),
    ("ishl_", "(((N : nat <:> int) - (n : nat <:> int)) : int <:> nat)", EQUATION),
    ("ishr_", "((((N : nat <:> int) - (n : nat <:> int)) - (1 : nat <:> int)) : int <:> nat)", EQUATION),
    ("ishr_", "(((N : nat <:> int) - (n : nat <:> int)) : int <:> nat)", EQUATION),
    (
        "utf8single",
        "(((b_1!`%`_byte.0 : nat <:> int) - (192 : nat <:> int)) : int <:> nat)",
        "`utf8_first_bytes`",
    ),
    (
        "utf8single",
        "(((b_1!`%`_byte.0 : nat <:> int) - (224 : nat <:> int)) : int <:> nat)",
        "`utf8_first_bytes`",
    ),
    (
        "utf8single",
        "(((b_1!`%`_byte.0 : nat <:> int) - (240 : nat <:> int)) : int <:> nat)",
        "`utf8_first_bytes`",
    ),
];
const REMAINDER: &str =
    "the quotient of two numbers that are not negative is none either (`remainders_agree`)";
const EQUATION: &str = "what is equal to a natural number is one (`equal_to_a_natural_number`)";
const BYTES: &str = "every width has whole bytes (`bounds_agree`, `widths_are_whole`)";

/// The clauses that repeat what other clauses of the function give, by their places from 1. The document writes such cases beside the
/// general one, as `\fneg_N(\pm \infty) = \mp \infty` beside `\fneg_N(\pm q) = \mp q`. No example can show that one of these is
/// there: the generator leaves each out and looks, and stops where one makes a difference, or where another one makes none. So a mistake
/// in one of these only counts where some example sees it.
const REPEATED: &[(&str, RangeInclusive<usize>)] = &[
    ("cunpack", 2..=3),
    ("demote__", 7..=7),
    ("fabs_", 1..=6),
    ("fadd_", 7..=8),
    ("fadd_", 13..=13),
    ("fadd_", 15..=22),
    ("fceil_", 5..=5),
    ("fdiv_", 21..=22),
    ("feq_", 1..=4),
    ("ffloor_", 5..=5),
    ("ffloor_", 7..=7),
    ("fge_", 10..=11),
    ("fgt_", 10..=11),
    ("fle_", 10..=11),
    ("flt_", 10..=11),
    ("fma_", 15..=18),
    ("fma_", 27..=34),
    ("fma_", 39..=42),
    ("fmax_", 9..=9),
    ("fmin_", 10..=10),
    ("fmul_", 13..=16),
    ("fmul_", 25..=26),
    ("fmul_", 29..=30),
    ("fne_", 1..=4),
    ("fnearest_", 5..=5),
    ("fnearest_", 7..=7),
    ("fneg_", 1..=6),
    ("fsqrt_", 3..=3),
    ("fsub_", 7..=8),
    ("fsub_", 13..=13),
    ("fsub_", 15..=22),
    ("ftrunc_", 5..=5),
    ("ftrunc_", 7..=7),
    ("ieee_", 1..=1),
    ("trunc__", 1..=4),
    ("trunc__", 9..=12),
];

/// Whether other clauses give what this one gives.
pub fn is_repeated(x: &str, clause: usize) -> bool {
    REPEATED.iter().any(|(y, places)| *y == x && places.contains(&(clause + 1)))
}

/// Everything that is said to repeat something, with places from 0.
pub fn repeated() -> impl Iterator<Item = (&'static str, usize)> {
    REPEATED.iter().flat_map(|(x, places)| places.clone().map(|i| (*x, i - 1)))
}

/// What the evaluator cannot compute, since the results are too many, by the function and the theorem that says what it is for all
/// arguments: changes that lead to such a result are not counted.
const TOO_LARGE: &[(&str, &str)] = &[
    ("nans_", "mem_nans"),
    ("promote__", "promote_nan"),
    ("demote__", "promote_nan"),
    ("fsqrt_", "fsqrt_nan"),
    ("frelaxed_min_", "fmin_nan"),
    ("frelaxed_max_", "fmax_nan"),
];

/// The theorem about what is too large to compute.
pub fn too_large(x: &str) -> Option<&'static str> {
    TOO_LARGE.iter().find(|(y, _)| *y == x).map(|(_, theorem)| *theorem)
}

/// The functions that give the same with two of their arguments in the other order, and the places of these. Each is a theorem of
/// `Wasm.Symmetric`, with the function's name.
const SYMMETRIC: &[(&str, usize, usize)] = &[
    ("bitand", 0, 1),
    ("bitor", 0, 1),
    ("bitxor", 0, 1),
    ("iadd_", 1, 2),
    ("imul_", 1, 2),
    ("iand_", 1, 2),
    ("ior_", 1, 2),
    ("ixor_", 1, 2),
    ("ieq_", 1, 2),
    ("ine_", 1, 2),
    ("imin_", 2, 3),
    ("imax_", 2, 3),
    ("iadd_sat_", 2, 3),
    ("iavgr_", 2, 3),
    ("iq15mulr_sat_", 2, 3),
    ("irelaxed_q15mulr_", 2, 3),
    ("fadd_", 1, 2),
    ("fmul_", 1, 2),
    ("fmin_", 1, 2),
    ("fmax_", 1, 2),
    ("feq_", 1, 2),
    ("fne_", 1, 2),
    ("fma_", 1, 2),
    ("frelaxed_madd_", 1, 2),
    ("frelaxed_nmadd_", 1, 2),
    ("ivmul_", 1, 2),
    ("ivdot_", 1, 2),
    ("ivdot_sat_", 1, 2),
];

/// The functions that do for each lane what another one does for numbers: the places of that one and of the vectors. With one that is in
/// `SYMMETRIC` they are the same in either order too, which is a theorem of `Wasm.Symmetric` for each.
const FOR_EACH_LANE: &[(&str, usize, usize, usize)] = &[
    ("ivbinop_", 1, 2, 3),
    ("ivbinopsx_", 1, 3, 4),
    ("ivbinopsxnd_", 1, 3, 4),
    ("fvbinop_", 1, 2, 3),
    ("ivrelop_", 1, 2, 3),
    ("fvrelop_", 1, 2, 3),
    ("fvternop_", 1, 2, 3),
    ("ivextbinop__", 2, 7, 8),
];

/// Whether a call gives the same with these two arguments in the other order.
pub fn is_symmetric(f: &str, args: &[Arg], i: usize, j: usize) -> bool {
    let has = |f: &str| SYMMETRIC.iter().any(|(g, ..)| *g == f);
    let of_function = |k: usize| matches!(&args[k].it, DefA(g) if has(&g.it));
    // The signs of the two vectors have to be the same.
    let same_signs =
        f != "ivextbinop__" || matches!((&args[3].it, &args[4].it), (ExpA(a), ExpA(b)) if eq_exp(a, b));
    SYMMETRIC.contains(&(f, i, j))
        || FOR_EACH_LANE
            .iter()
            .any(|(g, k, a, b)| *g == f && (*a, *b) == (i, j) && of_function(*k) && same_signs)
}

/// How many single mistakes in a clause no example finds, by its function and its places from 1, and why: the function is the same with
/// them, or a theorem says what it is for all arguments. Another number stops the generator.
const NOT_FOUND: &[(&str, RangeInclusive<usize>, usize, &str)] = &[
    ("allocdatas", 2..=2, 1, "there is only one type of data segments"),
    ("allocmem", 1..=1, 7, "`allocating_a_memory`"),
    ("cont", 1..=1, 2, "below 0x80 the difference is undefined"),
    ("free_instr", 30..=30, 2, NOTHING_FREE),
    ("free_instr", 45..=49, 2, NOTHING_FREE),
    ("growmem", 1..=1, 31, "`growing_a_memory`"),
    ("growtable", 1..=1, 14, "`growing_a_table`"),
    ("iabs_", 1..=1, 3, "0 is its own negative"),
    ("imax_", 2..=2, 3, EQUAL),
    ("imax_", 3..=3, 2, EQUAL),
    ("imin_", 2..=2, 3, EQUAL),
    ("imin_", 3..=3, 2, EQUAL),
    ("ineg_", 1..=1, 1, "it is taken modulo 2^N"),
    ("inv_signed_", 2..=2, 3, "the clause before it has the number 0"),
    ("memacts", 2..=2, 11, "`beginning_a_shared_memory`"),
    ("irelaxed_swizzle_lane_", 1..=1, 1, LENGTH),
    ("irelaxed_swizzle_lane_", 3..=3, 1, LENGTH),
    ("isub_", 1..=1, 1, "it is taken modulo 2^N"),
    ("iswizzle_lane_", 1..=1, 1, LENGTH),
    ("min", 1..=1, 2, EQUAL),
    ("minat", 1..=1, 3, EQUAL),
    ("sat_s_", 1..=1, 2, AT_THE_END),
    ("sat_s_", 2..=2, 4, AT_THE_END),
    ("sat_u_", 1..=1, 3, AT_THE_END),
    ("sat_u_", 2..=2, 4, AT_THE_END),
    ("signed_", 2..=2, 1, "the clause before it has that number"),
    ("subst_all_memtype", 1..=1, 2, "a memory's type has no variables"),
    ("number", 2..=2, 1, LENGTH),
    ("inv_fbits_", 1..=1, 1, LENGTH),
    ("pow2", 1..=1, 3, "both clauses give 1 at 0 (`both_clauses_at_zero`)"),
    ("truncz", 1..=1, 1, "both clauses give 0 at 0 (`both_clauses_at_zero`)"),
    (
        "fexp_",
        1..=1,
        6,
        "only a positive number has a logarithm, and both clauses give the smallest exponent (`exponents`)",
    ),
    ("fsqrt_float_", 1..=1, 1, "`sqrt_iff`"),
    ("fceil_", 7..=7, 3, POSITIVE),
    ("ftrunc_", 8..=8, 3, POSITIVE),
    ("fnearest_", 8..=8, 3, POSITIVE),
    ("fmin_", 11..=11, 1, SAME_VALUE),
    ("fmin_", 12..=12, 4, SAME_VALUE),
    ("fmax_", 11..=11, 1, SAME_VALUE),
    ("fmax_", 12..=12, 4, SAME_VALUE),
    ("flt_", 12..=12, 1, SAME_VALUE),
    ("fgt_", 12..=12, 1, SAME_VALUE),
    ("fle_", 12..=12, 1, SAME_VALUE),
    ("fge_", 12..=12, 1, SAME_VALUE),
    ("relaxed2", 2..=2, 1, "only the first one matters in the deterministic profile"),
    ("relaxed4", 2..=2, 9, "only the first one matters in the deterministic profile"),
    ("frelaxed_min_", 5..=6, 3, "the smaller zero is one of the others (`relaxed_zeroes`)"),
    ("frelaxed_max_", 5..=6, 3, "the larger zero is one of the others (`relaxed_zeroes`)"),
    ("trunc__", 5..=5, 5, SIGN),
    ("trunc__", 6..=6, 9, SIGN),
    ("trunc__", 13..=13, 16, SIGN),
    ("trunc__", 14..=14, 11, SIGN),
    ("relaxed_trunc__", 1..=1, 3, SIGN),
    ("relaxed_trunc__", 2..=2, 12, SIGN),
    ("relaxed_trunc__", 4..=4, 15, "and `truncated_with_or_without_a_sign`"),
    ("relaxed_trunc__", 5..=5, 12, SIGN),
    ("cvtop__", 8..=9, 1, SAME_SIZE),
];
const LENGTH: &str = "only the length matters there";
const POSITIVE: &str = "without its sign the number is above 0 (`numbers_are_positive`)";
const SAME_VALUE: &str =
    "equal numbers have a clause before, or it does not matter which one is given (`values_are_ordered`)";
const SIGN: &str = "truncating keeps the sign, so one of the two conditions always holds (`truncating_keeps_the_sign`, `truncated_to_zero`)";
const NOTHING_FREE: &str = "no index is free in a type of numbers or in a shape";
const EQUAL: &str = "it only matters which of two equal ones is given, or the condition always holds";
const AT_THE_END: &str = "the last number that is not cut off is what it would be cut off to";
const TYPES: &str = "it takes more than 2^32 types (`clos_deftypes_defined`)";

/// Why no example shows something, where it is in the list.
pub fn never(x: &str, clause: usize, outcome: Outcome) -> Option<&'static str> {
    NEVER
        .iter()
        .find(|(y, places, o, _)| *y == x && places.contains(&(clause + 1)) && *o == outcome)
        .map(|(.., why)| *why)
}

/// How many mistakes in a clause no example has to find, and why.
pub fn not_found(x: &str, clause: usize) -> Option<(usize, &'static str)> {
    NOT_FOUND
        .iter()
        .find(|(y, places, ..)| *y == x && places.contains(&(clause + 1)))
        .map(|(_, _, n, why)| (*n, *why))
}

/// Where the list of conversions that are left out is not what the generator left out in the source: a conversion of which no theorem says
/// that it changes nothing, and one that is not there any more.
pub fn larger(found: &BTreeSet<(Name, String)>) -> Vec<String> {
    let known: BTreeSet<(Name, String)> =
        LARGER.iter().map(|(x, e, _)| (Name::from(*x), e.to_string())).collect();
    let new = found
        .difference(&known)
        .map(|(x, e)| format!("{x}: no theorem says that this can stay a larger number: {e}"));
    let gone = known.difference(found).map(|(x, e)| format!("{x}: this is not left out any more: {e}"));
    new.chain(gone).collect()
}

/// Everything that is said to be impossible, with places from 0.
pub fn impossible() -> impl Iterator<Item = (Name, usize, Outcome)> {
    NEVER.iter().flat_map(|(x, places, outcome, _)| places.clone().map(|i| (Name::from(*x), i - 1, *outcome)))
}

/// The clauses that have mistakes which no example finds, by their function and their place from 0.
pub fn with_mistakes() -> impl Iterator<Item = (&'static str, usize)> {
    NOT_FOUND.iter().flat_map(|(x, places, ..)| places.clone().map(|i| (*x, i - 1)))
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
        DecD(x, ..) if number(&x.it).is_some() => Status::Replaced("by hand, since no clause can compute it"),
        DecD(x, _, _, clauses) if clauses.is_empty() && !super::is_open(x, d) => {
            Status::NotYet("a function that the document defines, without clauses")
        }
        DecD(..) => Status::Generated("functions"),
    };
    Some(known)
}
