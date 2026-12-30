/-!
# Sets of characters

The properties of Unicode that the characters of an identifier have, as `cargo xtask gen` writes them.
-/

namespace Shaders.Syntax

/-- Code points in ranges that do not meet, both ends included, as a search tree: the ranges below the one of a node are to its left,
and those above it to its right. -/
inductive Ranges where
  | none
  | node (left : Ranges) (low high : Nat) (right : Ranges)

/-- Whether a code point is in one of the ranges. -/
def Ranges.has : Ranges → Nat → Bool
  | none, _ => false
  | node left low high right, n =>
    match Nat.blt n low, Nat.blt high n with
    | true, _ => left.has n
    | _, true => right.has n
    | _, _ => true

end Shaders.Syntax
