/-!
# Sequences of UTF-16 code units

The String type of the specification (§6.1.4): "the set of all ordered sequences of zero or more
16-bit unsigned integer values". String literals in algorithms and the exact model's strings (spec
012 FR5) are values of `Ecma.Utf16`.

A sequence is packed into two numbers: how many units it has, and one number that holds unit `i` at
bits `16 * i` to `16 * i + 15`. Comparing, concatenating and slicing are then a few operations on
natural numbers, which the kernel computes in one step each (spec 011 FR14).
-/

namespace Ecma

/-- A sequence of UTF-16 code units (§6.1.4). Written `u%"text"` for the units of a Lean string. -/
structure Utf16 where
  /-- How many code units there are. -/
  length : Nat
  /-- The units: unit `i` is `bits / 2 ^ (16 * i) % 65536`. -/
  bits   : Nat
  /-- Nothing lies beyond the last unit, so equal sequences are equal values. -/
  valid  : Nat.blt bits (2 ^ (16 * length)) = true
deriving DecidableEq, Repr

namespace Utf16

/-- The code units of a code point (§11.1.1, UTF16EncodeCodePoint). -/
def unitsOfCodePoint (cp : Nat) : List Nat :=
  if cp ≤ 0xFFFF then [cp]
  else [(cp - 0x10000) / 0x400 + 0xD800, (cp - 0x10000) % 0x400 + 0xDC00]

/-- The code units of a Lean string. For the elaborator and for tools. -/
def unitsOfString (s : String) : List Nat :=
  s.toList.flatMap fun c => unitsOfCodePoint c.toNat

/-- How many code units a run makes a sequence of at most: 2^28 - 1. The bits are one number, and compiled code ends when it shifts by
2^32 bits or more. This is a limit of the representation, below those of the engines (`docs/open-points.md`, spec 011 FR8). -/
def maxLength : Nat := 268435455

/-- The packed form of a list of units, each cut to 16 bits. -/
def packBits : List Nat → Nat
  | [] => 0
  | u :: us => u % 65536 + 65536 * packBits us

theorem packBits_lt (us : List Nat) : packBits us < 2 ^ (16 * us.length) := by
  induction us with
  | nil => simp [packBits]
  | cons u us ih =>
    have h : 2 ^ (16 * (u :: us).length) = 65536 * 2 ^ (16 * us.length) := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hu : u % 65536 < 65536 := Nat.mod_lt _ (by decide)
    rw [packBits, h]
    omega

/-- The sequence with the given units, each cut to 16 bits. -/
def ofUnits (us : List Nat) : Utf16 where
  length := us.length
  bits   := packBits us
  valid  := by simpa [Nat.blt_eq] using packBits_lt us

/-- The sequence of code units of a Lean string. For the elaborator and for tools. -/
def ofString (s : String) : Utf16 := ofUnits (unitsOfString s)

/-- `u%"text"` is the sequence of code units of `text`, as two numerals. -/
syntax:max (name := utf16Lit) "u%" noWs str : term

macro_rules
  | `(u%$s:str) => do
    let us := unitsOfString s.getString
    let len := Lean.Syntax.mkNumLit (toString us.length)
    let bits := Lean.Syntax.mkNumLit (toString (packBits us))
    -- `valid` compares with a power of two that has 16 bits for each unit. The elaborator gives up on
    -- powers above a threshold, 2 ^ 256 by default, which is 16 units.
    `(set_option exponentiation.threshold 16777216 in (Ecma.Utf16.mk $len $bits rfl : Ecma.Utf16))

/-- spec 012 FR5: a string is its code units, `length` of them, the first in the lowest bits. -/
example : u%"ab" = ⟨2, 0x00620061, rfl⟩ := rfl
/-- spec 012 FR5: a code point above U+FFFF is a surrogate pair. -/
example : u%"😀" = ofUnits [0xD83D, 0xDE00] := by decide
/-- spec 012 FR5: the literal and the conversion of a Lean string agree. -/
example : u%"IsLooselyEqual" = ofString "IsLooselyEqual" := by decide
/-- spec 010 FR4: a literal of more than 16 code units needs no option where it is written. -/
example : u%"%FinalizationRegistry.prototype%".length = 32 := rfl

end Utf16

end Ecma
