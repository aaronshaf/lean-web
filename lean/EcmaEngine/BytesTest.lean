import Ecma.Terms
import EcmaEngine.Binary64.Bits
import EcmaEngine.PrimResult

/-!
# Tests of blocks and bytes

What the bytes of a value are, as V8 writes them, and what blocks hold (§25.1.3, §6.2.9). The kernel runs them.
-/

namespace EcmaEngine.BytesTest

open Ecma Ecma.Machine EcmaEngine.PrimResult

abbrev M : Model := model .v8

/-- The Number with these bits. -/
def num (bits : Nat) : Value M := .num (Binary64.ofBits bits)
def int (n : Int) : Value M := .math (.int n)
def ints (ns : List Int) : List (Value M) := ns.map int

/-- The bytes of a Number in a format. -/
def bytes (bits : Nat) (format : Name) : Given M := given .floatToBytes [.val (num bits), .val (.enum format)]
/-- The Number that bytes in a format stand for. -/
def number (bs : List Int) (format : Name) : Given M := given .floatFromBytes [.list (ints bs), .val (.enum format)]

/-- spec 011 FR2, spec 012 FR1, FR8 (§25.1.3.17): Numbers in the three formats, rounded to the nearest with ties to even: 0.1, the largest
binary16 value and the first Number that rounds to *+∞*, half of the smallest value and a little more, *NaN* and *-0*. -/
theorem floats_as_bytes :
    bytes 0x3FB999999999999A n%"binary16" = .elements (ints [0x66, 0x2E]) ∧
    bytes 0x3FB999999999999A n%"binary32" = .elements (ints [0xCD, 0xCC, 0xCC, 0x3D]) ∧
    bytes 0x3FB999999999999A n%"binary64" = .elements (ints [0x9A, 0x99, 0x99, 0x99, 0x99, 0x99, 0xB9, 0x3F]) ∧
    bytes 0x40EFFDFFAE147AE1 n%"binary16" = .elements (ints [0xFF, 0x7B]) ∧
    bytes 0x40EFFE0000000000 n%"binary16" = .elements (ints [0x00, 0x7C]) ∧
    bytes 0x3E60000000000000 n%"binary16" = .elements (ints [0x00, 0x00]) ∧
    bytes 0x3E6000001AD7F29B n%"binary16" = .elements (ints [0x01, 0x00]) ∧
    bytes 0x7FF8000000000000 n%"binary16" = .elements (ints [0x00, 0x7E]) ∧
    bytes 0x7FF8000000000000 n%"binary32" = .elements (ints [0x00, 0x00, 0xC0, 0x7F]) ∧
    bytes 0x8000000000000000 n%"binary16" = .elements (ints [0x00, 0x80]) := by
  decide +kernel

/-- spec 012 FR1 (§25.1.3.13): bytes as Numbers: a subnormal value, an infinity, and *NaN* whatever its bits. -/
theorem bytes_as_floats :
    number [0x01, 0x00] n%"binary16" = .value (num 0x3E70000000000000) ∧
    number [0x00, 0xFC] n%"binary16" = .value (num 0xFFF0000000000000) ∧
    number [0x01, 0x7C] n%"binary16" = .value (num 0x7FF8000000000000) ∧
    number [0xFF, 0xFF, 0xFF, 0xFF] n%"binary32" = .value (num 0x7FF8000000000000) ∧
    number [0xCD, 0xCC, 0xCC, 0x3D] n%"binary32" = .value (num 0x3FB99999A0000000) ∧
    number [0, 0, 0, 0, 0, 0, 0, 0x80] n%"binary64" = .value (num 0x8000000000000000) := by
  decide +kernel

/-- spec 011 FR2 (§25.1.3.13, §25.1.3.15): integers as bytes, the least significant first, in two's complement. -/
theorem integers_as_bytes :
    given .integerToBytes [.val (int (-2)), .val (int 4)] = .elements (ints [0xFE, 0xFF, 0xFF, 0xFF]) ∧
    given .integerToBytes [.val (int 258), .val (int 2)] = .elements (ints [2, 1]) ∧
    given .signedFromBytes [.list (ints [0xFE, 0xFF])] = .value (int (-2)) ∧
    given .signedFromBytes [.list (ints [0xFF, 0x7F])] = .value (int 32767) ∧
    given .unsignedFromBytes [.list (ints [0xFE, 0xFF])] = .value (int 65534) := by
  decide +kernel

/-- spec 011 FR2, FR8 (§6.2.9.1): a new block is filled with 0. One that this implementation cannot create is a *RangeError*,
which the steps throw, and one that a run has no room for stops it. -/
theorem blocks :
    given (M := M) .newDataBlock [.val (int 3)] = .elements (ints [0, 0, 0]) ∧
    given (M := M) .newDataBlock [.val (int (2 ^ 25 + 1))] = .fault (.limit n%"Data Block size") ∧
    holds (M := M) .canCreateDataBlock [.val (int (2 ^ 47))] = some true ∧
    holds (M := M) .canCreateDataBlock [.val (int (2 ^ 47 + 1))] = some false := by
  decide +kernel

/-- spec 011 FR8 (§6.2.9.1): a run has room for a block of 32 MiB, all of it 0. test262 asks for 20 MiB (`staging/sm/extensions/dataview.js`). -/
theorem blocks_of_32_MiB (E : Env M) (σ : M.Store) :
    ∃ r σ', Prim.newDataBlock E [int (32 * 1024 * 1024)] σ = .ok (.record r) σ' ∧ M.elems σ' r = List.replicate (32 * 1024 * 1024) (Prim.nat 0) :=
  Terms.newDataBlock E σ (32 * 1024 * 1024) (by decide)

/-- What the base64 encoding of bytes is, in an alphabet, with or without padding. -/
def encoded (bs : List Int) (alphabet : Utf16) (omitPadding : Bool) : Given M :=
  given .base64 [.list (ints bs), .val (.str (M.strLit alphabet)), .val (.bool omitPadding)]

/-- spec 011 FR2 (§23.3.3.3, §23.3.3.7): base64, as RFC 4648 has it. -/
theorem base64_texts :
    encoded [77, 97, 110] u%"base64" false = .value (.text (M.strLit u%"TWFu")) ∧ encoded [77, 97] u%"base64" false = .value (.text (M.strLit u%"TWE=")) ∧
    encoded [77, 97] u%"base64" true = .value (.text (M.strLit u%"TWE")) ∧ encoded [251, 255] u%"base64" false = .value (.text (M.strLit u%"+/8=")) ∧
    encoded [251, 255] u%"base64url" false = .value (.text (M.strLit u%"-_8=")) ∧ encoded [] u%"base64" false = .value (.text (M.strLit u%"")) ∧
    given (M := M) .bytesOfBase64 [.val (.str (M.strLit u%"TWFu"))] = .elements (ints [77, 97, 110]) := by
  decide +kernel

end EcmaEngine.BytesTest
