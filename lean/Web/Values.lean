import Ecma.Machine.Eval
import Host.Interface

/-!
# Values of the algorithms, for the operations of the host

A String as the characters that it has, a new List, and byte sequences: what each operation of `Web.Ops` and `Web.Assembly` takes and gives.
-/

namespace Web

open Ecma

variable {M : Model}

/-- A String of the algorithms, from Lean's. -/
def str (s : String) : Value M := .str (M.strOfUnits (Utf16.unitsOfString s))

/-- A String of the algorithms, packed. -/
def packed (s : M.Str) : Utf16 := .ofUnits (M.strUnits s)

/-- The characters of a sequence of code units; a lone surrogate is U+FFFD, as in a scalar value string: “replace any surrogates in
input with U+FFFD” (Infra §4.7). -/
def characters : List Nat → List Char
  | [] => []
  | u :: us => match Nat.ble 0xD800 u && Nat.ble u 0xDFFF with
    | false => Char.ofNat u :: characters us
    | true => match us with
      | v :: vs => match Nat.ble u 0xDBFF && Nat.ble 0xDC00 v && Nat.ble v 0xDFFF with
        | true => Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: characters vs
        | false => Char.ofNat 0xFFFD :: characters (v :: vs)
      | [] => [Char.ofNat 0xFFFD]

/-- A String as text, for the effects log and reports. -/
def text (s : M.Str) : String := .ofList (characters (M.strUnits s))

/-- A new List. -/
def newList (vs : List (Value M)) (σ : M.Store) : Value M × M.Store :=
  match M.alloc σ n%"List" [] with
  | (r, σ) => (.list r, M.setElems σ r vs)

/-! ## Byte sequences

A byte sequence (Infra §4.5) is a source text whose code points are its bytes. So two with the same bytes are the same value, which the
standards ask with “is” and “contains”, and none is a String. -/

/-- The byte sequence with these bytes. -/
def bytes (bs : ByteArray) : Value M := .text (M.strOfUnits (bs.data.toList.map (·.toNat)))

/-- The bytes of a byte sequence; `none` for anything else. -/
def bytesOf : Value M → Option (List Nat)
  | .text s => match (M.strUnits s).all fun b => Nat.blt b 256 with
    | true => some (M.strUnits s)
    | false => none
  | _ => none

end Web
