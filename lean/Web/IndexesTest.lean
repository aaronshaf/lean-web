import EcmaEngine.Model
import Web.Indexes

/-!
# The tables of the Encoding Standard answer what their files say

The entries are those of the index files of the standard's repository and of the table in §4.2, and the kernel looks them up.
-/

namespace Web.IndexesTest

open Ecma Web.Indexes

abbrev M : Model := EcmaEngine.model .v8

/-- The number that an operation answers, and nothing when it answers null, stops, or is none of these. -/
def numberOf (op : Name) (n : Nat) (index : Name) : Option Nat :=
  match Web.Indexes.own (M := M) op [.math (.int (.ofNat n)), .enum index] with
  | some run => match run M.empty with
    | .value (.math (.int (.ofNat p))) _ _ => some p
    | _ => none
  | none => none

/-- spec 020 FR1, FR10: the index code point for a pointer is the one of its entry, and null where the index has none (Encoding §5). -/
theorem code_points :
    [numberOf n%"IndexCodePoint" 0 n%"index Big5", numberOf n%"IndexCodePoint" 942 n%"index Big5",
      numberOf n%"IndexCodePoint" 0 n%"index jis0208", numberOf n%"IndexCodePoint" 94 n%"index jis0208",
      numberOf n%"IndexCodePoint" 108 n%"index jis0208", numberOf n%"IndexCodePoint" 0 n%"windows-1252",
      numberOf n%"IndexCodePoint" 1 n%"windows-1252"] =
    [none, some 0x43F0, some 0x3000, some 0x25C6, none, some 0x20AC, some 0x81] := by decide +kernel

/-- spec 020 FR1, FR10: the index pointer for a code point is the first one: U+2252 is at 159 and at 1207 (Encoding §5). -/
theorem pointers :
    [numberOf n%"IndexPointer" 0x3000 n%"index jis0208", numberOf n%"IndexPointer" 0x2252 n%"index jis0208",
      numberOf n%"LastIndexPointer" 0x2252 n%"index jis0208", numberOf n%"IndexPointer" 0x20AC n%"windows-1252",
      numberOf n%"IndexPointer" 0x41 n%"windows-1252"] =
    [some 0, some 159, some 1207, some 0, none] := by decide +kernel

/-- spec 020 FR1, FR10: every label leads to its encoding, whatever the case of its letters, and what is no label to none (Encoding §4.2). -/
theorem labels :
    ([u%"utf8", u%"UTF-8", u%"latin1", u%"Shift-JIS", u%"x-user-defined", u%"utf-7", u%""].map fun label =>
      (encodingOf label.units).bind nameOf) =
    [some u%"UTF-8", some u%"UTF-8", some u%"windows-1252", some u%"Shift_JIS", some u%"x-user-defined", none, none] := by
  decide +kernel

/-- spec 020 FR1: an index that some entries are taken from has all the others, and a code point the next pointer that is left, as index Shift_JIS pointer asks for
(Encoding §5). -/
theorem without_some :
    ((files.find? fun one => Nat.beq one.1 n%"index jis0208").map fun (_, points, pointers) =>
      let part : Index := { points, pointers, without := some (0, 159) }
      [part.pointer 0x3000, part.pointer 0x2252, part.point 0, part.point 159, part.point 1207]) =
    some [none, some 1207, none, none, some 0x2252] := by decide +kernel

end Web.IndexesTest
