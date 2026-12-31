import Codecs.Notation.Signs

/-!
# Printed tables

What a table that a text prints says to a program: its numbers, and the names that its notation defines. The words in it are for people and are not here (spec 003 FR14).
-/

namespace Codecs.Notation

inductive Cell where
  /-- Words, or nothing. -/
  | blank
  /-- Its digits without the point, and how many of them stand behind it: `1.5` is 15 with one. -/
  | number (digits places : Nat)
  /-- `010` is 2 in three bits. -/
  | bits (value count : Nat)
  | truth (value : Bool)
  /-- A name that the notation of the text defines. -/
  | name (of : String)
deriving Repr, DecidableEq, Inhabited

namespace Cell

/-- The whole number that a cell has. -/
def whole? : Cell → Option Nat
  | .number digits 0 => some digits
  | _ => none

/-- So many times the number that a cell has, when that is whole: a million times `1.5`. -/
def times? (many : Nat) : Cell → Option Nat
  | .number digits places => if digits * many % 10 ^ places = 0 then some (digits * many / 10 ^ places) else none
  | _ => none

/-- A number as it is printed: `5.1`. -/
def text? : Cell → Option String
  | .number digits 0 => some (toString digits)
  | .number digits places => some (withPoint digits places)
  | _ => none

end Cell

end Codecs.Notation
