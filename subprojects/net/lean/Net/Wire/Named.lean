import Net.Grammar.Find
import Net.Wire.Part

/-!
# What the texts define, by its name

`Net.Gen.Names` has a list of all structures, rules and tables that are made from the texts. So whoever has a name and some
bytes can ask what these are, without knowing the types.
-/

namespace Net

/-- What decides how a structure is written, from a word: a number, or a name that a text gives. -/
class Argument (α : Type) where
  read : String → Option α

instance : Argument Nat := ⟨String.toNat?⟩

/-- An argument of the type that is asked for. -/
def argument {α : Type} [Argument α] (own : String) : Option α := Argument.read own

/-- What comes of bytes that are read as a structure. -/
inductive Shown where
  /-- What is wrong with them. -/
  | wrong (why : Fault)
  /-- The value as Lean shows it, how many of the bytes it has, and whether it is written as the same ones. -/
  | value (own : String) (size : Nat) (isWrittenAgain : Bool)
deriving Repr, DecidableEq

/-- How bytes are read and written that something else ends, and what the value is. -/
def Whole.shown {α : Type} [Repr α] (w : Whole α) (bytes : Bytes) : Shown :=
  match w.parse bytes with
  | .error why => .wrong why
  | .ok own => .value (toString (repr own)) bytes.size ((w.write own).toOption == some bytes)

/-- The same for a value that knows its end, with whatever stands behind it. -/
def Codec.shown {α : Type} [Repr α] (c : Codec α) (bytes : Bytes) : Shown :=
  match c.read bytes 0 with
  | .error why => .wrong why
  | .ok (own, next) => .value (toString (repr own)) next ((c.write own).toOption == some (bytes.extract 0 next))

/-- The same for one that can go to the end. -/
def Part.shown {α : Type} [Repr α] (p : Part α) (bytes : Bytes) : Shown :=
  match p.read bytes 0 bytes.size with
  | .error why => .wrong why
  | .ok (own, next) => .value (toString (repr own)) next ((p.write own).toOption == some (bytes.extract 0 next))

/-- A structure of a text: its name, the names of what it depends on, and how bytes are read as one with these. `none` for
arguments that are none. -/
structure Named where
  name : String
  arguments : List String := []
  read : List String → Bytes → Option Shown

/-- A rule of a grammar in the bytes that are one, and the rules inside of it, as a list of each with how deep it stands. -/
def Found.flat (bytes : Bytes) (deep : Nat := 0) : Found → List (Nat × String × Bytes)
  | .mk rule first stop parts => (deep, rule, bytes.extract first stop) :: flatAll bytes (deep + 1) parts
where
  /-- The same for several. -/
  flatAll (bytes : Bytes) (deep : Nat) : List Found → List (Nat × String × Bytes)
    | [] => []
    | one :: more => flat bytes deep one ++ flatAll bytes deep more

end Net
