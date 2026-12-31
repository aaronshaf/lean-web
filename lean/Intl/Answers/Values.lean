import Ecma.Machine.Prim.Contexts
import Intl.Locales

/-!
# Answers to a run

What an implementation answers to an operation that ECMA-402 leaves to it, as a function of the arguments and the store of the
run (`Ecma.Ops.implementation`), and how Lean's texts and the values of a run become each other.
-/

namespace Intl

open Ecma

variable {O : Ops}

/-- A value, and the store with what was made for it; or the name of what is missing. -/
abbrev Answer (O : Ops) := O.Store → Except Name (Val O.toSorts × O.Store)

/-- An operation: what it answers to its arguments. -/
abbrev Operation (O : Ops) := List (Val O.toSorts) → Answer O

namespace Answer

/-- A value that needs nothing in the store. -/
def pure (v : Val O.toSorts) : Answer O := fun σ => .ok (v, σ)

def bool (b : Bool) : Answer O := pure (.bool b)

/-- What an algorithm of the text gives for the same arguments. -/
def same (alg : Name) : Answer O := pure (.alg alg)

/-- There is no answer; `what` says what is missing. -/
def missing (what : Name) : Answer O := fun _ => .error what

/-- A String of these code units. -/
def units (us : List Nat) : Answer O := pure (.str (O.strOfUnits us))

/-- A text of Lean as a String. -/
def text (s : String) : Answer O := pure (.str (O.strOfUnits (Utf16.unitsOfString s)))

/-- A List of values that are there already. -/
def list (vs : List (Val O.toSorts)) : Answer O := fun σ =>
  let (r, σ) := O.alloc σ n%"List" []
  .ok (.list r, O.setElems σ r vs)

/-- One answer after the other, all in one store. -/
def all : List (Answer O) → (O.Store → Except Name (List (Val O.toSorts) × O.Store))
  | [], σ => .ok ([], σ)
  | a :: as, σ => match a σ with
    | .error what => .error what
    | .ok (v, σ) => match all as σ with
      | .error what => .error what
      | .ok (vs, σ) => .ok (v :: vs, σ)

/-- A List of what some answers give. -/
def listOf (as : List (Answer O)) : Answer O := fun σ => match all as σ with
  | .ok (vs, σ) => list vs σ
  | .error what => .error what

/-- A List of Strings. -/
def texts (ss : List String) : Answer O := listOf (ss.map text)

/-- A Record with these fields. -/
def record (kind : Name) (fields : List (Name × Answer O)) : Answer O := fun σ => match all (fields.map (·.2)) σ with
  | .ok (vs, σ) =>
    let (r, σ) := O.alloc σ kind ((fields.map (·.1)).zip vs)
    .ok (.record r, σ)
  | .error what => .error what

end Answer

/-- The characters of a String (§6.1.4); `none` for one with a surrogate that is not one of a pair. -/
def charsOf : List Nat → Option (List Char)
  | [] => some []
  | u :: us =>
    if u < 0xD800 || 0xDFFF < u then (charsOf us).map (Char.ofNat u :: ·)
    else match us with
      | v :: us =>
        if u < 0xDC00 && 0xDC00 ≤ v && v ≤ 0xDFFF then
          (charsOf us).map (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: ·)
        else none
      | [] => none

/-- The text of a String; `none` for one with a surrogate that is not one of a pair. -/
def textOfUnits (us : List Nat) : Option String := (charsOf us).map String.ofList

/-- The text that a value is, if it is a String. -/
def textOf (v : Val O.toSorts) : Option String :=
  match v with
  | .str s => textOfUnits (O.strUnits s)
  | _ => none

/-- The same for any String of a program, with U+FFFD in the place of each surrogate that is not one of a pair, as `toWellFormed` has it. -/
def readableText (v : Val O.toSorts) : Option String :=
  match v with
  | .str s => some (String.ofList ((Machine.Prim.codePointsOf (O.strUnits s)).map fun c => if 0xD800 ≤ c && c ≤ 0xDFFF then '\uFFFD' else Char.ofNat c))
  | _ => none

/-! ## Reading what is there -/

/-- The value of a field of a Record or of a slot of an object; `none` where there is none. -/
def fieldOf (σ : O.Store) (v : Val O.toSorts) (f : Name) : Option (Val O.toSorts) :=
  match v with
  | .record r | .obj r => match O.field σ r f with
    | .absent => none
    | .undefined => none
    | v => some v
  | _ => none

/-- The text of a field that is a String. -/
def textField (σ : O.Store) (v : Val O.toSorts) (f : Name) : Option String := (fieldOf σ v f).bind textOf

/-- The integer that a value is. -/
def intOf (v : Val O.toSorts) : Option Int :=
  match v with
  | .math (.int n) => some n
  | _ => none

def elementsOf (σ : O.Store) (v : Val O.toSorts) : Option (List (Val O.toSorts)) :=
  match v with
  | .list r => some (O.elems σ r)
  | _ => none

/-! ## Records that are asked for field by field -/

/-- The name that the implementation is asked by for what is at a path below a service constructor. -/
def token (service : String) (path : List String) : Name :=
  nameOf (service ++ String.join (path.map fun s => ".[[" ++ s ++ "]]"))

/-- A Record that the locale data has and that is too large for the store: `Prim.fieldNamed` asks the implementation for its fields. -/
def Answer.asked (service : String) (path : List String) : Answer O :=
  .record n%"Record" [(Machine.Prim.askedBy, .pure (.enum (token service path)))]

/-- The answer about a field that is not there. -/
def Answer.absent : Answer O := .pure (.enum n%"empty")

/-- The service and the path that a name says, if it is one of a slot. -/
def readToken (n : Name) : Option (String × List String) :=
  match n.toString.splitOn ".[[" with
  | service :: path => if service.startsWith "%" && !path.isEmpty then some (service, path.map fun s => (s.dropEnd 2).toString) else none
  | [] => none

/-- The name of a field, as a value says it: a name, a String or an integer. -/
def fieldText (v : Val O.toSorts) : Option String :=
  match v with
  | .enum n => some n.toString
  | .math (.int n) => some (toString n)
  | v => textOf v

/-! ## Arguments that make no sense -/

/-- The answer, or the operation that has none to these arguments. -/
def Answers.orMissing (operation : Name) (a : Option (Answer O)) : Answer O := a.getD (.missing operation)

/-- A locale without its keys: the [[Locale]] of an object can have some behind `-u-`. -/
def Answers.withoutKeys (tag : String) : String := (tag.splitOn "-u-").headD ""

/-- The name in the data of the locale of an object. -/
def Answers.nameOfTag (I : Locales) (tag : String) : Option String := I.nameOf (withoutKeys tag)

end Intl
