import EcmaEngine.VariableTest

/-!
# Properties, both ways

The kernel writes to a property of an object and to an element of an array: with the functions that know the answer, and with the steps of ES2026 alone. Then come functions that would be
simpler and that the steps refute (spec 005 FR13): one that leaves the length of an array as it is, one that doesn't look at the objects above, one that writes to an object that isn't
extensible, and one that takes every number for an array index.
-/

namespace EcmaEngine.PropertyTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.VariableTest (M called)

/-! ## Objects -/

abbrev str (u : Utf16) : M.Str := M.strLit u
abbrev num (n : Int) : LanguageValue M.toSorts := .num (M.numOf (.int n))

/-- An ordinary object. -/
def object (σ : M.Store) (prototype : Value M) (extensible : Bool := true) : Ref × M.Store :=
  M.alloc σ n%"Object" [(n%"Prototype", prototype), (n%"Extensible", .bool extensible)]

/-- `above` is `{ x: 1 }` with a property that can't be written to; `below` inherits from it; `closed` isn't extensible; `array` is `[1]`. -/
structure Objects where
  above : Ref
  below : Ref
  closed : Ref
  array : Ref
  store : M.Store

def objects : Objects :=
  let (above, σ) := object M.empty .null
  let σ := M.setProp σ above (.str (str u%"x")) (.data (num 1) false true true)
  let (below, σ) := object σ (.obj above)
  let (closed, σ) := object σ .null false
  let (array, σ) := M.alloc σ n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true), (n%"DefineOwnProperty", .alg n%"Array exotic object.[[DefineOwnProperty]]")]
  let σ := M.setProp σ array (.str (str u%"length")) (.data (num 1) true false false)
  let σ := M.setProp σ array (.str (str u%"0")) (.data (num 1) true true true)
  ⟨above, below, closed, array, σ⟩

/-! ## A parser for decimal digits -/

def digitsOf : List Nat → Option ParseNode → Option ParseNode
  | [], ds => ds
  | u :: us, ds =>
    let digit : ParseNode := .node 1 (n%"DecimalDigit.1" + (u - 48)) 0 false 0 0 [.term 0 0] []
    digitsOf us (some (match ds with
      | none => .node 1 n%"DecimalDigits.1" 0 false 0 0 [digit] []
      | some ds => .node 1 n%"DecimalDigits.2" 0 false 0 0 [ds, digit] []))

/-- It has a tree for `0` to `8`, `10` to `18` and so on, with as much of the grammar as the steps look at. -/
def digitsParser : ParserOps where
  parse goal _ _ us := match Nat.beq goal n%"StringNumericLiteral", digitsOf us none with
    | true, some ds =>
      let one (alt : Name) (kids : List ParseNode) : ParseNode := .node 1 alt 0 false 0 0 kids []
      .ok (one n%"StringNumericLiteral.2" [.absent, one n%"StrNumericLiteral.1" [one n%"StrDecimalLiteral.1" [one n%"StrUnsignedDecimalLiteral.4" [ds, .absent]]], .absent])
    | _, _ => .error (.unsupported goal)

/-- ES2026 with this parser, for the functions and the steps, and for the steps alone. -/
noncomputable def standard : Machine.Program := { Es2026 with parser := digitsParser }
noncomputable def stepsAlone : Machine.Program := { Es2026.plain with parser := digitsParser }

/-! ## Writing -/

/-- A Reference Record to a property of `o`, in strict mode code, and the store with it. -/
def reference (o : Ref) (key : Value M) : Ref × M.Store :=
  M.alloc objects.store n%"Reference Record" [(n%"Base", .obj o), (n%"ReferencedName", key), (n%"Strict", .bool true), (n%"ThisValue", .enum n%"empty")]

/-- What a data property has: the integer that is its value, and the three attributes. -/
structure Shown where
  value : Option Int
  writable : Bool
  enumerable : Bool
  configurable : Bool
deriving DecidableEq

def shown (σ : M.Store) (o : Ref) (key : Utf16) : Option Shown :=
  match M.prop σ o (.str (str key)) with
  | some (.data ⟨.num x, _⟩ w e c) => some ⟨Prim.intOfNum x, w, e, c⟩
  | _ => none

/-- What a call says and does: the type of the completion, or the Boolean in it, the property, and the length. -/
structure Did where
  completion : Option Name
  isTrue : Bool
  property : Option Shown
  length : Option Shown
deriving DecidableEq

def did (o : Ref) (key : Utf16) (v : Value M) (σ : M.Store) : Did where
  completion := match v with | .completion t _ _ => some t | _ => none
  isTrue := match v with | .completion _ (.bool b) _ => b | _ => false
  property := shown σ o key
  length := shown σ o u%"length"

/-- `o[key] = 7`, where `text` is the key. -/
def written (P : Machine.Program) (o : Ref) (key : Value M) (text : Utf16) : Option (Did × Nat) :=
  called P n%"PutValue" [.record (reference o key).1, (num 7).val] (reference o key).2 (steps := 600) (did o text)

/-- [[Set]] of 7 on `o`: whether it is done, and what the property is then. -/
def set (P : Machine.Program) (o : Ref) (key : Utf16) : Option (Did × Nat) :=
  called P n%"ordinary object.[[Set]]" [.obj o, .str (str key), (num 7).val, .obj o] objects.store (steps := 600) (did o key)

/-- Done, with 7 in the property and this length. -/
def done (length : Option Int) : Did := ⟨some n%"normal", false, some ⟨some 7, true, true, true⟩, length.map fun n => ⟨some n, true, false, false⟩⟩

/-- [[Set]] has said *false*, and made nothing. -/
def refused : Did := ⟨some n%"normal", false, none, none⟩

set_option maxRecDepth 100000

/-- spec 011 FR4, FR14: a new property is written in two steps and in many, and is the same: `below.y = 7`. -/
theorem written_both_ways :
    written standard objects.below (.str (str u%"y")) u%"y" = some (done none, 2) ∧ (written stepsAlone objects.below (.str (str u%"y")) u%"y").map (·.1) = some (done none) ∧
    ((written stepsAlone objects.below (.str (str u%"y")) u%"y").all fun p => Nat.blt 60 p.2) = true := by decide +kernel

/-- spec 011 FR4, FR14: `array[0] = 7` and `array[2] = 7`, with the length after it. The steps make a String of the Number, and a Number of that. -/
theorem elements_both_ways :
    written standard objects.array (num 0).val u%"0" = some (done (some 1), 2) ∧ (written stepsAlone objects.array (num 0).val u%"0").map (·.1) = some (done (some 1)) ∧
    written standard objects.array (num 2).val u%"2" = some (done (some 3), 2) ∧ (written stepsAlone objects.array (num 2).val u%"2").map (·.1) = some (done (some 3)) := by decide +kernel

/-! ## Functions that would be wrong -/

/-- spec 011 FR4, spec 005 FR13: `below.x = 7` changes nothing, for `above` has an `x` that can't be written to. A function that looks at the object alone would write it. So the
function has no answer there, and the steps run. -/
theorem not_by_the_object_alone : (set stepsAlone objects.below u%"x").map (·.1) = some refused ∧
    (M.prop objects.store objects.below (.str (str u%"x"))).isNone = true ∧ (propertySet objects.store objects.below (.str (str u%"x")) (num 7)).isNone = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: an object that isn't extensible gets no new property. -/
theorem not_on_a_closed_object : (set stepsAlone objects.closed u%"y").map (·.1) = some refused ∧
    (propertySet objects.store objects.closed (.str (str u%"y")) (num 7)).isNone = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: the length of the array is another one after `array[2] = 7`. A function that writes the element alone leaves 1 there. -/
theorem not_the_element_alone : (written stepsAlone objects.array (num 2).val u%"2").map (·.1) = some (done (some 3)) ∧
    shown (writeBoth objects.store objects.array (.str (str u%"2")) (.data (num 7) true true true) none) objects.array u%"length" = some ⟨some 1, true, false, false⟩ := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: `array["02"] = 7` is no element, and the length stays. A function that asks for a number alone would take it for one: the parser finds 2. -/
theorem not_every_number : (written stepsAlone objects.array (.str (str u%"02")) u%"02").map (·.1) = some (done (some 1)) ∧
    (match digitsParser.parse n%"StringNumericLiteral" 0 false (M.strUnits (str u%"02")) with | .ok n => wholeOf n | .error _ => none) = some 2 ∧
    parsedIndex standard (str u%"02") = none := by decide +kernel

end EcmaEngine.PropertyTest
