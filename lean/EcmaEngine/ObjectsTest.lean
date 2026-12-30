import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Table
import Ecma.Utf16
import EcmaEngine.Everywhere

/-!
# What §6 says of objects, intrinsics and numeric types

Tables 4 and 5 give the internal methods that every object has and those of functions, with their signatures (§6.1.7.2), the text says when an object gets
its internal slots, a name such as %Map.prototype% stands for a property (§6.1.7.4), and the table of numeric operations has what each of them
returns (§6.1.6). The kernel compares all of it with the headers and the steps of ES2026.
-/

namespace EcmaEngine.ObjectsTest

open Ecma Ecma.Notation Everywhere

def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-! ## The internal methods of objects (§6.1.7.2) -/

/-- What a column of Table 4 and Table 5 says about a parameter: "(_propertyKey_, _Receiver_) → _any_". -/
inductive Word where
  | propertyKey
  | descriptor
  | objectOrNull
  | any
  | listOfAny
  | constructor
deriving DecidableEq

/-- Whether the type in a header is what the word stands for. -/
def Word.isType : Word → Ty → Bool
  | .propertyKey, .kind .propertyKey => true
  | .descriptor, .record k => Nat.beq k n%"Property Descriptor"
  | .objectOrNull, .either [.object, .null] => true
  | .any, .kind .languageValue => true
  | .listOfAny, .listOf (.kind .languageValue) => true
  | .constructor, .kind .constructor => true
  | _, _ => false

/-- The eleven essential internal methods of all objects (Table 4), and the two of functions (Table 5), with what each takes. -/
def signatures : List (Name × List Word) := [
  (n%"GetPrototypeOf", []), (n%"SetPrototypeOf", [.objectOrNull]), (n%"IsExtensible", []), (n%"PreventExtensions", []),
  (n%"GetOwnProperty", [.propertyKey]), (n%"DefineOwnProperty", [.propertyKey, .descriptor]), (n%"HasProperty", [.propertyKey]),
  (n%"Get", [.propertyKey, .any]), (n%"Set", [.propertyKey, .any, .any]), (n%"Delete", [.propertyKey]), (n%"OwnPropertyKeys", []),
  (n%"Call", [.any, .listOfAny]), (n%"Construct", [.listOfAny, .constructor])]

/-- Whether the parameters of an algorithm are these. -/
def takes : List Param → List Word → Bool
  | [], [] => true
  | p :: ps, w :: ws => w.isType p.type && takes ps ws
  | _, _ => false

/-- The internal methods that the text defines for a kind of object. -/
def methodsOf (P : Notation.Program) (kind : Name) : List Name := ((P.objects.find? kind).getD []).map (·.1)

/-- spec 010 FR12 (§6.1.7.2): "Every object must have algorithms for all of the essential internal methods": the text defines all eleven for ordinary objects, and
an object that has none of its own for one has that one (`Ecma.Machine.internalMethodOf`). A kind of object has [[Call]] and [[Construct]] only when it is one
of functions. "The invocation pattern always includes a parenthesized list of descriptive parameter names. If a parameter name is the same as an
ECMAScript type name then the name describes the required type of the parameter value": every algorithm for one of the thirteen takes what its
"Signature" says, for every kind of object. -/
theorem essential_methods : programs.all (fun P =>
    methodsOf P n%"ordinary object" == (signatures.map (·.1)).take 11 &&
    P.objects.toList.all fun (_, ms) => ms.all fun (m, id) => match signatures.find? (Nat.beq ·.1 m), P.algs.find? id with
      | some (_, ws), some a => takes a.params ws
      | _, _ => false) = true := by decide +kernel

/-! ## Internal slots -/

/-- What a step does with the name of a slot or a field: it gives a new object a slot with that name, "« [[MapData]] »", or a new Record a field, or it sets
one. -/
def named : Look (Bool × Name) := {
  expr := fun
    | .lit (.field f) => [(true, f)]
    | .record _ fs _ => fs.map (true, ·)
    | _ => []
  step := fun
    | .set _ (.field _ f) _ => [(false, f)]
    | _ => [] }

/-- The slots and fields that the tables list, for the instances of a kind of object and for the Records of a schema, and two more: [[OuterEnv]] of an
Environment Record, which the text has in no table (§9.1), and [[Pattern]], which our steps set in a RegExp Record so that a pattern is not compiled
twice. -/
def inTables (P : Notation.Program) : List Name :=
  [n%"OuterEnv", n%"Pattern"] ++ P.slots.toList.flatMap (·.2) ++ P.members.toList.flatMap fun (_, ms) => ms.map (·.name)

/-- Whether every name that a step sets is a slot that some object gets when it is made, or the field of a Record. -/
def gives (P : Notation.Program) : Bool :=
  let (given, set) := ((algs P).flatMap (found named)).partition (·.1)
  let known : NameMap Unit := .ofEntries ((inTables P ++ given.map (·.2)).map (·, ()))
  set.all fun (_, f) => known.contains f

/-- spec 010 FR12 (§6.1.7.2): "Unless explicitly specified otherwise, internal slots are allocated as part of the process of creating an object, Symbol, or
Private Name and may not be dynamically added": every name that a step sets is a slot that some object gets when it is made, or the field of a Record. -/
theorem slots_are_given : gives Ecma.Gen.Es2026.program = true ∧ gives Ecma.Gen.Es2026.AnnexB.program = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## The names of intrinsic objects (§6.1.7.4) -/

/-- A name at its dots, which are no part of it: `Map.prototype.entries`. -/
def atDots : List Nat → List Nat → List (List Nat)
  | [], part => [part.reverse]
  | 0x2E :: cs, part => part.reverse :: atDots cs []
  | c :: cs, part => atDots cs (c :: part)

def nameOf (cs : List Nat) : Name := cs.foldl (fun n c => n * 256 + c) 0

/-- The intrinsic object that is the value of a property of another one. -/
def propertyOf (P : Notation.Program) (x : Name) (key : List Nat) : Option Name :=
  (P.intrinsics.find? x).bind fun i => i.properties.findSome? fun
    | .data (.string s) (.lit (.intrinsic y)) .. => if s.units == key then some y else none
    | _ => none

/-- The object that a name with dots stands for: "the *"b"* property of the value of the *"a"* property of the intrinsic object %name%". -/
def byItsProperties (P : Notation.Program) : List (List Nat) → Option Name
  | [] => none
  | base :: keys => keys.foldl (fun x key => x.bind (propertyOf P · key)) (some (nameOf base))

/-- The names that say more than the names of properties: those of getters, and those with a well-known symbol. -/
def saysMore (x : Name) : Bool := (Name.bytes x).any fun c => c == 0x20

/-- spec 010 FR12 (§6.1.7.4): "A reference such as %name.a.b% means, as if the *"b"* property of the value of the *"a"* property of the intrinsic object %name% was accessed
prior to any ECMAScript code being evaluated": so is each of the names with a dot in the text. Annex B has 58 of them, and three less are there without it. -/
theorem dotted_names : programs.all (fun P =>
    let names := (P.intrinsics.toList.map (·.1)).filter fun x => 2 ≤ (atDots (Name.bytes x) []).length && !saysMore x
    55 ≤ names.length && names.all fun x => byItsProperties P (atDots (Name.bytes x) []) == some x) = true := by decide +kernel

/-- spec 010 FR12 (§5.2.1, §6.1.7.4), spec 005 FR13: a name that stands for no property, or for another object, is not that object. -/
theorem other_names_are_refused : [n%"Map.prototype.keys", n%"Set.prototype.keys", n%"Array.values", n%"Nothing.prototype"].all
    (fun x => byItsProperties Ecma.Gen.Es2026.program (atDots (Name.bytes x) []) != some x) = true := by decide +kernel

/-! ## The operations of the numeric types (§6.1.6) -/

/-- Whether a type is among the values of another one. -/
def isWithin : Ty → Ty → Bool
  | .number, .number | .kind .integralNumber, .number | .bigint, .bigint | .boolean, .boolean | .string, .string | .undefined, .undefined => true
  | .completion .throw_ _, .completion .throw_ _ => true
  | .completion .normal .bigint, .completion .normal .bigint => true
  | _, _ => false

/-- The parts of a type: "either _a_ or _b_". -/
def parts : Ty → List Ty
  | .either ts => ts
  | t => [t]

/-- spec 010 FR12 (§6.1.6): "The following abstract operations are defined over these numeric types. The "Result" column shows the return type, along with an indication if
it is possible for some invocations of the operation to return an abrupt completion": the 36 operations of the table are there, and the header of each says
that it returns what the table says, or a part of it. -/
theorem numeric_operations : programs.all (fun P => match P.members.find? n%"numeric type" with
    | some ms => ms.length == 36 && ms.all fun m => match P.algs.find? m.name with
      | some a => (parts a.returns).all fun t => (parts m.type).any fun u => isWithin t u
      | none => false
    | none => false) = true := by decide +kernel

/-! ## Wrong data -/

/-- spec 010 FR12, spec 005 FR13: `takes` refuses one parameter too few or too many and another type, `isWithin` another return type, and `gives` a slot that no object
gets. -/
theorem wrong_data_is_refused :
    let key : Param := { name := n%"P", type := .kind .propertyKey }
    let value : Param := { name := n%"V", type := .kind .languageValue }
    takes [key, value] [.propertyKey, .any] = true ∧ takes [key] [.propertyKey, .any] = false ∧ takes [key, value, value] [.propertyKey, .any] = false ∧
      takes [value, key] [.propertyKey, .any] = false ∧ takes [{ value with type := .object }] [.objectOrNull] = false ∧
      isWithin .bigint .number = false ∧ isWithin (.completion .throw_ .any) .number = false ∧ isWithin (.completion .normal .bigint) .bigint = false ∧
      gives { algs := .ofSorted [(n%"A", { id := n%"A", clause := n%"test", body := .steps [.set 1 (.field (.var n%"O") n%"NewSlot") (.lit .null)] })] } = false := by
  decide +kernel

end EcmaEngine.ObjectsTest
