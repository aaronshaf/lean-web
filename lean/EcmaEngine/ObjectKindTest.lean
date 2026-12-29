import Ecma.Gen.Es2026.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model

/-!
# Tests of the kinds of objects

An object is of a kind by its internal methods, all of them (§6.1.7.2, §10.4, §10.5). The kernel asks for each kind about objects with the
methods that the program has from the text, and about ones that differ in one of them.
-/

namespace EcmaEngine.ObjectKindTest

open Ecma Ecma.Notation Ecma.Machine

/-- What the text says that the kinds of objects have, and nothing else of ES2026. -/
def E : Env (model .v8) where
  prog := lower { objects := Ecma.Gen.Es2026.objects } { parse := fun _ _ _ _ => .error .limit }
  callers := []
  context := []
  agent := 0

/-- The internal methods that the text defines for a kind of object. -/
def methodsOf (kind : Name) : List (Name × AlgId) := (E.prog.objects.find? kind).getD []

/-- The kinds that an object with these internal methods is of. What it doesn't have of the essential ones it has from §10.1. -/
def kindsOf (methods : List (Name × AlgId)) : List Kind :=
  match (model .v8).alloc (model .v8).empty n%"Object" (methods.map fun (m, a) => (m, .alg a)) with
  | (o, σ) => [.ordinaryObject, .functionObject, .constructor, .boundFunction, .array, .stringExotic, .argumentsExotic, .typedArray,
      .moduleNamespace, .immutablePrototype, .proxy].filter (isKind E σ (.obj o))

/-- spec 011 FR4, spec 010 FR12: an object with what the text defines for a kind is of that kind and no other, function objects apart. -/
theorem an_object_is_of_its_kind :
    kindsOf [] = [.ordinaryObject] ∧
    kindsOf (methodsOf n%"ordinary object") = [.ordinaryObject] ∧
    kindsOf (methodsOf n%"ECMAScript function object") = [.ordinaryObject, .functionObject, .constructor] ∧
    kindsOf (methodsOf n%"built-in function object") = [.ordinaryObject, .functionObject, .constructor] ∧
    kindsOf (methodsOf n%"bound function exotic object") = [.functionObject, .constructor, .boundFunction] ∧
    kindsOf (methodsOf n%"Array exotic object") = [.array] ∧
    kindsOf (methodsOf n%"String exotic object") = [.stringExotic] ∧
    kindsOf (methodsOf n%"arguments exotic object") = [.argumentsExotic] ∧
    kindsOf (methodsOf n%"TypedArray") = [.typedArray] ∧
    kindsOf (methodsOf n%"module namespace exotic object") = [.moduleNamespace] ∧
    kindsOf (methodsOf n%"immutable prototype exotic object") = [.immutablePrototype] ∧
    kindsOf (methodsOf n%"Proxy exotic object") = [.functionObject, .constructor, .proxy] := by decide +kernel

/-- The names of the kinds that the text gives internal methods to. -/
def kinds : List Name := E.prog.objects.toList.map (·.1)

/-- spec 011 FR4, spec 010 FR12: "Every object that supports [[Construct]] must support [[Call]]; that is, every constructor must be a function
object" (§6.1.7.2): the text gives no kind of object a [[Construct]] without a [[Call]]. -/
theorem every_constructor_is_a_function : kinds.length = 11 ∧ (kinds.all fun kind =>
    !(kindsOf (methodsOf kind)).contains .constructor || (kindsOf (methodsOf kind)).contains .functionObject) = true := by decide +kernel

/-- The internal methods of a kind with another algorithm for one of them. -/
def withOther (kind m : Name) : List (Name × AlgId) := (m, n%"Another") :: (methodsOf kind).filter fun p => !Nat.beq p.1 m

/-- The kinds that all of their methods make, with the name of each in the text. -/
def byAll : List (Name × Kind) := [(n%"ordinary object", .ordinaryObject), (n%"ECMAScript function object", .ordinaryObject),
  (n%"built-in function object", .ordinaryObject), (n%"bound function exotic object", .boundFunction), (n%"Array exotic object", .array),
  (n%"String exotic object", .stringExotic), (n%"arguments exotic object", .argumentsExotic), (n%"TypedArray", .typedArray),
  (n%"module namespace exotic object", .moduleNamespace), (n%"Proxy exotic object", .proxy)]

/-- spec 011 FR4, spec 010 FR12: an object that has another algorithm for any one of the thirteen internal methods is not of the kind. -/
theorem one_other_method_makes_another_kind :
    (methodsOf n%"Proxy exotic object").length = 13 ∧
    byAll.all (fun (name, kind) => (methodsOf n%"Proxy exotic object").all fun (m, _) => !(kindsOf (withOther name m)).contains kind) = true := by
  decide +kernel

/-- spec 011 FR4, spec 010 FR12: an immutable prototype exotic object can have any other internal methods but [[SetPrototypeOf]] (§10.4.7). -/
theorem an_immutable_prototype_is_one_method :
    (methodsOf n%"Proxy exotic object").all (fun (m, _) =>
      (kindsOf (withOther n%"immutable prototype exotic object" m)).contains .immutablePrototype != Nat.beq m n%"SetPrototypeOf") = true := by
  decide +kernel

end EcmaEngine.ObjectKindTest
