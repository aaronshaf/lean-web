import EcmaEngine.BothTextsTest

/-!
# No function in strict mode code has an own `caller` (§17.1)

One of the extensions that are forbidden, looked for in the steps that define properties; the others are in `ExtensionsTest`. -/

namespace EcmaEngine.ExtensionsTest

open Ecma Ecma.Notation Everywhere

/-- The operations that a property is defined with, by a key. -/
def defining : List Name := [n%"DefinePropertyOrThrow", n%"CreateDataProperty", n%"CreateDataPropertyOrThrow", n%"CreateNonEnumerableDataPropertyOrThrow",
  n%"OrdinaryDefineOwnProperty", n%"DefineField", n%"DefineMethodProperty", n%"SetFunctionName", n%"Set"]

/-- The String keys that an algorithm defines properties with, as they stand in its steps. -/
def keys : Look (List Nat) := { expr := fun
  | .call f args => if defining.contains f then args.filterMap fun | .lit (.string s) => some s.units | _ => none else []
  | .internalMethod _ n%"DefineOwnProperty" (.lit (.string s) :: _) => [s.units]
  | _ => [] }

/-- The algorithms with a key among those that they define. -/
def definers (P : Notation.Program) (key : Utf16) : List Name := ((algs P).filter fun a => (found keys a).contains key.units).map (·.id)

/-- spec 010 FR12 (§17.1): "ECMAScript function objects defined using syntactic constructors in strict mode code must not be created with own properties named *"caller"* or
*"arguments"*", nor other functions, and "Neither mapped nor unmapped arguments objects may be created with an own property named *"caller"*": two operations define properties with
these names. AddRestrictedFunctionProperties does it for %Function.prototype%, which a realm calls once, and MakeConstructor with the profile `test262` (DIFFERENCES.md,
`own-caller-of-a-function`), for a function of which SaysItsCaller is *true*: one that is not strict and has [[Construct]], so no arrow function, method, generator or async
function. MakeConstructor comes to a class with the code that is strict (§11.2.2). No built-in object but %Function.prototype% has such a property, and that one with the profiles of
the engines. A method such as `Object.defineProperty` defines what a program asks for. -/
theorem no_caller : programs.all (fun P =>
    [u%"caller", u%"arguments"].all (fun key => definers P key == [n%"MakeConstructor", n%"AddRestrictedFunctionProperties"]) &&
    (((algs P).filter fun a => (found { expr := fun | .call n%"AddRestrictedFunctionProperties" _ => [()] | _ => [] } a).length != 0).map (·.id) ==
      [n%"CreateIntrinsics"]) &&
    (match (P.algs.find? n%"MakeConstructor").map Alg.body with
      | some (.steps ss) => (ss.filter fun s => (found keys { id := 0, clause := 0, body := .steps [s] }).any fun k => k == u%"caller".units || k == u%"arguments".units).map
          (fun | .if_ _ (.and [.pred .has [.lit (.enum x)], .is (.call n%"SaysItsCaller" [.var n%"F"]) (.lit (.bool true))]) _ [] => some x | _ => none) ==
            [some n%"own-caller-of-a-function"]
      | _ => false) &&
    (match (P.algs.find? n%"SaysItsCaller").map Alg.body with
      | some (.steps [.if_ _ (.and [.isA (.var n%"func") (.kind .ecmaScriptFunction), .hasInternalMethod (.var n%"func") n%"Construct",
          .is (.field (.var n%"func") n%"Strict") (.lit (.bool false))]) [.return_ _ (.lit (.bool true))] [], .return_ _ (.lit (.bool false))]) => true
      | _ => false) &&
    P.intrinsics.toList.all fun (x, i) => i.properties.all fun
      | .data (.string s) .. | .accessor (.string s) .. => s != u%"caller" && s != u%"arguments"
      | .only correction true _ => Nat.beq x n%"Function.prototype" && Nat.beq correction n%"caller-on-the-prototype"
      | .only .. => false
      | _ => true) = true ∧
    -- The keys that these steps have are seen.
    programs.all (fun P => definers P u%"callee" == [n%"ArgumentsObjectOf", n%"CreateMappedArgumentsObject", n%"CreateUnmappedArgumentsObject"]) = true := by decide +kernel

end EcmaEngine.ExtensionsTest
