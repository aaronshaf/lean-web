import EcmaEngine.Test

/-!
# What a property, a variable and an internal slot can have

Specification type values "cannot be stored as properties of objects or values of ECMAScript language variables" (§6.2), and internal slots "are
allocated as part of the process of creating an object … and may not be dynamically added" (§6.1.7.2). `Ecma.Terms` says so of every store and every
step. Here are steps that try it: they stop, where a machine that takes any value would go on.
-/

namespace EcmaEngine.StoredValuesTest

open Ecma Ecma.Notation Machine Lower EcmaEngine.Test

/-- A property descriptor with one field. -/
def descriptor (f : Name) (e : Expr) : Expr := .record n%"Property Descriptor" [f] [e]

/-- What comes of some steps with an object _o_, which has the slot [[Slot]] and the property *"x"*, and an Environment Record _env_, which has the
uninitialized binding *"x"*. They return 1. -/
def with_ (steps : List Notation.Step) : Outcome :=
  let x : Expr := .lit (.string u%"x")
  let main := alg n%"Main" [] ([.let_ 1 n%"o" (.prim .newObject [.list [.lit (.field n%"Slot")]]),
    .let_ 2 n%"env" (.record n%"Declarative Environment Record" [] []),
    .act 3 .createDataProperty [x, var n%"o", descriptor n%"Value" (num' 1)],
    .act 4 .createMutable [var n%"env", x, .lit (.bool false)]] ++ steps ++ [.return_ 9 (num 1)])
  match outcomeOf (lower { algs := .ofEntries [(main.id, main)] } { parse := fun _ _ _ _ => .error .limit }) 10000 n%"Main" [] with
  | .returns n _ asked => .returns n 0 asked
  | o => o
where
  /-- A Number, which is a value of the language; `num` is a mathematical value, which is none. -/
  num' (n : Int) : Expr := .lit (.number (.rational n 1))

/-- Why the run stops: at which step, and what for. -/
def stuck (step : Nat) (what : Name) : Outcome := .stops (.stuck n%"Main" step what)

/-- The values of the specification that a step could try to store: a List, a Record, an enum, a mathematical value, an Agent Record. -/
def ofTheSpecification : List Expr := [.list [], .record n%"Record" [] [], .lit (.enum n%"empty"), num 1, .prim .agentRecord []]

/-- spec 011 FR4, spec 005 FR13 (§6.2, §6.1.7.1): no property gets such a value, whether it is created, replaced or changed, as its value or
as a getter or a setter. A value of the language it gets. -/
theorem no_property_has_one :
    let x : Expr := .lit (.string u%"x")
    let y : Expr := .lit (.string u%"y")
    let one : Expr := .lit (.number (.rational 1 1))
    let creates (e : Expr) := with_ [.act 5 .createDataProperty [y, var n%"o", descriptor n%"Value" e]]
    let creates' (f : Name) (e : Expr) := with_ [.act 5 .createAccessorProperty [y, var n%"o", descriptor f e]]
    let replaces (e : Expr) := with_ [.act 5 .replaceWithData [x, var n%"o", .lit (.bool true), .lit (.bool true), descriptor n%"Value" e]]
    let replaces' (f : Name) (e : Expr) :=
      with_ [.act 5 .replaceWithAccessor [x, var n%"o", .lit (.bool true), .lit (.bool true), descriptor f e]]
    let changes (e : Expr) := with_ [.act 5 .setAttributes [x, var n%"o", descriptor n%"Value" e]]
    [creates one, creates' n%"Get" (.lit .undefined), creates' n%"Set" (.lit .undefined), replaces one, replaces' n%"Get" (.lit .undefined),
      changes one].all (· == .returns 1 0 0) = true ∧
    ofTheSpecification.all (fun e => [creates e, creates' n%"Get" e, creates' n%"Set" e, replaces e, replaces' n%"Get" e, replaces' n%"Set" e].all
      (· == stuck 5 n%"no language value") && changes e == stuck 5 n%"no such attribute or value") = true := by
  decide +kernel

/-- spec 011 FR4, spec 005 FR13 (§6.2, §9.1.1.1): nor does a variable. One that isn't initialized says so, and has no value to read. -/
theorem no_variable_has_one :
    let x : Expr := .lit (.string u%"x")
    let sets (e : Expr) := with_ [.act 5 .setBoundValue [var n%"env", x, e]]
    let one : Expr := .lit (.number (.rational 1 1))
    sets one = .returns 1 0 0 ∧ ofTheSpecification.all (fun e => sets e == stuck 5 n%"no language value") = true ∧
    with_ [.perform 5 (.prim .boundValue [var n%"env", x])] = stuck 5 n%"uninitialized binding" ∧
    with_ [.act 5 .setBoundValue [var n%"env", x, one], .assert 6 (.is (.prim .boundValue [var n%"env", x]) one)] = .returns 1 0 0 ∧
    with_ [.assert 5 (.pred .isUninitialized [var n%"env", x])] = .returns 1 0 0 := by
  decide +kernel

/-- spec 011 FR4, spec 005 FR13 (§6.1.7.2): a step sets a slot that the object was made with, and stops at one that it wasn't.
A Record can get another field. -/
theorem no_slot_is_added :
    with_ [.set 5 (.field (var n%"o") n%"Slot") (num 7), .assert 6 (.is (.field (var n%"o") n%"Slot") (num 7))] = .returns 1 0 0 ∧
    with_ [.set 5 (.field (var n%"o") n%"Other") (num 7)] = stuck 5 n%"Other" ∧
    with_ [.act 5 .setFieldNamed [var n%"o", .lit (.enum n%"Other"), num 7]] = stuck 5 n%"Other" ∧
    with_ [.act 5 .setFieldNamed [var n%"o", .lit (.enum n%"Slot"), num 7]] = .returns 1 0 0 ∧
    with_ [.set 5 (.field (var n%"env") n%"Other") (num 7), .assert 6 (.is (.field (var n%"env") n%"Other") (num 7))] = .returns 1 0 0 := by
  decide +kernel

end EcmaEngine.StoredValuesTest
