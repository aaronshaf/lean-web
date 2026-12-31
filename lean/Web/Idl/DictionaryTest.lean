import Ecma.Gen.Es2026.Program
import Web.Gen.Webidl.R202609.Program
import Web.InfraRun

/-!
# The members of a dictionary, back in JavaScript

Web IDL's steps run here on values that a text would give: a dictionary by its type, and the same map where the type says less, as an `any` value does. What is compared is
the order of the keys of the object that comes out, which a program sees with `Object.keys`.
-/

namespace Web.Idl.DictionaryTest

open Ecma Machine Notation Web.InfraTest

/-- `Main ( value, type )`: converts a value to JavaScript twice, by its type and then as an `any` value, and returns the keys of what comes out of both. When the object has a
property *"inner"*, these are the keys of its value. The realm for that has nothing but an %Object.prototype%, and that is *null*. -/
def main : Alg :=
  let x (name : Name) : Expr := .var name
  let keys (p : StepPath) (object : Name) (to : Name) : List Step := [
    .let_ (p + 1) n%"inner" (.internalMethod (x object) n%"GetOwnProperty" [.lit (.string u%"inner")]),
    .if_ (p + 2) (.is (.mustBeNormal (x n%"inner")) (.lit .undefined)) [
      .let_ (p + 3) to (.mustBeNormal (.internalMethod (x object) n%"OwnPropertyKeys" []))] [
      .let_ (p + 4) to (.mustBeNormal (.internalMethod (.field (.mustBeNormal (x n%"inner")) n%"Value") n%"OwnPropertyKeys" []))]]
  { id := n%"Main", clause := n%"case", params := [{ name := n%"value" }, { name := n%"type" }]
    body := .steps ([
      .let_ 1 n%"context" (.prim .newContext []),
      .act 2 .setComponent [x n%"context", .lit (.enum n%"Realm"),
        .record n%"Record" [n%"Intrinsics"] [.record n%"Record" [n%"Object.prototype"] [.lit .null]]],
      .act 3 .pushContext [x n%"context"],
      .let_ 4 n%"typed" (.mustBeNormal (.call n%"ConvertToJavaScript" [x n%"value", x n%"type"]))] ++ keys 0x10 n%"typed" n%"one" ++ [
      .let_ 5 n%"untyped" (.mustBeNormal (.call n%"ConvertAnyToJavaScript" [x n%"value"]))] ++ keys 0x20 n%"untyped" n%"other" ++ [
      .return_ 6 (.list [x n%"one", x n%"other"])]) }

/-- `TheIDLType ( name )`: the types that the conversion of an `any` value asks for by their names, `any` and `DOMString`. The declarations give it one in a page. -/
def theIDLType : Alg :=
  let kind (name : Name) : Step := .return_ 2 (.record n%"Record" [n%"kind"] [.lit (.enum name)])
  { id := n%"TheIDLType", clause := n%"case", params := [{ name := n%"name" }]
    body := .steps [.if_ 1 (.is (.var n%"name") (.lit (.string u%"any"))) [kind n%"any"] [kind n%"DOMString"]] }

/-- Web IDL and Infra, with what they call here of ES2026: ordinary objects and their properties. The algorithms of a case are in place of those with the same name, and
those with the names in `more` are of ES2026 too. -/
def programWith (own : List Alg) (more : List Name := []) : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  let used := [n%"OrdinaryObjectCreate", n%"MakeBasicObject", n%"CreateDataProperty", n%"CreateDataPropertyOrThrow", n%"OrdinaryDefineOwnProperty",
    n%"ValidateAndApplyPropertyDescriptor", n%"OrdinaryGetOwnProperty", n%"OrdinaryOwnPropertyKeys", n%"IsExtensible", n%"OrdinaryIsExtensible",
    n%"ordinary object.[[GetOwnProperty]]", n%"ordinary object.[[DefineOwnProperty]]", n%"ordinary object.[[OwnPropertyKeys]]", n%"ordinary object.[[IsExtensible]]",
    n%"IsAccessorDescriptor", n%"IsDataDescriptor", n%"IsGenericDescriptor", n%"IsPropertyKey", n%"SameValue", n%"SameType", n%"SameValueNonNumber", n%"IsArrayIndex", n%"Completion"]
  let language := (used ++ more).filterMap es.algs.find?
  let webidl := Gen.Webidl.R202609.program
  let infra := Gen.Infra.R202607.program
  let given := own ++ theIDLType :: language
  let others := (webidl.algs.toList ++ infra.algs.toList).filter fun (id, _) => !given.any fun one => Nat.beq one.id id
  lower { es with
    algs := .ofEntries (given.map (fun a => (a.id, a)) ++ others)
    schemas := .ofEntries (es.schemas.toList ++ webidl.schemas.toList ++ infra.schemas.toList), fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

def program : Machine.Program := programWith [main]

/-- What `Main` returns, or why it stops. -/
def ordersOf (value type : V) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll [value, type] σ with
    | (vs, σ) => match activate program n%"Main" vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program Web.InfraTest.host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

def plain (kind : Name) : V := .r n%"Record" [(n%"kind", .e kind)]

/-- A dictionary with members and their types, and what it inherits from. -/
def dictionary (inherited : V) (members : List (Utf16 × V)) : V :=
  .r n%"Record" [(n%"inherited dictionary", inherited), (n%"members", .xs (members.map fun (name, type) =>
    .r n%"Record" [(n%"identifier", .s name), (n%"type", type)]))]

def typeOf (dictionary : V) : V := .r n%"Record" [(n%"kind", .e n%"dictionary type"), (n%"dictionary", dictionary)]

/-- Streams' `ReadableStreamReadResult`, which has `any value` and `boolean done`. -/
def result : V := dictionary .null [(u%"value", plain n%"any"), (u%"done", plain n%"boolean")]

def read : V := .m [(.s u%"value", 1), (.s u%"done", .b false)]

def orders (keys : List Utf16) : V := .xs [.xs (keys.map .s), .xs (keys.map .s)]

/-- spec 020 FR1 (Web IDL §3.2.17): the members of a dictionary come "in lexicographical order", those of the dictionary that it inherits from first, whatever order they were
set in. So they do where only an `any` value is left of it, and in a member of another dictionary, a nullable or a union type, and in a List or a record that is one of the types
of a union. -/
theorem members_come_in_their_order :
    let T := typeOf result
    let record (T : V) : V := .r n%"Record" [(n%"kind", .e n%"record type"), (n%"key type", plain n%"DOMString"), (n%"value type", T)]
    let union (types : List V) : V := .r n%"Record" [(n%"kind", .e n%"union type"), (n%"member types", .xs types)]
    [(read, T, [u%"done", u%"value"]),
     (.m [(.s u%"b", 1), (.s u%"value", 2), (.s u%"a", 3), (.s u%"done", .b true)],
      typeOf (dictionary result [(u%"b", plain n%"long"), (u%"a", plain n%"long")]), [u%"done", u%"value", u%"a", u%"b"]),
     (.m [(.s u%"inner", read)], typeOf (dictionary .null [(u%"inner", T)]), [u%"done", u%"value"]),
     (read, .r n%"Record" [(n%"kind", .e n%"nullable type"), (n%"inner type", T)], [u%"done", u%"value"]),
     (read, union [plain n%"long", T], [u%"done", u%"value"]),
     (.m [(.s u%"inner", read)], record T, [u%"done", u%"value"]),
     (.m [(.s u%"inner", read)], union [plain n%"long", record T], [u%"done", u%"value"]),
     (.m [(.s u%"inner", read)], union [plain n%"DOMString", record (union [plain n%"long", T])], [u%"done", u%"value"]),
     -- A record has its entries in the order in which they were set.
     (read, record (plain n%"any"), [u%"value", u%"done"]),
     (read, union [plain n%"long", record (plain n%"any")], [u%"value", u%"done"])].all
      (fun (value, type, keys) => same (ordersOf value type) (orders keys)) = true := by decide +kernel

end Web.Idl.DictionaryTest
