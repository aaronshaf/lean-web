import EcmaEngine.ProgramOfProposalsTest

/-!
# What engines have had for decades

What Legacy reflection features for functions (`caller` and `arguments`) says of their contexts and who makes these; and that these and RegExp Legacy Features (`LegacyRegExpTest`) are of Annex B. The kernel
looks at the program that has all proposals, as `ProposalsTest` does for the newer ones. -/

namespace EcmaEngine.ProposalsTest

open Ecma Ecma.Notation Everywhere RealmTest

/-! ## Who called a function -/

/-- What an argument is: the name of an alias, or *null*, *undefined* or anything else. -/
def given : Expr → Name
  | .var x => x
  | .lit .null => n%"*null*"
  | .lit .undefined => n%"*undefined*"
  | _ => n%"*else*"

/-- How many ECMAScript code execution contexts an algorithm makes, and what it sets the component Arguments of one to. -/
def contexts (a : Alg) : Nat × List Name :=
  let all : List (Option Name) := found
    { expr := fun | .prim .newCodeContext _ => [none] | _ => []
      step := fun | .act _ .setComponent [_, .lit (.enum n%"Arguments"), e] => [some (given e)] | _ => [] } a
  ((all.filter (·.isNone)).length, all.filterMap id)

theorem makersOfContexts : ((algs program).filter fun a => (contexts a).1 != 0 || (contexts a).2 != []).map (fun a => (a.id, contexts a)) =
    [(n%"PerformEval", 1, [n%"*null*"]), (n%"ScriptEvaluation", 1, [n%"*null*"]), (n%"PrepareForOrdinaryCall", 1, [n%"argumentsList"]),
      (n%"Synthetic Module Record.Evaluate", 1, [n%"*null*"]), (n%"Source Text Module Record.InitializeEnvironment", 1, [n%"*null*"])] :=
  filter_map_eq (·.1) (by by_parts) (by decide +kernel)

/-- spec 010 FR10 (`additional-component-of-execution-contexts` of the proposal about `caller` and `arguments`): "The List of arguments that has been passed during the function invocation, if this execution context
is evaluating the code of a function object. Otherwise, *null*", "Other algorithms that initialize an ECMAScript code execution context shall set its ArgumentsList component to *null*": PrepareForOrdinaryCall sets
it to its parameter, which [[Call]] and [[Construct]] give it, and every other algorithm that makes such a context sets it to *null*. -/
theorem contexts_have_their_arguments :
    ((algs program).filter fun a => (contexts a).1 != 0 || (contexts a).2 != []).map (fun a => (a.id, contexts a)) =
      [(n%"PerformEval", 1, [n%"*null*"]), (n%"ScriptEvaluation", 1, [n%"*null*"]), (n%"PrepareForOrdinaryCall", 1, [n%"argumentsList"]),
        (n%"Synthetic Module Record.Evaluate", 1, [n%"*null*"]), (n%"Source Text Module Record.InitializeEnvironment", 1, [n%"*null*"])] ∧
    ((algs program).flatMap fun a => found { expr := fun | .call n%"PrepareForOrdinaryCall" es => [(a.id, (es.drop 2).map given)] | _ => [] } a) =
      [(n%"ECMAScript function object.[[Call]]", [n%"argumentsList"]), (n%"ECMAScript function object.[[Construct]]", [n%"argumentsList"])] := by
  exact ⟨makersOfContexts, flatMap_eq (·.1) (by by_parts) (by decide +kernel)⟩

/-- spec 010 FR10 (`modification-of-the-createunmappedargumentsobject-abstract-operation` of the same): "The existing uses of that abstract operation are modified in order to pass *undefined* as their second argument":
there is one, in FunctionDeclarationInstantiation, and the getter of `arguments` gives it the function or *undefined*. -/
theorem who_makes_unmapped_arguments :
    ((algs program).flatMap fun a => found { expr := fun | .call n%"CreateUnmappedArgumentsObject" es => [(a.id, es.map given)] | _ => [] } a) =
      [(n%"FunctionDeclarationInstantiation", [n%"argumentsList", n%"*undefined*"]), (n%"%get Function.prototype.arguments%", [n%"argumentsList", n%"callee"])] := by
  exact flatMap_eq (·.1) (by by_parts) (by decide +kernel)

/-- What a step defines as the *"callee"* of an object: for each field of the descriptor, the value of its literal, or the name that it has. -/
def calleeOf : Step → Option (List (Name × Name))
  | .perform _ (.mustBeNormal (.call n%"DefinePropertyOrThrow" [.var n%"obj", .lit (.string key), .record n%"Property Descriptor" fs es])) =>
    if key == u%"callee" then some (fs.zip (es.map fun | .lit (.bool true) => n%"*true*" | .lit (.bool false) => n%"*false*" | .lit (.intrinsic x) => x | e => given e)) else none
  | _ => none

/-- spec 010 FR10 (`modification-of-the-createunmappedargumentsobject-abstract-operation`): the last step but one of CreateUnmappedArgumentsObject "is replaced with" one that asks whether _callee_ is *undefined*: then the
property *"callee"* is the one of ES2026, an accessor that throws, and else it has the function, which is asserted to be one, and can be written and configured. -/
theorem unmapped_arguments_say_their_callee :
    ((program.algs.find? n%"CreateUnmappedArgumentsObject").bind fun a => match a.params.map (·.name), (stepsOf a).reverse with
      | [n%"argumentsList", n%"callee"], .return_ _ (.var n%"obj") :: .if_ _ (.is (.var n%"callee") (.lit .undefined)) [yes] [.assert _ (.isA (.var n%"callee") (.kind .functionObject)), no] :: _ =>
        some (calleeOf yes, calleeOf no)
      | _, _ => none) =
      some (some [(n%"Get", n%"ThrowTypeError"), (n%"Set", n%"ThrowTypeError"), (n%"Enumerable", n%"*false*"), (n%"Configurable", n%"*false*")],
        some [(n%"Value", n%"callee"), (n%"Writable", n%"*true*"), (n%"Enumerable", n%"*false*"), (n%"Configurable", n%"*true*")]) := by
  decide +kernel

/-- spec 010 FR10, spec 012 FR9 (`legacy-regexp-features-in-javascript` of RegExp Legacy Features, `spec-text` of the proposal about `caller` and `arguments`): "All the amendments are part of Annex B, including those that
modify objects or algorithm defined in other parts of the spec": the text without the annex, which `strict-spec` alone runs, has none of them, neither the operations and functions nor the slots and components. -/
theorem legacy_features_are_of_annex_b :
    let old := Ecma.Gen.Es2026.program
    [n%"UpdateLegacyRegExpStaticProperties", n%"%get RegExp.input%", n%"IsAllowedReceiverFunctionForCallerAndArguments", n%"%get Function.prototype.caller%", n%"%get Function.prototype.arguments%"].all
      (fun x => (old.algs.find? x).isNone && (program.algs.find? x).isSome) = true ∧
    ((old.intrinsics.find? n%"RegExp").map fun i => i.slots.length) = some 0 ∧ (algs old).all (fun a => (contexts a).2 == []) = true ∧
    (Profile.all.filter fun x => !x.2.annexB).map (·.1) = ["strict-spec"] := by
  exact ⟨by decide +kernel, by decide +kernel, List.all_eq_true.mpr (by by_parts), by decide +kernel⟩

end EcmaEngine.ProposalsTest
