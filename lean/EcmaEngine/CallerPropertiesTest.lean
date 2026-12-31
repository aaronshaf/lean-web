import Ecma.Gen.Es2026.AnnexB.Next.Program
import EcmaEngine.Profile
import EcmaEngine.RestrictedPropertiesTest

/-!
# Who has `caller` and `arguments`

What the proposal about the two changes of what §17.1 forbids (`RestrictedPropertiesTest`), and what each profile has. -/

namespace EcmaEngine.ExtensionsTest

open Ecma Ecma.Notation Everywhere

/-- The program with the proposals. -/
def withProposals : Notation.Program := Ecma.Gen.Es2026.AnnexB.Next.program

/-- What an object has under a key, by the corrections that a profile has: the attributes of an accessor, and whether it has a getter and a setter. -/
def accessorsOf (object : Name) (key : Utf16) (p : Profile) : List (Bool × Bool × Bool × Bool) :=
  ((withProposals.intrinsics.find? object).map (·.properties)).getD [] |>.filterMap fun d => match d.under p.corrections.contains with
    | some (.accessor (.string k) g s e c) => if k == key then some (g.isSome, s.isSome, e, c) else none
    | _ => none

/-- Whether an algorithm defines one of the two keys exactly when it is MakeConstructor or AddRestrictedFunctionProperties. -/
def definesOne (a : Alg) : Bool :=
  let own := found keys a
  [u%"caller", u%"arguments"].all fun key => own.contains key.units == [n%"MakeConstructor", n%"AddRestrictedFunctionProperties"].contains a.id

theorem byProposal : ∀ a ∈ algs withProposals, definesOne a = true := by by_parts

theorem byProposalCalls : ∀ a ∈ algs withProposals, restrictsAsListed a = true := by by_parts

theorem definers_by_proposal (key : Utf16) (hk : key ∈ [u%"caller", u%"arguments"]) : definers withProposals key = [n%"MakeConstructor", n%"AddRestrictedFunctionProperties"] :=
  ids_eq (fun a ha => List.all_eq_true.mp (byProposal a ha) key hk) (by decide +kernel)

/-- spec 010 FR10, FR12, spec 012 FR8 (`get-functionprototypecaller`, `get-functionprototypearguments` and `modifications-of-the-forbidden-extensions-section` of the proposal): "is a configurable, non-enumerable
accessor property whose set accessor function is *undefined*", for both, and in the engines with a setter. "An implementation must not extend any function object with own properties named
“caller” or “arguments“, except for the corresponding properties on %Function.prototype%": beside that object only what the profile `test262` asks for (DIFFERENCES.md, `own-caller-of-a-function`)
defines them, in MakeConstructor, for a function that IsAllowedReceiverFunctionForCallerAndArguments takes: one that is not strict and has [[Construct]], so no arrow function, method, generator or
async function. MakeConstructor comes to a class with the code that is strict (§11.2.2). With that profile, and with no other one, %Function.prototype% has the properties of ES2026. -/
theorem caller_by_proposal :
    [u%"caller", u%"arguments"].all (fun key =>
      accessorsOf n%"Function.prototype" key .strictSpec == [(true, false, false, true)] &&
      [Profile.v8, .spidermonkey, .javascriptcore].all (fun p => accessorsOf n%"Function.prototype" key p == [(true, true, false, true)]) &&
      accessorsOf n%"Function.prototype" key .test262 == [] &&
      definers withProposals key == [n%"MakeConstructor", n%"AddRestrictedFunctionProperties"] &&
      withProposals.intrinsics.toList.all fun (x, i) => Nat.beq x n%"Function.prototype" || i.properties.all fun
        | .data (.string s) .. | .accessor (.string s) .. | .only _ _ (.data (.string s) ..) | .only _ _ (.accessor (.string s) ..) => s != key
        | .only _ _ (.only ..) => false
        | _ => true) = true ∧
    ((withProposals.algs.find? n%"CreateIntrinsics").map fun a => match a.body with
      | .steps ss => ss.any fun | .if_ _ (.pred .has [.lit (.enum n%"own-caller-of-a-function")]) [.perform _ (.call n%"AddRestrictedFunctionProperties" _)] [] => true | _ => false
      | _ => false) = some true ∧
    ((algs withProposals).filter fun a => (found { expr := fun | .call n%"AddRestrictedFunctionProperties" _ => [()] | _ => [] } a).length != 0).map (·.id) = [n%"CreateIntrinsics"] ∧
    (match (withProposals.algs.find? n%"MakeConstructor").map Alg.body with
      | some (.steps ss) => (ss.filter fun s => (found keys { id := 0, clause := 0, body := .steps [s] }).any fun k => k == u%"caller".units || k == u%"arguments".units).map
          (fun | .if_ _ (.and [.pred .has [.lit (.enum x)], .isA (.var n%"F") (.kind .ecmaScriptFunction),
                  .is (.call n%"IsAllowedReceiverFunctionForCallerAndArguments" [.var n%"F", .field (.var n%"F") n%"Realm"]) (.lit (.bool true))]) _ [] => some x | _ => none) ==
            [some n%"own-caller-of-a-function"]
      | _ => false) = true := by
  refine ⟨List.all_eq_true.mpr fun key hk => ?_, by decide +kernel, ids_eq byProposalCalls (by decide +kernel), by decide +kernel⟩
  have objects : [u%"caller", u%"arguments"].all (fun key =>
      accessorsOf n%"Function.prototype" key .strictSpec == [(true, false, false, true)] &&
      [Profile.v8, .spidermonkey, .javascriptcore].all (fun p => accessorsOf n%"Function.prototype" key p == [(true, true, false, true)]) &&
      accessorsOf n%"Function.prototype" key .test262 == [] &&
      withProposals.intrinsics.toList.all fun (x, i) => Nat.beq x n%"Function.prototype" || i.properties.all fun
        | .data (.string s) .. | .accessor (.string s) .. | .only _ _ (.data (.string s) ..) | .only _ _ (.accessor (.string s) ..) => s != key
        | .only _ _ (.only ..) => false
        | _ => true) = true := by decide +kernel
  have one := List.all_eq_true.mp objects key hk
  simp only [Bool.and_eq_true] at one ⊢
  exact ⟨⟨one.1, beq_iff_eq.mpr (definers_by_proposal key hk)⟩, one.2⟩

end EcmaEngine.ExtensionsTest
