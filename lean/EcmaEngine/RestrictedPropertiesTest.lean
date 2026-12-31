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

/-- The operations that define the three names, each key with its operations. -/
def restricted : List (Utf16 × List Name) := [(u%"caller", [n%"AddRestrictedFunctionProperties"]), (u%"arguments", [n%"AddRestrictedFunctionProperties"]),
  (u%"callee", [n%"CreateMappedArgumentsObject", n%"CreateUnmappedArgumentsObject"])]

/-- Whether an algorithm defines each of these keys exactly when it is one of its operations. -/
def definesAsListed (a : Alg) : Bool :=
  let own := found keys a
  restricted.all fun (key, who) => own.contains key.units == who.contains a.id

/-- Whether it calls AddRestrictedFunctionProperties exactly when it is CreateIntrinsics. -/
def restrictsAsListed (a : Alg) : Bool :=
  ((found { expr := fun | .call n%"AddRestrictedFunctionProperties" _ => [()] | _ => [] } a).length != 0) == [n%"CreateIntrinsics"].contains a.id

theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, definesAsListed a = true := by by_parts

theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, definesAsListed a = true := by by_parts

theorem es2026Calls : ∀ a ∈ algs Ecma.Gen.Es2026.program, restrictsAsListed a = true := by by_parts

theorem annexBCalls : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, restrictsAsListed a = true := by by_parts

/-- What each algorithm says of itself gives who defines a key, in the order of the program, and who calls the operation. -/
theorem definers_of {P : Notation.Program} (h : ∀ a ∈ algs P, definesAsListed a = true) (h' : ∀ a ∈ algs P, restrictsAsListed a = true)
    (order : restricted.all (fun (_, who) => decide (((algs P).filter fun a => who.contains a.id).map (·.id) = who)) = true) :
    (∀ key who, (key, who) ∈ restricted → definers P key = who) ∧
    ((algs P).filter fun a => (found { expr := fun | .call n%"AddRestrictedFunctionProperties" _ => [()] | _ => [] } a).length != 0).map (·.id) =
      ((algs P).filter fun a => [n%"CreateIntrinsics"].contains a.id).map (·.id) := by
  refine ⟨fun key who hk => ids_eq (fun a ha => ?_) (of_decide_eq_true (List.all_eq_true.mp order _ hk)), ?_⟩
  · exact List.all_eq_true.mp (h a ha) _ hk
  · exact congrArg _ (List.filter_congr fun a ha => LawfulBEq.eq_of_beq (h' a ha))

/-- spec 010 FR12 (§17.1): "ECMAScript function objects defined using syntactic constructors in strict mode code must not be created with own properties named *"caller"* or
*"arguments"*", nor other functions, and "Neither mapped nor unmapped arguments objects may be created with an own property named *"caller"*": one operation defines properties with
these names, AddRestrictedFunctionProperties, which only CreateIntrinsics calls, for %Function.prototype%; and no object of a realm has such a property from the start. A method such as
`Object.defineProperty` defines what a program asks for. What the proposal about `caller` and `arguments` changes of it is in `caller_by_proposal`. -/
theorem no_caller : programs.all (fun P =>
    [u%"caller", u%"arguments"].all (fun key => definers P key == [n%"AddRestrictedFunctionProperties"]) &&
    (((algs P).filter fun a => (found { expr := fun | .call n%"AddRestrictedFunctionProperties" _ => [()] | _ => [] } a).length != 0).map (·.id) ==
      [n%"CreateIntrinsics"]) &&
    P.intrinsics.toList.all fun (_, i) => i.properties.all fun
      | .data (.string s) .. | .accessor (.string s) .. => s != u%"caller" && s != u%"arguments"
      | .only .. => false
      | _ => true) = true ∧
    -- The keys that these steps have are seen.
    programs.all (fun P => definers P u%"callee" == [n%"CreateMappedArgumentsObject", n%"CreateUnmappedArgumentsObject"]) = true := by
  have ⟨a, a₄⟩ := definers_of es2026 es2026Calls (by decide +kernel)
  have ⟨b, b₄⟩ := definers_of annexB annexBCalls (by decide +kernel)
  have a₄ := a₄.trans (show _ = [n%"CreateIntrinsics"] by decide +kernel)
  have b₄ := b₄.trans (show _ = [n%"CreateIntrinsics"] by decide +kernel)
  have m₁ : (u%"caller", [n%"AddRestrictedFunctionProperties"]) ∈ restricted := by decide
  have m₂ : (u%"arguments", [n%"AddRestrictedFunctionProperties"]) ∈ restricted := by decide
  have m₃ : (u%"callee", [n%"CreateMappedArgumentsObject", n%"CreateUnmappedArgumentsObject"]) ∈ restricted := by decide
  have objects : programs.all (fun P => P.intrinsics.toList.all fun (_, i) => i.properties.all fun
      | .data (.string s) .. | .accessor (.string s) .. => s != u%"caller" && s != u%"arguments"
      | .only .. => false
      | _ => true) = true := by decide +kernel
  simp only [programs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at objects ⊢
  exact ⟨⟨⟨⟨⟨beq_iff_eq.mpr (a _ _ m₁), beq_iff_eq.mpr (a _ _ m₂)⟩, beq_iff_eq.mpr a₄⟩, objects.1⟩, ⟨⟨beq_iff_eq.mpr (b _ _ m₁), beq_iff_eq.mpr (b _ _ m₂)⟩, beq_iff_eq.mpr b₄⟩, objects.2⟩,
    beq_iff_eq.mpr (a _ _ m₃), beq_iff_eq.mpr (b _ _ m₃)⟩

end EcmaEngine.ExtensionsTest
