import Ecma.Machine.Prim.Run
import EcmaEngine.BigIntCorrect
import EcmaEngine.PrimResult

/-!
# The list-concatenation of Lists

"The _list-concatenation_ of zero or more Lists" (§6.2.2) is a new List. The model can keep what it has in common with the first one there once
(`Ops.extend`), and no step can see that: these theorems say for every model that the new List has all elements in order, and that nothing
else in the store is another one, however any of these Lists changes later.

After the statements come implementations that they refuse (spec 005 FR13).
-/

namespace EcmaEngine.ListCorrect

open Ecma Ecma.Machine Ecma.Machine.Prim
open EcmaEngine.BigIntCorrect (Primitive givesUp)

variable {M : Model}

/-- The store `σ'` is `σ` with one more value in it: the List `r` with the elements `vs`. -/
def MakesList (σ σ' : M.Store) (r : Ref) (vs : List (Value M)) : Prop :=
  M.contents σ r = .none M.toSorts ∧ M.Changed σ σ' r { Contents.none M.toSorts with kind := some n%"List", elems := vs }

/-- "the list-concatenation of" some Lists: "a new List value whose elements are the elements of each of the arguments, in order" (§6.2.2). -/
def Concatenates (f : Primitive M) : Prop :=
  ∀ (E : Env M) (σ : M.Store) (rs : List Ref), ∃ r σ', f E (rs.map .list) σ = .ok (.list r) σ' ∧ MakesList σ σ' r (rs.flatMap (M.elems σ))

/-! ## The proofs -/

theorem allElems_eq (σ : M.Store) : ∀ rs : List Ref, allElems σ (rs.map .list) = some (rs.flatMap (M.elems σ))
  | [] => rfl
  | r :: rs => by
    show (match allElems σ (rs.map .list) with | some vs => some (M.elems σ r ++ vs) | none => none) = _
    rw [allElems_eq σ rs]; rfl

/-- A new List, after its elements are set in one of the ways that a model has. -/
theorem makesList_of {σ σ' : M.Store} {vs : List (Value M)}
    (h : M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 ≠ none → M.Changed (M.alloc σ n%"List" []).2 σ' (M.alloc σ n%"List" []).1
      { M.contents (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 with elems := vs }) :
    MakesList σ σ' (M.alloc σ n%"List" []).1 vs := by
  have new := M.laws.alloc_contents σ n%"List" []
  have at_r := new (M.alloc σ n%"List" []).1
  rw [ite_eq_left rfl] at at_r
  refine ⟨M.laws.alloc_new σ _ _, fun r => ?_⟩
  have kind := congrArg Contents.kind at_r
  rw [h (by rw [show M.kind _ _ = _ from kind]; exact nofun) r, at_r, new r]
  by_cases hr : r = (M.alloc σ n%"List" []).1
  · rw [ite_eq_left hr, ite_eq_left hr]; rfl
  · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]

/-- The elements of a List are the same after a new one is made. -/
theorem elems_alloc (σ : M.Store) (r : Ref) : M.elems (M.alloc σ n%"List" []).2 r = M.elems σ r := by
  have h := congrArg Contents.elems (M.laws.alloc_contents σ n%"List" [] r)
  refine (show M.elems _ r = _ from h).trans ?_
  by_cases hr : r = (M.alloc σ n%"List" []).1
  · rw [ite_eq_left hr]
    have := congrArg Contents.elems (M.laws.alloc_new σ n%"List" [])
    rw [hr]; exact this.symm
  · rw [ite_eq_right hr]; rfl

/-- spec 011 FR2 (§6.2.2): the list-concatenation of any Lists is a new List with the elements of all of them in order, and the others stay as
they are. -/
theorem concatenates : Concatenates (run (M := M) .listConcat) := by
  intro E σ rs
  cases rs with
  | nil => exact ⟨_, _, rfl, makesList_of (M.laws.setElems_eq _ _ [])⟩
  | cons r rs =>
    have hr : run .listConcat E ((r :: rs).map .list) σ = match allElems σ (rs.map .list) with
      | some vs => extended r vs σ
      | none => badArgs σ := rfl
    rw [hr, allElems_eq]
    refine ⟨_, _, rfl, makesList_of fun hk => ?_⟩
    have := M.laws.extend_eq _ _ r (rs.flatMap (M.elems σ)) hk
    rw [elems_alloc] at this
    exact this

/-- spec 011 FR2 (§6.2.2): "the first element of" a List and "the last element of" it, which there are unless it is empty. -/
theorem first_and_last (E : Env M) (σ : M.Store) (r : Ref) :
    run .first E [.list r] σ = (match (M.elems σ r).head? with | some v => .ok v σ | none => .fail (.stuck n%"empty List") σ) ∧
    run .last E [.list r] σ = (match (M.elems σ r).getLast? with | some v => .ok v σ | none => .fail (.stuck n%"empty List") σ) := by
  constructor
  · show (match M.elem σ r 0 with | some v => pure v σ | none => _) = _
    rw [M.laws.elem_eq, List.head?_eq_getElem?]
    cases (M.elems σ r)[0]? <;> rfl
  · show (match M.elem σ r (M.length σ r - 1) with | some v => pure v σ | none => _) = _
    rw [M.laws.elem_eq, M.laws.length_eq, List.getLast?_eq_getElem?]
    cases (M.elems σ r)[(M.elems σ r).length - 1]? <;> rfl

/-! ## What the statement refuses -/

/-- list-concatenation that gives the first List itself, when there is nothing to put behind it. -/
def notNew : Primitive M := fun E args σ =>
  match args with
  | [.list r] => .ok (.list r) σ
  | args => run .listConcat E args σ

/-- spec 005 FR13, spec 011 FR2: `Concatenates` refuses a way that gives an old List, one that puts the Lists in another order, and one
that never answers. -/
theorem not_concatenates : ¬ Concatenates (notNew (M := model .v8)) ∧ ¬ Concatenates (givesUp (M := model .v8)) ∧
    ¬ Concatenates (fun E args σ => run (M := model .v8) .listConcat E args.reverse σ) := by
  -- a store with the Lists « *true* » and « »
  let one := (model .v8).alloc (model .v8).empty n%"List" []
  let two := (model .v8).alloc ((model .v8).setElems one.2 one.1 [.bool true]) n%"List" []
  let σ := (model .v8).setElems two.2 two.1 [.bool false]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, σ', hs, hn, _⟩ := h PrimResult.env σ [one.1]
    cases hs
    exact absurd (congrArg Contents.kind hn) (by decide +kernel)
  · obtain ⟨r, σ', hs, _⟩ := h PrimResult.env σ []
    cases hs
  · obtain ⟨r, σ', hs, _, hc⟩ := h PrimResult.env σ [one.1, two.1]
    have hc := congrArg Contents.elems (hc r)
    rw [ite_eq_left rfl] at hc
    have : (model .v8).elems σ' r = [.bool false, .bool true] := by
      have := congrArg (fun x : Res (model .v8) (Value (model .v8)) => match x with
        | .ok (.list r) σ => (model .v8).elems σ r
        | _ => []) hs
      exact this.symm.trans (by decide +kernel)
    exact absurd (this.symm.trans hc) (by decide +kernel)

/-- spec 005 FR13, spec 011 FR3: the laws of a model refuse a List whose blocks are shared too far: one that has the other's elements only up
to its last whole block. -/
theorem laws_refuse_a_shared_block :
    ¬ Laws { ops .v8 with extend := fun σ r other vs => σ.setElems r ((σ.elems other).toList.take (32 * (σ.elems other).blocks) ++ vs) } := by
  intro h
  let one := (model .v8).alloc (model .v8).empty n%"List" []
  let two := (model .v8).alloc ((model .v8).setElems one.2 one.1 (List.replicate 33 (.bool true))) n%"List" []
  have := congrArg (fun c => c.elems.length) (h.extend_eq two.2 two.1 one.1 [] (by decide +kernel) two.1)
  exact absurd this (by decide +kernel)

/-- spec 005 FR13, spec 011 FR3: the laws of a model refuse a queue that loses a whole block with its first element, as one would that counts blocks and not elements. -/
theorem laws_refuse_a_lost_block :
    ¬ Laws { ops .v8 with removeFirst := fun σ r => σ.setElems r ((σ.elems r).toList.drop (if (σ.elems r).blocks = 0 then 1 else 32)) } := by
  intro h
  let one := (model .v8).alloc (model .v8).empty n%"List" []
  have := congrArg (fun c => c.elems.length) (h.removeFirst_eq ((model .v8).setElems one.2 one.1 (List.replicate 33 (.bool true))) one.1 (by decide +kernel) one.1)
  exact absurd this (by decide +kernel)

end EcmaEngine.ListCorrect
