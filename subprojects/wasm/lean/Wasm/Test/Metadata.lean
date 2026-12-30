import Wasm.Metadata
import Wasm.Test.Language

/-!
# Tests of code metadata

A section of branch hints and the instruction that a hint is for (spec 016 FR17).
-/

namespace Wasm.Test.Metadata

/-- A number below 128 is its own byte. -/
theorem small {n : U32} {b : Byte} (h : b.toNat < 2 ^ 7) (e : n = BitVec.ofNat 32 b.toNat) : Spec.Bu32 [b] n := by
  subst e
  exact .mk (.byte .mk h (Nat.lt_of_lt_of_le h (by decide)) (by simp [uN.mk?, Nat.lt_of_lt_of_le h (by decide : 2 ^ 7 ≤ 2 ^ 32)]))

/-- One thing, as a list. -/
theorem one {α : Type} {B : List Byte → α → Prop} {bs : List Byte} {a : α} (g : B bs a) : Spec.Blist B (0x01 :: bs) [a] := by
  have := Spec.Blist.mk (BX := B) (els := [a]) (bs_1s := [bs]) (small (b := 0x01) (by decide) rfl) rfl rfl (by simpa using g)
  simpa using this

/-- spec 016 FR17: a section with one hint, for the instruction at offset 3 of function 0, which is likely. -/
theorem section_of_a_hint : Spec.Bbranchhintsec
    ([0x00, 0x20, 0x19] ++ "metadata.code.branch_hint".toUTF8.data.toList ++ [0x01, 0x00, 0x01, 0x03, 0x01, 0x01])
    [⟨0, [⟨3, .likely⟩]⟩] := by
  have item : Spec.Bcodemetadataitem branchHints [0x03, 0x01, 0x01] ⟨3, .likely⟩ :=
    .mk (bs := [0x03]) (bs_1 := [0x01]) (bs_2 := [0x01]) (size := 1) (small (by decide) rfl) (small (by decide) rfl) (.likely .mk) rfl
  have function : Spec.Bcodemetadatafunc branchHints [0x00, 0x01, 0x03, 0x01, 0x01] ⟨0, [⟨3, .likely⟩]⟩ :=
    .mk (bs := [0x00]) (.mk (small (by decide) rfl)) (one item)
  have name : Spec.Bname (0x19 :: "metadata.code.branch_hint".toUTF8.data.toList) branchHints.sectionName := by
    have bytes : Spec.Blist Spec.Bbyte (0x19 :: "metadata.code.branch_hint".toUTF8.data.toList) "metadata.code.branch_hint".toUTF8.data.toList := by
      have := Spec.Blist.mk (BX := Spec.Bbyte) (els := "metadata.code.branch_hint".toUTF8.data.toList) (bs_1s := "metadata.code.branch_hint".toUTF8.data.toList.map fun b => [b])
        (small (b := 0x19) (by decide) rfl) (by decide +kernel) (by simp) (by
          intro x y h
          have : ∀ bs : List Byte, (x, y) ∈ List.zip bs (bs.map fun b => [b]) → y = [x] := by
            intro bs
            induction bs with
            | nil => nofun
            | cons b bs ih =>
              rw [List.map_cons, List.zip_cons_cons, List.mem_cons]
              rintro (h | h)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
              · exact ih h
          rw [this _ h]; exact .mk)
      rw [Binary.flatten_bytes] at this
      exact this
    exact .mk bytes (by decide +kernel)
  have := Spec.Bsection_.X (BX := Spec.Bcodemetadata branchHints) (N := 0) (c := 0x00) (bs := [0x00]) (bs_1 := [0x20]) (len := 32) rfl .mk (small (by decide) rfl)
    (.mk name (one function) (by simp [MetadataOrdered])) (by decide +kernel)
  simpa [Spec.Bbranchhintsec, Spec.Bcodemetadatasec, List.append_assoc] using this

/-- The code of a function with a parameter: `(br_if 0 (local.get 0))`. Its bytes begin with the number of groups of locals. -/
def code : List Byte := [0x00, 0x20, 0x00, 0x0D, 0x00, 0x0B]

def body : Code := ([], [.LOCAL_GET 0, .BR_IF 0])

/-- spec 016 FR17: at offset 3 of these bytes the `br_if` begins, so the hint of `section_of_a_hint` fits. -/
theorem hints_of_a_module : BranchHintsOk 0 [(code, body)] [⟨0, [⟨3, .likely⟩]⟩] := by
  intro f h
  cases List.mem_singleton.mp h
  refine ⟨Nat.zero_le _, code, body, rfl, fun i h => ?_⟩
  cases List.mem_singleton.mp h
  refine ⟨.BR_IF 0, ?_, trivial⟩
  have none : Spec.Blist Spec.Blocals [0x00] [] := .mk (n := 0) (bs := [0x00]) (bs_1s := []) (small (by decide) rfl) rfl rfl (by simp)
  have get : Spec.Binstr [0x20, 0x00] (.LOCAL_GET 0) := .LOCAL_GET (bs := [0x00]) (.mk (small (by decide) rfl))
  have branch : Spec.Binstr [0x0D, 0x00] (.BR_IF 0) := .BR_IF (bs := [0x00]) (.mk (small (by decide) rfl))
  have stands : StandsAt [[0x20, 0x00], [0x0D, 0x00]] [.LOCAL_GET 0, .BR_IF 0] 2 [0x0D, 0x00] (.BR_IF 0) :=
    ⟨⟨rfl, by
      intro i bs h
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact get
      · exact branch⟩, 1, rfl, rfl, rfl⟩
  exact CodeAt.mk (locss := []) (k := 2) none (.outer stands)

/-- spec 016 FR17: only the two instructions that branch on a number can have a hint. -/
theorem others_have_no_hint : ¬BranchHint.MayStandAt (.LOCAL_GET 0) ∧ ¬BranchHint.MayStandAt (.BR 0) ∧ BranchHint.MayStandAt (.IF_ELSE (.RESULT none) [] []) := ⟨id, id, trivial⟩

/-- spec 016 FR17: what a reader of the hints asks. -/
theorem hint_is_found : hintAt [⟨0, [⟨3, .likely⟩]⟩] 0 3 = some .likely ∧ hintAt [⟨0, [⟨3, .likely⟩]⟩] 0 1 = none ∧ hintAt [⟨0, [⟨3, .likely⟩]⟩] 1 3 = none := by decide

/-- spec 016 FR17: two hints for one function have to be in the order of their offsets, and each offset is there once. -/
theorem order_is_asked : ¬MetadataOrdered [(⟨0, [⟨5, .likely⟩, ⟨3, .unlikely⟩]⟩ : CodeMetadataFunc BranchHint)] ∧ ¬MetadataOrdered [(⟨0, [⟨3, .likely⟩, ⟨3, .unlikely⟩]⟩ : CodeMetadataFunc BranchHint)] := by
  constructor <;> · intro h; have := h.2 _ (List.mem_singleton.mpr rfl); revert this; decide

end Wasm.Test.Metadata
