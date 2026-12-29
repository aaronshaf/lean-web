/-!
# Hangul syllables

"The Unicode Standard contains both a large set of precomposed modern Hangul syllables and a set of conjoining Hangul jamo" (chapter 3,
§3.12). Their decomposition and composition are arithmetic, so no table has them (spec 061 FR2). The names of the constants
are the standard's.
-/

namespace Unicode.Hangul

def SBase : Nat := 0xAC00
def LBase : Nat := 0x1100
def VBase : Nat := 0x1161
/-- "one less than the beginning of the range of trailing consonants". -/
def TBase : Nat := 0x11A7
def LCount : Nat := 19
def VCount : Nat := 21
/-- "one more than the number of trailing consonants". -/
def TCount : Nat := 28
/-- `VCount * TCount`. -/
def NCount : Nat := 588
/-- `LCount * NCount`. -/
def SCount : Nat := 11172

/-- The index of a precomposed syllable, "SIndex = s - SBase". -/
def index? (s : Nat) : Option Nat := match Nat.ble SBase s && Nat.blt s (SBase + SCount) with
  | true => some (Nat.sub s SBase)
  | false => none

/-- The arithmetic decomposition mapping of a precomposed syllable (§3.12.2): of an LV syllable its two jamo, and of an LVT syllable the
LV syllable and the last jamo. -/
def mapping? (s : Nat) : Option (List Nat) := match index? s with
  | none => none
  | some i => match Nat.mod i TCount with
    | 0 => some [LBase + Nat.div i NCount, VBase + Nat.div (Nat.mod i NCount) TCount]
    | t => some [SBase + Nat.mul (Nat.div i TCount) TCount, TBase + t]

/-- The full canonical decomposition of a precomposed syllable. -/
def decomposition? (s : Nat) : Option (List Nat) := match index? s with
  | none => none
  | some i =>
    let l := LBase + Nat.div i NCount
    let v := VBase + Nat.div (Nat.mod i NCount) TCount
    match Nat.mod i TCount with
    | 0 => some [l, v]
    | t => some [l, v, TBase + t]

/-- The precomposed syllable of two characters: of a leading consonant and a vowel, or of an LV syllable and a trailing consonant
(§3.12.3). -/
def compose? (a b : Nat) : Option Nat :=
  match Nat.ble LBase a && Nat.blt a (LBase + LCount) && Nat.ble VBase b && Nat.blt b (VBase + VCount) with
  | true => some (SBase + Nat.mul (Nat.sub a LBase) NCount + Nat.mul (Nat.sub b VBase) TCount)
  | false => match index? a, Nat.blt TBase b && Nat.blt b (TBase + TCount) with
    | some i, true => match Nat.mod i TCount with
      | 0 => some (a + Nat.sub b TBase)
      | _ => none
    | _, _ => none

theorem index?_iff {s i : Nat} : index? s = some i ↔ s = 0xAC00 + i ∧ i < 11172 := by
  have h : (Nat.ble SBase s && Nat.blt s (SBase + SCount)) = decide (0xAC00 ≤ s ∧ s < 0xAC00 + 11172) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_iff]; rfl
  unfold index?
  rw [h]
  split
  · next h => have := of_decide_eq_true h; simp only [Option.some.injEq, SBase, Nat.sub_eq]; omega
  · next h => have := of_decide_eq_false h; simp only [reduceCtorEq, false_iff]; omega

/-- What the mapping of a syllable is, by its index. -/
theorem mapping?_iff {s : Nat} {text : List Nat} : mapping? s = some text ↔ ∃ i, s = 0xAC00 + i ∧ i < 11172 ∧
    ((i % 28 = 0 ∧ text = [0x1100 + i / 588, 0x1161 + i % 588 / 28]) ∨
      (i % 28 ≠ 0 ∧ text = [0xAC00 + i / 28 * 28, 0x11A7 + i % 28])) := by
  unfold mapping?
  constructor
  · intro h
    split at h
    · cases h
    · next i hi =>
      obtain ⟨hs, hi⟩ := index?_iff.1 hi
      refine ⟨i, hs, hi, ?_⟩
      split at h
      · next h0 => exact .inl ⟨h0, (Option.some.inj h).symm⟩
      · next h0 => exact .inr ⟨h0, (Option.some.inj h).symm⟩
  · rintro ⟨i, hs, hi, h⟩
    rw [index?_iff.2 ⟨hs, hi⟩]
    dsimp only
    rcases h with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · rw [show Nat.mod i TCount = 0 from h0]; rfl
    · split
      · next h => exact absurd h h0
      · rfl

/-- What two characters are composed to. -/
theorem compose?_iff_of_index {a b s : Nat} : compose? a b = some s ↔
    (0x1100 ≤ a ∧ a < 0x1113 ∧ 0x1161 ≤ b ∧ b < 0x1176 ∧ s = 0xAC00 + (a - 0x1100) * 588 + (b - 0x1161) * 28) ∨
      (∃ i, a = 0xAC00 + i ∧ i < 11172 ∧ i % 28 = 0 ∧ 0x11A7 < b ∧ b < 0x11C3 ∧ s = a + (b - 0x11A7)) := by
  have h1 : (Nat.ble LBase a && Nat.blt a (LBase + LCount) && Nat.ble VBase b && Nat.blt b (VBase + VCount)) =
      decide (0x1100 ≤ a ∧ a < 0x1113 ∧ 0x1161 ≤ b ∧ b < 0x1176) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_iff, and_assoc]; rfl
  have h2 : (Nat.blt TBase b && Nat.blt b (TBase + TCount)) = decide (0x11A7 < b ∧ b < 0x11C3) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_iff]; rfl
  unfold compose?
  rw [h1, h2]
  split
  · next h =>
    have h := of_decide_eq_true h
    simp only [Option.some.injEq, SBase, LBase, VBase, NCount, TCount, Nat.mul_eq, Nat.sub_eq]
    refine ⟨fun he => .inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he.symm⟩, fun he => ?_⟩
    rcases he with ⟨_, _, _, _, he⟩ | ⟨i, ha, _⟩
    · exact he.symm
    · omega
  · next h =>
    have h := of_decide_eq_false h
    refine Iff.trans ?_ (or_iff_right fun ⟨a1, a2, a3, a4, _⟩ => h ⟨a1, a2, a3, a4⟩).symm
    constructor
    · intro he
      split at he
      · next i hi ht =>
        obtain ⟨ha, hi⟩ := index?_iff.1 hi
        have ht := of_decide_eq_true ht
        split at he
        · next h0 =>
          simp only [Option.some.injEq, TBase, Nat.sub_eq] at he
          exact ⟨i, ha, hi, h0, ht.1, ht.2, he.symm⟩
        · cases he
      · cases he
    · rintro ⟨i, ha, hi, h0, hb, hb', hs⟩
      have ht : decide (0x11A7 < b ∧ b < 0x11C3) = true := by simp only [hb, hb', and_self, decide_true]
      rw [index?_iff.2 ⟨ha, hi⟩, ht]
      dsimp only
      rw [show Nat.mod i TCount = 0 from h0, hs]
      simp only [TBase, Nat.sub_eq]

/-- spec 061 FR20: what the mapping of a syllable takes apart is composed to that syllable again, and nothing else is composed. -/
theorem compose?_iff {a b s : Nat} : compose? a b = some s ↔ mapping? s = some [a, b] := by
  rw [compose?_iff_of_index, mapping?_iff]
  simp only [List.cons.injEq, and_true]
  constructor
  · rintro (⟨h1, h2, h3, h4, hs⟩ | ⟨i, ha, hi, h0, h1, h2, hs⟩)
    · exact ⟨(a - 0x1100) * 588 + (b - 0x1161) * 28, by omega, by omega, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨i + (b - 0x11A7), by omega, by omega, .inr ⟨by omega, by omega, by omega⟩⟩
  · rintro ⟨i, hs, hi, ⟨h0, ha, hb⟩ | ⟨h0, ha, hb⟩⟩
    · exact .inl ⟨by omega, by omega, by omega, by omega, by omega⟩
    · exact .inr ⟨i / 28 * 28, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- spec 061 FR20: the full decomposition of a syllable is its mapping with the first character's in its place, if that has one. -/
theorem decomposition?_eq (s : Nat) : decomposition? s = (mapping? s).map fun text => match text with
    | a :: rest => (mapping? a).getD [a] ++ rest
    | [] => [] := by
  cases hs : index? s with
  | none => simp only [decomposition?, mapping?, hs, Option.map_none]
  | some i =>
    obtain ⟨rfl, hi⟩ := index?_iff.1 hs
    by_cases h0 : i % 28 = 0
    · have hm : mapping? (0xAC00 + i) = some [0x1100 + i / 588, 0x1161 + i % 588 / 28] :=
        mapping?_iff.2 ⟨i, rfl, hi, .inl ⟨h0, rfl⟩⟩
      have hl : mapping? (0x1100 + i / 588) = none := by
        cases h : mapping? (0x1100 + i / 588) with
        | none => rfl
        | some _ => obtain ⟨j, hj, _⟩ := mapping?_iff.1 h; omega
      rw [hm, Option.map_some]
      simp only [hl, Option.getD_none, decomposition?, hs]
      rw [show Nat.mod i TCount = 0 from h0]; rfl
    · have hm : mapping? (0xAC00 + i) = some [0xAC00 + i / 28 * 28, 0x11A7 + i % 28] :=
        mapping?_iff.2 ⟨i, rfl, hi, .inr ⟨h0, rfl⟩⟩
      have hl : mapping? (0xAC00 + i / 28 * 28) = some [0x1100 + i / 588, 0x1161 + i % 588 / 28] :=
        mapping?_iff.2 ⟨i / 28 * 28, rfl, by omega, .inl ⟨by omega, by
          rw [show i / 28 * 28 / 588 = i / 588 by omega, show i / 28 * 28 % 588 / 28 = i % 588 / 28 by omega]⟩⟩
      rw [hm, Option.map_some]
      simp only [hl, Option.getD_some, decomposition?, hs]
      split
      · next h => exact absurd h h0
      · rfl

end Unicode.Hangul
