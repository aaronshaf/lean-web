import Images.Webp.Encode

/-!
# Proof of `Images.Webp.Transform.undo_apply`

Each lossless WebP transform (`subtractGreen`, `color`, `predictor`, `colorIndexing`)
is inverted exactly by `Transform.undo` (RFC 9649 §3.5, spec 066 FR17).
-/

namespace Images.Webp

open Images.Gen.Webp

/-! ## Pixel component lemmas -/

private theorem ALPHA_argb (a r g b : UInt8) : ALPHA (argb a r g b) = a := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ALPHA, argb, hi, show (24 : Nat) + i < 32 by omega, show ¬(24 + i < 24) by omega,
    show ¬(24 + i < 16) by omega, show ¬(24 + i < 8) by omega,
    show 24 + i - 24 = i by omega,
    BitVec.getLsbD_of_ge r.toBitVec (24 + i - 16) (by omega),
    BitVec.getLsbD_of_ge g.toBitVec (24 + i - 8) (by omega),
    BitVec.getLsbD_of_ge b.toBitVec (24 + i) (by omega)]

private theorem RED_argb (a r g b : UInt8) : RED (argb a r g b) = r := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [RED, argb, hi, show (16 : Nat) + i < 32 by omega, show 16 + i < 24 by omega,
    show ¬(16 + i < 16) by omega,
    show 16 + i - 16 = i by omega,
    BitVec.getLsbD_of_ge g.toBitVec (16 + i - 8) (by omega),
    BitVec.getLsbD_of_ge b.toBitVec (16 + i) (by omega)]

private theorem GREEN_argb (a r g b : UInt8) : GREEN (argb a r g b) = g := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [GREEN, argb, hi, show (8 : Nat) + i < 32 by omega, show 8 + i < 24 by omega,
    show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega,
    show 8 + i - 8 = i by omega]

private theorem BLUE_argb (a r g b : UInt8) : BLUE (argb a r g b) = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BLUE, argb, hi]

private theorem argb_components (p : UInt32) : argb (ALPHA p) (RED p) (GREEN p) (BLUE p) = p := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [argb, ALPHA, RED, GREEN, BLUE, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight]
  by_cases h8 : i < 8
  · simp [hi, h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h8, h16, show i < 24 by omega, show i - 8 < 8 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [hi, h8, h16, h24, show i - 16 < 8 by omega, show ¬(i - 8 < 8) by omega,
          show 16 + (i - 16) = i by omega]
      · simp [hi, h8, h16, h24, show i - 24 < 8 by omega, show ¬(i - 16 < 8) by omega,
          show ¬(i - 8 < 8) by omega, show 24 + (i - 24) = i by omega]

private theorem uint8_sub_add_cancel (a b : UInt8) : a - b + b = a := by
  apply UInt8.eq_of_toBitVec_eq
  simp

private theorem uint8_sub_sub_add_add (a b c : UInt8) : a - b - c + b + c = a := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [UInt8.toBitVec_add, UInt8.toBitVec_sub]
  rw [BitVec.add_assoc, BitVec.add_comm b.toBitVec c.toBitVec, ← BitVec.add_assoc,
    BitVec.sub_add_cancel, BitVec.sub_add_cancel]

private theorem addGreenToBlueAndRed_subtractGreen (p : UInt32) :
    addGreenToBlueAndRed (subtractGreen p) = p := by
  simp only [addGreenToBlueAndRed, subtractGreen, ALPHA_argb, RED_argb, GREEN_argb, BLUE_argb,
    uint8_sub_add_cancel, argb_components]

private theorem colorTransformElement_of_pixel (cte : ColorTransformElement) :
    ColorTransformElement.of cte.pixel = cte := by
  cases cte
  simp only [ColorTransformElement.of, ColorTransformElement.pixel, RED_argb, GREEN_argb, BLUE_argb]

private theorem inverseTransform_colorTransform (cte : ColorTransformElement) (p : UInt32) :
    inverseTransform cte (colorTransform cte p) = p := by
  simp only [inverseTransform, colorTransform, ALPHA_argb, RED_argb, GREEN_argb, BLUE_argb,
    uint8_sub_add_cancel, uint8_sub_sub_add_add, argb_components]

private theorem predictorTransformOutput_residualOf (actual pred : UInt32) :
    predictorTransformOutput (residualOf actual pred) pred = actual := by
  simp only [predictorTransformOutput, residualOf, each, ALPHA_argb, RED_argb, GREEN_argb,
    BLUE_argb, uint8_sub_add_cancel, argb_components]

/-! ## Arithmetic and block indexing lemmas -/

private theorem div_lt_divRoundUp {x n d : Nat} (hx : x < n) (hd : 0 < d) :
    x / d < divRoundUp n d := by
  simp only [divRoundUp]
  have h1 : x / d * d ≤ x := Nat.div_mul_le_self x d
  have h2 : (x / d + 1) * d ≤ n + d - 1 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 : x / d + 1 ≤ (n + d - 1) / d := (Nat.le_div_iff_mul_le hd).2 h2
  omega

private theorem blockOf_lt {size_bits width height x y : Nat}
    (hx : x < width) (hy : y < height) :
    blockOf size_bits (divRoundUp width (1 <<< size_bits)) x y <
      divRoundUp width (1 <<< size_bits) * divRoundUp height (1 <<< size_bits) := by
  have hd : 0 < 1 <<< size_bits := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.two_pow_pos size_bits
  have hxd : x >>> size_bits < divRoundUp width (1 <<< size_bits) := by
    rw [Nat.shiftRight_eq_div_pow]
    have hshift : 1 <<< size_bits = 2 ^ size_bits := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hshift]
    exact div_lt_divRoundUp hx (Nat.two_pow_pos size_bits)
  have hyd : y >>> size_bits < divRoundUp height (1 <<< size_bits) := by
    rw [Nat.shiftRight_eq_div_pow]
    have hshift : 1 <<< size_bits = 2 ^ size_bits := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hshift]
    exact div_lt_divRoundUp hy (Nat.two_pow_pos size_bits)
  simp only [blockOf]
  have hle : y >>> size_bits + 1 ≤ divRoundUp height (1 <<< size_bits) := hyd
  calc (y >>> size_bits) * divRoundUp width (1 <<< size_bits) + x >>> size_bits
      < (y >>> size_bits) * divRoundUp width (1 <<< size_bits) + divRoundUp width (1 <<< size_bits) :=
        Nat.add_lt_add_left hxd _
    _ = (y >>> size_bits + 1) * divRoundUp width (1 <<< size_bits) := by
        rw [Nat.add_mul, Nat.one_mul]
    _ ≤ divRoundUp height (1 <<< size_bits) * divRoundUp width (1 <<< size_bits) :=
        Nat.mul_le_mul_right _ hle
    _ = divRoundUp width (1 <<< size_bits) * divRoundUp height (1 <<< size_bits) :=
        Nat.mul_comm _ _

private theorem div_mod_of_mul_add {width x y : Nat} (hx : x < width) :
    (y * width + x) / width = y ∧ (y * width + x) % width = x := by
  have hw : 0 < width := by omega
  constructor
  · rw [Nat.mul_comm y width, Nat.mul_add_div hw, Nat.div_eq_of_lt hx, Nat.add_zero]
  · rw [Nat.mul_comm y width, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem mul_add_lt_mul {width height x y : Nat} (hx : x < width) (hy : y < height) :
    y * width + x < width * height := by
  calc y * width + x
      < y * width + width := Nat.add_lt_add_left hx _
    _ = (y + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ height * width := Nat.mul_le_mul_right width hy
    _ = width * height := Nat.mul_comm height width

private theorem getElem!_eq_getElem {α : Type _} [Inhabited α] (a : Array α) (i : Nat)
    (hi : i < a.size) : a[i]! = a[i] := by
  simp [hi]

/-! ## `predictedAt` congruence -/

private theorem predictedAt_congr {a b : Array UInt32} {width x y : Nat} {mode : UInt32}
    (hx : x < width) (h : ∀ j, j < y * width + x → a[j]! = b[j]!) :
    predictedAt a width x y mode = predictedAt b width x y mode := by
  unfold predictedAt
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp only [↓reduceIte, hx0]
      exact h (0 * width + x - 1) (by omega)
  · simp only [hy0, ↓reduceIte]
    have hyw : width ≤ y * width := Nat.le_mul_of_pos_left width (by omega)
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte]
      have hw : 0 < width := by omega
      exact h (y * width + 0 - width) (by omega)
    · simp only [hx0, ↓reduceIte]
      have hw : 2 ≤ width := by omega
      have h1 : y * width + x - 1 < y * width + x := by omega
      have h2 : y * width + x - width < y * width + x := by omega
      have h3 : y * width + x - width + 1 < y * width + x := by omega
      have h4 : y * width + x - width - 1 < y * width + x := by omega
      rw [h _ h1, h _ h2, h _ h3, h _ h4]

/-! ## Nested `Nat.fold` helpers -/

private theorem nat_fold_modify_invariant {width height : Nat} {image out : Array UInt32}
    {f : Nat → Nat → Array UInt32 → UInt32 → UInt32}
    (himg : image.size = width * height)
    (hout : out.size = width * height)
    (hstep : ∀ (cur : Array UInt32) (x y : Nat),
      x < width → y < height →
      cur.size = width * height →
      (∀ j, j < y * width + x → cur[j]! = image[j]!) →
      (∀ j, y * width + x ≤ j → j < width * height → cur[j]! = out[j]!) →
      f x y cur cur[y * width + x]! = image[y * width + x]!) :
    (Nat.fold height (init := out) fun y _ acc =>
      Nat.fold width (init := acc) fun x _ acc =>
        acc.modify (y * width + x) fun v => f x y acc v) = image := by
  have inner : ∀ (y : Nat) (hy : y < height) (n : Nat) (hn : n ≤ width) (acc : Array UInt32),
      acc.size = width * height →
      (∀ j, j < y * width → acc[j]! = image[j]!) →
      (∀ j, y * width ≤ j → j < width * height → acc[j]! = out[j]!) →
      let res := Nat.fold n (init := acc) fun x _ acc =>
        acc.modify (y * width + x) fun v => f x y acc v
      res.size = width * height ∧
      (∀ j, j < y * width + n → res[j]! = image[j]!) ∧
      (∀ j, y * width + n ≤ j → j < width * height → res[j]! = out[j]!) := by
    intro y hy n
    induction n with
    | zero =>
      intro hn acc hsz hlt hge
      refine ⟨hsz, ?_, ?_⟩
      · intro j hj; exact hlt j (by omega)
      · intro j hj hjb; exact hge j (by omega) hjb
    | succ k ih =>
      intro hn acc hsz hlt hge
      rw [Nat.fold_succ]
      have ⟨hsz', hlt', hge'⟩ := ih (by omega) acc hsz hlt hge
      have hidx : y * width + k < width * height := mul_add_lt_mul (by omega) hy
      have hf := hstep _ k y (by omega) hy hsz' hlt' hge'
      refine ⟨?_, ?_, ?_⟩
      · simpa [Array.size_modify] using hsz'
      · intro j hj
        by_cases hjk : j = y * width + k
        · subst hjk
          rw [getElem!_eq_getElem _ _ (by simpa [Array.size_modify] using hsz'.symm ▸ hidx)]
          simp only [Array.getElem_modify, ↓reduceIte]
          rw [← getElem!_eq_getElem _ _ (hsz'.symm ▸ hidx)]
          exact hf
        · rw [getElem!_eq_getElem _ _ (by simpa [Array.size_modify] using hsz'.symm ▸ (by omega : j < width * height))]
          simp only [Array.getElem_modify]
          have hne : y * width + k ≠ j := by omega
          simp only [hne, ↓reduceIte]
          rw [← getElem!_eq_getElem _ _ (by omega : j < _)]
          exact hlt' j (by omega)
      · intro j hj hjb
        rw [getElem!_eq_getElem _ _ (by simpa [Array.size_modify] using hsz'.symm ▸ hjb)]
        simp only [Array.getElem_modify]
        have hne : y * width + k ≠ j := by omega
        simp only [hne, ↓reduceIte]
        rw [← getElem!_eq_getElem _ _ (by omega : j < _)]
        exact hge' j (by omega) hjb
  have outer : ∀ (m : Nat) (hm : m ≤ height),
      let res := Nat.fold m (init := out) fun y _ acc =>
        Nat.fold width (init := acc) fun x _ acc =>
          acc.modify (y * width + x) fun v => f x y acc v
      res.size = width * height ∧
      (∀ j, j < m * width → res[j]! = image[j]!) ∧
      (∀ j, m * width ≤ j → j < width * height → res[j]! = out[j]!) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hout, fun j hj => by simp at hj, fun j _ _ => rfl⟩
    | succ r ih =>
      intro hm
      rw [Nat.fold_succ]
      have ⟨hsz', hlt', hge'⟩ := ih (by omega)
      have ⟨hsz'', hlt'', hge''⟩ := inner r (by omega) width (Nat.le_refl _) _ hsz' hlt' hge'
      have hrw : r * width + width = (r + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      rw [hrw] at hlt'' hge''
      exact ⟨hsz'', hlt'', hge''⟩
  have ⟨hsz, hlt, _⟩ := outer height (Nat.le_refl _)
  apply Array.ext (by rw [hsz, himg])
  intro j hj1 hj2
  have hj : j < height * width := by
    rw [Nat.mul_comm, ← hsz]
    exact hj1
  have := hlt j hj
  rwa [getElem!_eq_getElem _ _ hj1, getElem!_eq_getElem _ _ hj2] at this

/-! ## `colorsOf` and `places` lemmas -/

private def colorsOfStep (acc : Array UInt32 × Std.HashMap UInt32 Unit) (color : UInt32) :
    Array UInt32 × Std.HashMap UInt32 Unit :=
  if acc.1.size > 256 || acc.2.contains color then acc
  else (acc.1.push color, acc.2.insert color ())

private theorem colorsOfStep_size_le (acc : Array UInt32 × Std.HashMap UInt32 Unit) (c : UInt32) :
    acc.1.size ≤ (colorsOfStep acc c).1.size := by
  unfold colorsOfStep
  split <;> simp

private theorem colorsOf_fold_size_le (xs : List UInt32)
    (acc : Array UInt32 × Std.HashMap UInt32 Unit) :
    acc.1.size ≤ (xs.foldl colorsOfStep acc).1.size := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    exact Nat.le_trans (colorsOfStep_size_le acc x) (ih _)

private theorem colorsOfStep_mem_mono (acc : Array UInt32 × Std.HashMap UInt32 Unit) (c y : UInt32)
    (hy : y ∈ acc.1) : y ∈ (colorsOfStep acc c).1 := by
  unfold colorsOfStep
  split
  · exact hy
  · simp [Array.mem_push, hy]

private theorem colorsOf_fold_mem_mono (xs : List UInt32)
    (acc : Array UInt32 × Std.HashMap UInt32 Unit) (y : UInt32) (hy : y ∈ acc.1) :
    y ∈ (xs.foldl colorsOfStep acc).1 := by
  induction xs generalizing acc with
  | nil => exact hy
  | cons x rest ih =>
    exact ih _ (colorsOfStep_mem_mono acc x y hy)

private theorem colorsOf_fold_inv (xs : List UInt32)
    (acc : Array UInt32 × Std.HashMap UInt32 Unit)
    (hnd : acc.1.toList.Nodup)
    (hseen : ∀ c, acc.2.contains c = true ↔ c ∈ acc.1) :
    let res := xs.foldl colorsOfStep acc
    res.1.toList.Nodup ∧ (∀ c, res.2.contains c = true ↔ c ∈ res.1) := by
  induction xs generalizing acc with
  | nil => exact ⟨hnd, hseen⟩
  | cons x rest ih =>
    apply ih (colorsOfStep acc x)
    · unfold colorsOfStep
      split
      · exact hnd
      · rename_i hcond
        have hxnot : x ∉ acc.1 := by
          intro hmem
          have hc : acc.2.contains x = true := (hseen x).2 hmem
          simp [hc] at hcond
        have hlist : (acc.1.push x).toList = acc.1.toList ++ [x] := by simp
        rw [hlist, List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hxnot (Array.mem_def.2 ha)
    · intro c
      unfold colorsOfStep
      split
      · exact hseen c
      · simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.mem_push]
        rw [hseen c, or_comm]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr h.symm
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr h.symm

private theorem colorsOf_fold_subset (xs : List UInt32)
    (acc : Array UInt32 × Std.HashMap UInt32 Unit)
    (hseen : ∀ c, acc.2.contains c = true ↔ c ∈ acc.1)
    (hsz : (xs.foldl colorsOfStep acc).1.size ≤ 256) :
    ∀ x ∈ xs, x ∈ (xs.foldl colorsOfStep acc).1 := by
  induction xs generalizing acc with
  | nil => intro x hx; cases hx
  | cons x rest ih =>
    have hstep_sz : (colorsOfStep acc x).1.size ≤ 256 :=
      Nat.le_trans (colorsOf_fold_size_le rest _) hsz
    have hacc_sz : acc.1.size ≤ 256 :=
      Nat.le_trans (colorsOfStep_size_le acc x) hstep_sz
    have hseen' : ∀ c, (colorsOfStep acc x).2.contains c = true ↔ c ∈ (colorsOfStep acc x).1 := by
      intro c
      unfold colorsOfStep
      split
      · exact hseen c
      · simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.mem_push]
        rw [hseen c, or_comm]
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr h.symm
        · rintro (h | h); exact Or.inl h; exact Or.inr h.symm
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hrest
    · apply colorsOf_fold_mem_mono rest (colorsOfStep acc y) y
      unfold colorsOfStep
      split
      · rename_i hcond
        have hnot : ¬(acc.1.size > 256) := by omega
        simp only [hnot, decide_false, Bool.false_or] at hcond
        exact (hseen y).1 hcond
      · simp [Array.mem_push]
    · exact ih (colorsOfStep acc x) hseen' hsz y hrest

private theorem colorsOf_spec {image table : Array UInt32} (h : colorsOf image = some table) :
    table.size ≤ 256 ∧ table.toList.Nodup ∧ (∀ c ∈ image, c ∈ table) := by
  unfold colorsOf at h
  have hfold_eq : image.foldl (init := (#[], ({} : Std.HashMap UInt32 Unit)))
      (fun (table, seen) color =>
        if table.size > 256 || seen.contains color then (table, seen) else (table.push color, seen.insert color ()))
      = image.toList.foldl colorsOfStep (#[], ({} : Std.HashMap UInt32 Unit)) := by
    rw [← Array.foldl_toList]
    rfl
  dsimp only at h
  split at h
  · injection h with htbl
    subst htbl
    rename_i hle
    have hseen0 : ∀ c, ({} : Std.HashMap UInt32 Unit).contains c = true ↔ c ∈ (#[] : Array UInt32) := by
      intro c; simp
    have hinv := colorsOf_fold_inv image.toList (#[], ({} : Std.HashMap UInt32 Unit)) (by simp) hseen0
    have hle' : (image.toList.foldl colorsOfStep (#[], ({} : Std.HashMap UInt32 Unit))).1.size ≤ 256 := by
      rw [← hfold_eq]
      exact hle
    have hsub := colorsOf_fold_subset image.toList (#[], ({} : Std.HashMap UInt32 Unit)) hseen0 hle'
    refine ⟨hle, ?_, ?_⟩
    · rw [hfold_eq]
      exact hinv.1
    · intro c hc
      rw [hfold_eq]
      exact hsub c (Array.mem_def.1 hc)
  · cases h

private theorem foldl_insert_not_mem (l : List (UInt32 × Nat)) (m : Std.HashMap UInt32 Nat) (c : UInt32)
    (hnot : c ∉ l.map Prod.fst) :
    (l.foldl (fun acc p => acc.insert p.1 p.2) m)[c]? = m[c]? := by
  induction l generalizing m with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.foldl_cons]
    rw [ih _ hnot.2, Std.HashMap.getElem?_insert]
    have hne : (p.1 == c) = false := by
      simp [beq_eq_false_iff_ne, Ne.symm hnot.1]
    simp [hne]

private theorem foldl_insert_getElem? (l : List (UInt32 × Nat)) (m : Std.HashMap UInt32 Nat)
    (c : UInt32) (k : Nat) (hnd : (l.map Prod.fst).Nodup) (hmem : (c, k) ∈ l) :
    (l.foldl (fun acc p => acc.insert p.1 p.2) m)[c]? = some k := by
  induction l generalizing m with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [List.foldl_cons]
    rcases hmem with rfl | hrest
    · rw [foldl_insert_not_mem rest _ c hnd.1, Std.HashMap.getElem?_insert]
      simp
    · exact ih _ hnd.2 hrest

private theorem map_fst_zipIdx {α : Type _} (l : List α) (n : Nat) :
    (l.zipIdx n).map Prod.fst = l := by
  induction l generalizing n with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem mem_zipIdx_getElem {α : Type _} (l : List α) (n j : Nat) (hj : j < l.length) :
    (l[j], n + j) ∈ l.zipIdx n := by
  induction l generalizing n j with
  | nil => simp at hj
  | cons a rest ih =>
    cases j with
    | zero => simp
    | succ k =>
      have hk : k < rest.length := by simpa using hj
      have h := ih (n + 1) k hk
      simp only [List.zipIdx_cons, List.mem_cons, List.getElem_cons_succ]
      right
      rwa [show n + 1 + k = n + (k + 1) by omega] at h

private theorem places_getElem? {table : Array UInt32} (hnd : table.toList.Nodup)
    {j : Nat} (hj : j < table.size) :
    (table.zipIdx.foldl (fun places (own, i) => places.insert own i) ({} : Std.HashMap UInt32 Nat))[table[j]]? = some j := by
  rw [← Array.foldl_toList]
  have hfst : table.zipIdx.toList.map Prod.fst = table.toList := by
    rw [Array.toList_zipIdx, map_fst_zipIdx]
  have hmem : (table[j], j) ∈ table.zipIdx.toList := by
    rw [Array.toList_zipIdx]
    have h := mem_zipIdx_getElem table.toList 0 j (by simpa using hj)
    simpa using h
  exact foldl_insert_getElem? table.zipIdx.toList {} table[j] j (hfst ▸ hnd) hmem

/-! ## Bit-packing lemmas for `colorIndexing` -/

private def packDigits (bits : Nat) (d : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc + d k * 2 ^ (k * bits)) 0

private theorem packDigits_zero (bits : Nat) (d : Nat → Nat) : packDigits bits d 0 = 0 := rfl

private theorem packDigits_succ (bits : Nat) (d : Nat → Nat) (n : Nat) :
    packDigits bits d (n + 1) = packDigits bits d n + d n * 2 ^ (n * bits) := by
  simp [packDigits, List.range_succ, List.foldl_append]

private theorem packDigits_lt {bits : Nat} {d : Nat → Nat} {n : Nat}
    (hd : ∀ k < n, d k < 2 ^ bits) : packDigits bits d n < 2 ^ (n * bits) := by
  induction n with
  | zero => simp [packDigits_zero]
  | succ k ih =>
    rw [packDigits_succ]
    have hprev := ih (fun i hi => hd i (by omega))
    have hlast := hd k (by omega)
    have hpow : 2 ^ ((k + 1) * bits) = 2 ^ bits * 2 ^ (k * bits) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
    have hle : d k + 1 ≤ 2 ^ bits := hlast
    calc packDigits bits d k + d k * 2 ^ (k * bits)
        < 2 ^ (k * bits) + d k * 2 ^ (k * bits) := Nat.add_lt_add_right hprev _
      _ = (d k + 1) * 2 ^ (k * bits) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ bits * 2 ^ (k * bits) := Nat.mul_le_mul_right _ hle
      _ = 2 ^ ((k + 1) * bits) := hpow.symm

private theorem packDigits_extract {bits : Nat} {d : Nat → Nat} {n : Nat}
    (hd : ∀ k < n, d k < 2 ^ bits) :
    ∀ r < n, (packDigits bits d n / 2 ^ (r * bits)) % 2 ^ bits = d r := by
  induction n with
  | zero => intro r hr; omega
  | succ k ih =>
    intro r hr
    rw [packDigits_succ]
    by_cases hrk : r = k
    · subst hrk
      have hpos : 0 < 2 ^ (r * bits) := Nat.two_pow_pos _
      have hprev : packDigits bits d r < 2 ^ (r * bits) :=
        packDigits_lt (fun i hi => hd i (by omega))
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hprev, Nat.zero_add,
        Nat.mod_eq_of_lt (hd r (by omega))]
    · have hrlt : r < k := by omega
      have hpos : 0 < 2 ^ (r * bits) := Nat.two_pow_pos _
      have hsplit : k * bits = (k - r - 1) * bits + bits + r * bits := by
        have : k = (k - r - 1) + 1 + r := by omega
        calc k * bits = ((k - r - 1) + 1 + r) * bits := by rw [← this]
          _ = (k - r - 1) * bits + bits + r * bits := by simp [Nat.add_mul]
      have hmul : d k * 2 ^ (k * bits) = (d k * 2 ^ ((k - r - 1) * bits) * 2 ^ bits) * 2 ^ (r * bits) := by
        rw [hsplit, Nat.pow_add, Nat.pow_add]
        simp [Nat.mul_assoc]
      rw [hmul, Nat.add_mul_div_right _ _ hpos]
      rw [show d k * 2 ^ ((k - r - 1) * bits) * 2 ^ bits = (d k * 2 ^ ((k - r - 1) * bits)) * 2 ^ bits from rfl]
      rw [Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hd i (by omega)) r hrlt

private theorem widthBits_props {s : Nat} (hs : s ≤ 256) :
    (1 <<< widthBits s) * (8 >>> widthBits s) = 8 ∧ s ≤ 2 ^ (8 >>> widthBits s) := by
  unfold widthBits
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · simp; omega

private theorem fold_build_getElem! {width height : Nat} {f : Nat → Nat → UInt32}
    {x y : Nat} (hx : x < width) (hy : y < height) :
    (Nat.fold height (init := Array.emptyWithCapacity (width * height)) fun r _ out =>
      Nat.fold width (init := out) fun c _ out => out.push (f c r))[y * width + x]! = f x y := by
  have inner : ∀ (n : Nat) (r : Nat) (acc : Array UInt32),
      let res := Nat.fold n (init := acc) fun c _ out => out.push (f c r)
      res.size = acc.size + n ∧
      (∀ i, i < acc.size → res[i]! = acc[i]!) ∧
      (∀ c, c < n → res[acc.size + c]! = f c r) := by
    intro n r
    induction n with
    | zero =>
      intro acc
      refine ⟨by simp, fun i _ => rfl, fun c hc => by omega⟩
    | succ k ih =>
      intro acc
      rw [Nat.fold_succ]
      have ⟨hsz, hprev, hnew⟩ := ih acc
      refine ⟨by simp [hsz, Nat.add_assoc], ?_, ?_⟩
      · intro i hi
        rw [getElem!_eq_getElem _ _ (by simp [hsz]; omega)]
        rw [Array.getElem_push_lt (by omega)]
        rw [← getElem!_eq_getElem _ _ (by omega)]
        exact hprev i hi
      · intro c hc
        by_cases hck : c = k
        · subst hck
          rw [getElem!_eq_getElem _ _ (by simp [hsz])]
          have heq : acc.size + c = (Nat.fold c (init := acc) fun c _ out => out.push (f c r)).size := hsz.symm
          simp [heq]
        · rw [getElem!_eq_getElem _ _ (by simp [hsz]; omega)]
          rw [Array.getElem_push_lt (by omega)]
          rw [← getElem!_eq_getElem _ _ (by omega)]
          exact hnew c (by omega)
  have outer : ∀ (m : Nat) (acc : Array UInt32),
      let res := Nat.fold m (init := acc) fun r _ out =>
        Nat.fold width (init := out) fun c _ out => out.push (f c r)
      res.size = acc.size + m * width ∧
      (∀ i, i < acc.size → res[i]! = acc[i]!) ∧
      (∀ r c, r < m → c < width → res[acc.size + r * width + c]! = f c r) := by
    intro m
    induction m with
    | zero =>
      intro acc
      refine ⟨by simp, fun i _ => rfl, fun r _ hr _ => by omega⟩
    | succ k ih =>
      intro acc
      rw [Nat.fold_succ]
      have ⟨hsz1, hprev1, hnew1⟩ := ih acc
      have ⟨hsz2, hprev2, hnew2⟩ := inner width k (Nat.fold k (init := acc) fun r _ out =>
        Nat.fold width (init := out) fun c _ out => out.push (f c r))
      refine ⟨by rw [hsz2, hsz1, Nat.add_assoc, Nat.add_mul, Nat.one_mul], ?_, ?_⟩
      · intro i hi
        rw [hprev2 i (by omega), hprev1 i hi]
      · intro r c hr hc
        by_cases hrk : r = k
        · subst hrk
          have hidx : acc.size + r * width + c = (Nat.fold r (init := acc) fun r _ out =>
            Nat.fold width (init := out) fun c _ out => out.push (f c r)).size + c := by omega
          rw [hidx]
          exact hnew2 c hc
        · rw [hprev2 _ (by
            have hlt_rk := mul_add_lt_mul hc (by omega : r < k)
            rw [Nat.mul_comm width k] at hlt_rk
            omega)]
          exact hnew1 r c (by omega) hc
  have h := outer height (Array.emptyWithCapacity (width * height))
  have hres := h.2.2 y x hy hx
  simpa using hres

private theorem fold_build_size {width height : Nat} {f : Nat → Nat → UInt32} :
    (Nat.fold height (init := Array.emptyWithCapacity (width * height)) fun r _ out =>
      Nat.fold width (init := out) fun c _ out => out.push (f c r)).size = width * height := by
  have inner : ∀ (n : Nat) (r : Nat) (acc : Array UInt32),
      (Nat.fold n (init := acc) fun c _ out => out.push (f c r)).size = acc.size + n := by
    intro n r
    induction n with
    | zero => intro acc; simp
    | succ k ih => intro acc; rw [Nat.fold_succ]; simp [ih, Nat.add_assoc]
  have outer : ∀ (m : Nat) (acc : Array UInt32),
      (Nat.fold m (init := acc) fun r _ out =>
        Nat.fold width (init := out) fun c _ out => out.push (f c r)).size = acc.size + m * width := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [Nat.fold_succ, inner, ih, Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  rw [outer height]
  simp [Nat.mul_comm]

/-! ## Main theorem -/

/-- spec 066 FR17: undoing any WebP lossless transform applied by `Choice.apply` gives back the original image. -/
theorem Transform.undo_apply {c : Choice} {width height w : Nat} {image out : Array UInt32} {t : Transform}
    (size : image.size = width * height) (h : c.apply width height image = some (t, w, out)) :
    t.undo width height out = image := by
  cases c with
  | subtractGreen =>
    simp only [Choice.apply, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [Transform.undo, Array.map_map]
    have hcomp : addGreenToBlueAndRed ∘ Images.Webp.subtractGreen = id := by
      funext p
      exact addGreenToBlueAndRed_subtractGreen p
    rw [hcomp, Array.map_id]
  | color size_bits elements =>
    simp only [Choice.apply] at h
    split at h
    · cases h
    · rename_i hne
      have hesz : elements.size = divRoundUp width (1 <<< size_bits) * divRoundUp height (1 <<< size_bits) := by
        simpa using hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [Transform.undo]
      apply nat_fold_modify_invariant size (by simpa [Array.size_mapIdx] using size)
      intro cur x y hx hy _ _ hge
      have hidx : y * width + x < width * height := mul_add_lt_mul hx hy
      have ⟨hdiv, hmod⟩ := div_mod_of_mul_add hx (y := y)
      have hblk : blockOf size_bits (divRoundUp width (1 <<< size_bits)) x y < elements.size := by
        rw [hesz]; exact blockOf_lt hx hy
      have hcur : cur[y * width + x]! = (image.mapIdx fun i pixel =>
          colorTransform elements[blockOf size_bits (divRoundUp width (1 <<< size_bits)) (i % width) (i / width)]! pixel)[y * width + x]! :=
        hge _ (Nat.le_refl _) hidx
      rw [hcur]
      rw [getElem!_eq_getElem (image.mapIdx fun i pixel =>
          colorTransform elements[blockOf size_bits (divRoundUp width (1 <<< size_bits)) (i % width) (i / width)]! pixel)
        (y * width + x) (by rw [Array.size_mapIdx, size]; exact hidx)]
      rw [Array.getElem_mapIdx]
      rw [hmod, hdiv]
      rw [getElem!_eq_getElem (elements.map (·.pixel)) _ (by rw [Array.size_map]; exact hblk)]
      rw [Array.getElem_map]
      rw [colorTransformElement_of_pixel]
      rw [getElem!_eq_getElem elements _ hblk]
      rw [inverseTransform_colorTransform]
      rw [getElem!_eq_getElem image _ (size.symm ▸ hidx)]
  | predictor size_bits modesOpt =>
    simp only [Choice.apply] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [Transform.undo]
      apply nat_fold_modify_invariant size (by simpa [Array.size_mapIdx] using size)
      intro cur x y hx hy _ hlt hge
      have hidx : y * width + x < width * height := mul_add_lt_mul hx hy
      have ⟨hdiv, hmod⟩ := div_mod_of_mul_add hx (y := y)
      have hcur : cur[y * width + x]! = (image.mapIdx fun i pixel =>
          residualOf pixel (predictedAt image width (i % width) (i / width)
            ((modesOpt.getD ((Array.range (divRoundUp width (1 <<< size_bits) * divRoundUp height (1 <<< size_bits))).map _)).map
              (fun mode => argb 255 0 mode.toUInt8 0))[blockOf size_bits (divRoundUp width (1 <<< size_bits)) (i % width) (i / width)]!))[y * width + x]! :=
        hge _ (Nat.le_refl _) hidx
      rw [hcur]
      rw [getElem!_eq_getElem _ _ (by simpa [Array.size_mapIdx] using size.symm ▸ hidx)]
      rw [Array.getElem_mapIdx]
      rw [hmod, hdiv]
      rw [predictedAt_congr hx hlt]
      rw [predictorTransformOutput_residualOf]
      rw [getElem!_eq_getElem image _ (size.symm ▸ hidx)]
  | colorIndexing =>
    simp only [Choice.apply, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨table, htbl, rfl, rfl, rfl⟩
    have ⟨htsz, hnd, hall⟩ := colorsOf_spec htbl
    let width_bits := widthBits table.size
    let bits := 8 >>> width_bits
    let narrow := divRoundUp width (1 <<< width_bits)
    let places : Std.HashMap UInt32 Nat := table.zipIdx.foldl (fun places (own, i) => places.insert own i) {}
    have ⟨hprod, hpow⟩ := widthBits_props htsz
    have hshift_eq : 1 <<< width_bits = 2 ^ width_bits := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    simp only [Transform.undo]
    apply Array.ext
    · rw [fold_build_size, size]
    · intro i hi1 hi2
      have hidx_lt : i < width * height := by rw [← size]; exact hi2
      have hw : 0 < width := by
        by_cases h0 : width = 0
        · subst h0; simp at hidx_lt
        · omega
      let y := i / width
      let x := i % width
      have hx : x < width := Nat.mod_lt i hw
      have hy : y < height := (Nat.div_lt_iff_lt_mul hw).2 (by rwa [Nat.mul_comm])
      have hi_eq : y * width + x = i := by
        have := Nat.div_add_mod i width
        rw [Nat.mul_comm] at this
        exact this
      have hget_lhs := fold_build_getElem! (width := width) (height := height)
        (f := fun x y =>
          let green := (GREEN (Nat.fold height (init := Array.emptyWithCapacity (narrow * height)) (fun y _ out =>
            Nat.fold narrow (init := out) fun x _ out =>
              let green := (List.range (1 <<< width_bits)).foldl (init := 0) fun green k =>
                let at_ := (x <<< width_bits) + k
                if at_ < width then green + (places[image[y * width + at_]!]?.getD 0) * 2 ^ (k * bits) else green
              out.push (argb 255 0 green.toUInt8 0)))[y * narrow + (x >>> width_bits)]!).toNat
          table.getD ((green >>> ((x % 2 ^ width_bits) * bits)) % 2 ^ bits) 0) hx hy
      rw [← getElem!_eq_getElem _ _ hi1]
      rw [hi_eq] at hget_lhs
      rw [hget_lhs]
      -- Now evaluate the bundled pixel at `(bx, y)` where `bx = x >>> width_bits`
      let bx := x >>> width_bits
      let r := x % 2 ^ width_bits
      have hbx_lt : bx < narrow := by
        change x >>> width_bits < divRoundUp width (1 <<< width_bits)
        rw [Nat.shiftRight_eq_div_pow, hshift_eq]
        exact div_lt_divRoundUp hx (Nat.two_pow_pos width_bits)
      have hr_lt : r < 1 <<< width_bits := by
        rw [hshift_eq]
        exact Nat.mod_lt x (Nat.two_pow_pos width_bits)
      have hbundled := fold_build_getElem! (width := narrow) (height := height)
        (f := fun bx y =>
          let green := (List.range (1 <<< width_bits)).foldl (init := 0) fun green k =>
            let at_ := (bx <<< width_bits) + k
            if at_ < width then green + (places[image[y * width + at_]!]?.getD 0) * 2 ^ (k * bits) else green
          argb 255 0 green.toUInt8 0) hbx_lt hy
      dsimp only
      rw [hbundled, GREEN_argb]
      -- Rewrite the green fold as `packDigits`
      let d : Nat → Nat := fun k =>
        let at_ := (bx <<< width_bits) + k
        if at_ < width then places[image[y * width + at_]!]?.getD 0 else 0
      have hgreen_eq : (List.range (1 <<< width_bits)).foldl (init := 0) (fun green k =>
          let at_ := (bx <<< width_bits) + k
          if at_ < width then green + (places[image[y * width + at_]!]?.getD 0) * 2 ^ (k * bits) else green)
          = packDigits bits d (1 <<< width_bits) := by
        unfold packDigits
        congr 1
        funext green k
        simp only [d]
        split <;> simp
      rw [hgreen_eq]
      have hd_bound : ∀ k < 1 <<< width_bits, d k < 2 ^ bits := by
        intro k _
        simp only [d]
        split
        · rename_i hat
          have hp_lt : y * width + ((bx <<< width_bits) + k) < image.size := by
            rw [size]; exact mul_add_lt_mul hat hy
          have hmem : image[y * width + ((bx <<< width_bits) + k)]! ∈ table := by
            rw [getElem!_eq_getElem image _ hp_lt]
            exact hall _ (Array.getElem_mem hp_lt)
          rcases Array.mem_iff_getElem.1 hmem with ⟨j, hj, hjeq⟩
          rw [← hjeq, places_getElem? hnd hj]
          simp only [Option.getD_some]
          exact Nat.lt_of_lt_of_le hj hpow
        · exact Nat.two_pow_pos bits
      have hgreen_lt_256 : packDigits bits d (1 <<< width_bits) < 256 := by
        have hlt := packDigits_lt hd_bound
        rw [hprod] at hlt
        exact hlt
      have htoNat : (packDigits bits d (1 <<< width_bits)).toUInt8.toNat = packDigits bits d (1 <<< width_bits) := by
        simp [Nat.mod_eq_of_lt hgreen_lt_256]
      rw [htoNat, Nat.shiftRight_eq_div_pow, packDigits_extract hd_bound r hr_lt]
      -- Show `d r` is the index of `image[i]` in `table`
      have hbr : (bx <<< width_bits) + r = x := by
        simp only [bx, r, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        have := Nat.div_add_mod x (2 ^ width_bits)
        rw [Nat.mul_comm] at this
        exact this
      have hdr : d r = places[image[i]!]?.getD 0 := by
        simp only [d, hbr, hx, ↓reduceIte, hi_eq]
      rw [hdr]
      have hmem_i : image[i]! ∈ table := by
        rw [getElem!_eq_getElem image _ hi2]
        exact hall _ (Array.getElem_mem hi2)
      rcases Array.mem_iff_getElem.1 hmem_i with ⟨j, hj, hjeq⟩
      rw [← hjeq, places_getElem? hnd hj]
      simp only [Option.getD_some, Array.getD, hj, ↓reduceDIte]
      change table[j] = image[i]
      rw [hjeq, getElem!_eq_getElem image _ hi2]

end Images.Webp
