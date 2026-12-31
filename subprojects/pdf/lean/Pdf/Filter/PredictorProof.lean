import Images.Png.Filters
import Pdf.Filter.Encode
import Pdf.Filter.Predictor

/-!
# Proofs for PDF Predictors (ISO 32000-2, Clause 7.4.4.4; spec 070 FR5, FR22)

Machine-checked properties over `Pdf.Filter.Predictor` (and its PNG filter primitives in
`Images.Gen.Png.Filters` and reference encoders in `Pdf.Filter.Encode`):

1. **Paeth predictor and PNG byte filters**: unconditional symmetry in `a` and `b` (including
   tie-breaking), special-case identities (`a 0 0`, `0 b 0`, `0 0 c`, `a a a`, `a b a`, `a b b`,
   `a a c`), midpoint and strict-closeness selection of `c`, `FilterType.of?` bounds,
   bijectivity/injectivity of `FilterType.recon` and `FilterType.filt`, neighbor symmetry for
   Average and Paeth, and zero-neighbor identity.
2. **Layout invariants**: sample positivity, row-bit bounds, row-zero characterization,
   positivity, `sample ≤ row`, and exact byte-aligned row width.
3. **`back` and `pngRow` invariants**: out-of-bounds zero padding, exact output length, prefix
   preservation, raw identity for `FilterType.none`, and zero-border first-byte identity.
4. **`png` invariants and PNG encoder invertibility**: prefix preservation, output size bounds
   (`output.size ≤ out.size ≤ output.size + (data.size - pos)`, strict on non-empty input), exact
   fault kind (`.data`) and bad-header localization, `pngRow` inverting `Encode.pngRow` for all
   five PNG filter types, and full multi-row `png` inverting `Encode.png`.
5. **`component`, `tiffRow`, and `tiff` invariants**: bit-width range bound, exact output-size
   formula for all allowed bit depths `{1, 2, 4, 8, 16}`, byte-aligned row-width preservation,
   prefix preservation, and end-to-end invertibility for 8-bit TIFF (`Encode.tiff`).
6. **Top-level `Predictor.undo` invariants**: identity for predictor `1`, invalid-parameter error
   characterization, equivalence of all PNG predictor numbers `≥ 10`, totality of TIFF predictor `2`
   on valid layouts, empty-input identity, exact fault kind (`.data`), size preservation and strict
   output-size bounds across all predictors (note: `Predictor.undo` itself takes no `Limits`
   argument; stream-level `Limits.data` enforcement lives in the filter wrappers in
   `Pdf.Filter.Decode`), and end-to-end invertibility for PNG predictors `≥ 10` and 8-bit
   TIFF predictor `2`.
-/

namespace Pdf.Filter.Predictor

open Images.Gen.Png (FilterType paethPredictor)

/-! ## Private `ByteArray` helpers -/

private theorem ba_getElem!_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i hi, getElem!_pos a i h, ByteArray.getElem_append_left h]

private theorem ba_getElem!_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) :
    (a ++ b)[i]! = b[i - a.size]! := by
  by_cases hb : i - a.size < b.size
  · have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [getElem!_pos (a ++ b) i hi, getElem!_pos b (i - a.size) hb, ByteArray.getElem_append_right h]
  · have hi : ¬(i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    rw [getElem!_neg (a ++ b) i hi, getElem!_neg b (i - a.size) hb]

private theorem ba_getElem!_push_lt {a : ByteArray} {x : UInt8} {i : Nat} (h : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  have hi : i < (a.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (a.push x) i hi, getElem!_pos a i h]
  exact Array.getElem_push_lt h

private theorem ba_getElem!_push_eq {a : ByteArray} {x : UInt8} :
    (a.push x)[a.size]! = x := by
  have hi : a.size < (a.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (a.push x) a.size hi]
  exact Array.getElem_push_eq

private theorem ba_ext_getElem! {a b : ByteArray} (hsize : a.size = b.size)
    (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsize
  · intro i hi₁ hi₂
    have hlt : i < a.size := hi₁
    have := hget i hlt
    rw [getElem!_pos a i hlt, getElem!_pos b i (hsize ▸ hlt)] at this
    exact this

private theorem ba_push_eq_append (a : ByteArray) (x : UInt8) :
    a.push x = a ++ ⟨#[x]⟩ := by
  apply ByteArray.ext
  rw [ByteArray.data_push, ByteArray.data_append]
  exact Array.push_eq_append ..

/-! ## 1. `paethPredictor` and `FilterType` (ISO 32000-2 Clause 7.4.4.4; PNG 3 §9.2–9.4) -/

/-- spec 070 FR5, FR22: `paethPredictor` is unconditionally symmetric in its left (`a`) and
above (`b`) arguments, even under tie-breaking: whenever `|b - c| = |a - c|` and `a ≠ b`, the
prediction equals `c` (so `pc = 0 < pa = pb`) and both orderings select `c`. -/
theorem paethPredictor_comm (a b c : UInt8) :
    paethPredictor a b c = paethPredictor b a c := by
  dsimp only [paethPredictor]
  by_cases hab : a = b
  · subst hab; rfl
  · have hne : a.toNat ≠ b.toNat := fun h => hab (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hpc : (b.toNat + a.toNat - c.toNat : Int) = a.toNat + b.toNat - c.toNat := by omega
    rw [hpc]
    have h1 : (a.toNat + b.toNat - c.toNat : Int) - a.toNat = (b.toNat : Int) - c.toNat := by omega
    have h2 : (a.toNat + b.toNat - c.toNat : Int) - b.toNat = (a.toNat : Int) - c.toNat := by omega
    have h3 : (a.toNat + b.toNat - c.toNat : Int) - c.toNat = (a.toNat : Int) + b.toNat - 2 * c.toNat := by omega
    rw [h1, h2, h3]
    simp only [Int.ofNat_le]
    let pa := ((b.toNat : Int) - c.toNat).natAbs
    let pb := ((a.toNat : Int) - c.toNat).natAbs
    let pc := ((a.toNat : Int) + b.toNat - 2 * c.toNat).natAbs
    have htie : pa = pb → pc < pa := by
      dsimp only [pa, pb, pc]; omega
    by_cases h1le : pa ≤ pb ∧ pa ≤ pc
    · have hlt : pa < pb := by
        by_cases heq : pa = pb
        · have := htie heq; omega
        · omega
      have h2not : ¬(pb ≤ pa ∧ pb ≤ pc) := by omega
      change (if pa ≤ pb ∧ pa ≤ pc then a else if pb ≤ pc then b else c) =
             (if pb ≤ pa ∧ pb ≤ pc then b else if pa ≤ pc then a else c)
      rw [ite_eq_left h1le, ite_eq_right h2not, ite_eq_left h1le.2]
    · by_cases h2le : pb ≤ pa ∧ pb ≤ pc
      · have hlt : pb < pa := by
          by_cases heq : pa = pb
          · have := htie heq; omega
          · omega
        change (if pa ≤ pb ∧ pa ≤ pc then a else if pb ≤ pc then b else c) =
               (if pb ≤ pa ∧ pb ≤ pc then b else if pa ≤ pc then a else c)
        rw [ite_eq_right h1le, ite_eq_left h2le, ite_eq_left h2le.2]
      · have hnot1 : ¬(pb ≤ pc) := by
          intro hle
          by_cases hba : pb ≤ pa
          · exact h2le ⟨hba, hle⟩
          · exact h1le ⟨by omega, by omega⟩
        have hnot2 : ¬(pa ≤ pc) := by
          intro hle
          by_cases hab' : pa ≤ pb
          · exact h1le ⟨hab', hle⟩
          · exact h2le ⟨by omega, by omega⟩
        change (if pa ≤ pb ∧ pa ≤ pc then a else if pb ≤ pc then b else c) =
               (if pb ≤ pa ∧ pb ≤ pc then b else if pa ≤ pc then a else c)
        rw [ite_eq_right h1le, ite_eq_right h2le, ite_eq_right hnot1, ite_eq_right hnot2]

/-- spec 070 FR5: `paethPredictor a 0 0 = a`. -/
theorem paethPredictor_zero_zero_right (a : UInt8) : paethPredictor a 0 0 = a := by
  dsimp only [paethPredictor]
  split
  · rfl
  · omega

/-- spec 070 FR5: `paethPredictor 0 b 0 = b`. -/
theorem paethPredictor_zero_zero_left (b : UInt8) : paethPredictor 0 b 0 = b := by
  rw [paethPredictor_comm, paethPredictor_zero_zero_right]

/-- spec 070 FR5: `paethPredictor 0 0 c = 0`. -/
theorem paethPredictor_zero_left_right (c : UInt8) : paethPredictor 0 0 c = 0 := by
  dsimp only [paethPredictor]
  split
  · rfl
  · omega

/-- spec 070 FR5: `paethPredictor a a a = a`. -/
theorem paethPredictor_diag (a : UInt8) : paethPredictor a a a = a := by
  dsimp only [paethPredictor]
  split
  · rfl
  · omega

/-- spec 070 FR5: when the left and upper-left neighbors coincide, `paethPredictor` returns `b`. -/
theorem paethPredictor_eq_left_top (a b : UInt8) : paethPredictor a b a = b := by
  dsimp only [paethPredictor]
  split
  · by_cases hab : a = b
    · exact hab
    · have hne : a.toNat ≠ b.toNat := fun h => hab (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
  · split
    · rfl
    · omega

/-- spec 070 FR5: when the above and upper-left neighbors coincide, `paethPredictor` returns `a`. -/
theorem paethPredictor_eq_top_left (a b : UInt8) : paethPredictor a b b = a := by
  rw [paethPredictor_comm, paethPredictor_eq_left_top]

/-- spec 070 FR5: when the left and above neighbors coincide, `paethPredictor` returns `a`. -/
theorem paethPredictor_eq_left_right (a c : UInt8) : paethPredictor a a c = a := by
  dsimp only [paethPredictor]
  split
  · rfl
  · omega

/-- spec 070 FR5, FR22: when `c` is the exact midpoint of `a` and `b`, `p = c` so `paethPredictor`
always chooses `c`. -/
theorem paethPredictor_midpoint (a b c : UInt8) (h : a.toNat + b.toNat = 2 * c.toNat) :
    paethPredictor a b c = c := by
  dsimp only [paethPredictor]
  split
  · have : a.toNat = c.toNat := by omega
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
  · split
    · have : b.toNat = c.toNat := by omega
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · rfl

/-- spec 070 FR5, FR22: when `c` is strictly closer to `p = a + b - c` than both `a` and `b`,
`paethPredictor` returns `c`. -/
theorem paethPredictor_selects_c_of_strict (a b c : UInt8)
    (ha : ((a.toNat + b.toNat - c.toNat : Int) - c.toNat).natAbs <
          ((a.toNat + b.toNat - c.toNat : Int) - a.toNat).natAbs)
    (hb : ((a.toNat + b.toNat - c.toNat : Int) - c.toNat).natAbs <
          ((a.toNat + b.toNat - c.toNat : Int) - b.toNat).natAbs) :
    paethPredictor a b c = c := by
  dsimp only [paethPredictor]
  split
  · omega
  · split
    · omega
    · rfl

/-- spec 070 FR5, FR22: `paethPredictor` always lies within the range of its three neighbor bytes. -/
theorem paethPredictor_bounds (a b c : UInt8) :
    min a.toNat (min b.toNat c.toNat) ≤ (paethPredictor a b c).toNat ∧
    (paethPredictor a b c).toNat ≤ max a.toNat (max b.toNat c.toNat) := by
  have ⟨hmem, _⟩ := Images.Gen.Png.paethPredictor_closest a b c
  rcases hmem with h | h | h <;> rw [h] <;> omega

/-- spec 070 FR5: every `FilterType` has filter code `< 5`. -/
theorem filterType_number_lt_five (t : FilterType) : t.number < 5 := by
  cases t <;> decide

/-- spec 070 FR5: `FilterType.of?` round-trips `FilterType.number`. -/
theorem filterType_of?_number (t : FilterType) : FilterType.of? t.number = some t := by
  cases t <;> rfl

/-- spec 070 FR5: codes `≥ 5` are rejected by `FilterType.of?`. -/
theorem filterType_of?_none_of_ge_five {n : Nat} (h : 5 ≤ n) : FilterType.of? n = none := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 5 => rfl

/-- spec 070 FR5: `FilterType.of? n = none ↔ 5 ≤ n`. -/
theorem filterType_of?_none_iff (n : Nat) : FilterType.of? n = none ↔ 5 ≤ n := by
  constructor
  · intro h
    match n with
    | 0 | 1 | 2 | 3 | 4 => simp [FilterType.of?] at h
    | _ + 5 => omega
  · exact filterType_of?_none_of_ge_five

/-- spec 070 FR5, FR22: for fixed neighbor bytes `(a, b, c)`, `recon` and `filt` are mutual
inverse bijections on `UInt8`. -/
theorem filterType_recon_eq_iff (t : FilterType) (x y a b c : UInt8) :
    t.recon y a b c = x ↔ y = t.filt x a b c := by
  constructor
  · intro h
    rw [← h, FilterType.filt_recon]
  · intro h
    rw [h, FilterType.recon_filt]

/-- spec 070 FR5: for fixed neighbor bytes `(a, b, c)`, `FilterType.recon` is injective. -/
theorem filterType_recon_injective (t : FilterType) (a b c : UInt8) {y₁ y₂ : UInt8}
    (h : t.recon y₁ a b c = t.recon y₂ a b c) : y₁ = y₂ := by
  have := congrArg (fun z => t.filt z a b c) h
  simpa [FilterType.filt_recon] using this

/-- spec 070 FR5: for fixed neighbor bytes `(a, b, c)`, `FilterType.filt` is injective. -/
theorem filterType_filt_injective (t : FilterType) (a b c : UInt8) {x₁ x₂ : UInt8}
    (h : t.filt x₁ a b c = t.filt x₂ a b c) : x₁ = x₂ := by
  have := congrArg (fun z => t.recon z a b c) h
  simpa [FilterType.recon_filt] using this

/-- spec 070 FR5: the Average filter is symmetric in `a` and `b`. -/
theorem filterType_recon_average_comm (x a b c : UInt8) :
    FilterType.recon .average x a b c = FilterType.recon .average x b a c := by
  simp [FilterType.recon, Nat.add_comm]

/-- spec 070 FR5: the Paeth filter is symmetric in `a` and `b`. -/
theorem filterType_recon_paeth_comm (x a b c : UInt8) :
    FilterType.recon .paeth x a b c = FilterType.recon .paeth x b a c := by
  simp [FilterType.recon, paethPredictor_comm]

/-- spec 070 FR5: when all neighbor bytes are `0`, every PNG filter leaves the byte unchanged. -/
theorem filterType_recon_zero_neighbors (t : FilterType) (x : UInt8) :
    t.recon x 0 0 0 = x := by
  cases t <;> simp [FilterType.recon, paethPredictor_zero_left_right]

/-- spec 070 FR5: when all neighbor bytes are `0`, every PNG filter encoder leaves the byte unchanged. -/
theorem filterType_filt_zero_neighbors (t : FilterType) (x : UInt8) :
    t.filt x 0 0 0 = x := by
  cases t <;> simp [FilterType.filt, paethPredictor_zero_left_right]

/-! ## 2. `Layout` invariants -/

/-- spec 070 FR5: a sample always occupies at least one byte. -/
theorem Layout.sample_pos (layout : Layout) : 1 ≤ layout.sample := by
  unfold Layout.sample
  omega

/-- spec 070 FR5: a row holds at least as many bits as `columns * colors * bitsPerComponent`. -/
theorem Layout.row_bits_ge (layout : Layout) :
    layout.columns * layout.colors * layout.bitsPerComponent ≤ 8 * layout.row := by
  unfold Layout.row
  omega

/-- spec 070 FR5: a row uses at most 7 padding bits. -/
theorem Layout.row_bits_tight (layout : Layout) :
    8 * layout.row ≤ layout.columns * layout.colors * layout.bitsPerComponent + 7 := by
  unfold Layout.row
  omega

/-- spec 070 FR5: a layout has zero-byte rows iff at least one dimension is zero. -/
theorem Layout.row_eq_zero_iff (layout : Layout) :
    layout.row = 0 ↔ layout.columns = 0 ∨ layout.colors = 0 ∨ layout.bitsPerComponent = 0 := by
  unfold Layout.row
  constructor
  · intro h
    have hmul : layout.columns * layout.colors * layout.bitsPerComponent = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with h1 | hb
    · rcases Nat.mul_eq_zero.mp h1 with hcol | hclr
      · exact .inl hcol
      · exact .inr (.inl hclr)
    · exact .inr (.inr hb)
  · rintro (h | h | h) <;> simp [h]

/-- spec 070 FR5: when all layout dimensions are positive, row width is positive. -/
theorem Layout.row_pos {layout : Layout} (hcol : 0 < layout.columns)
    (hclr : 0 < layout.colors) (hb : 0 < layout.bitsPerComponent) : 0 < layout.row := by
  have hne : layout.row ≠ 0 := by
    rw [ne_eq, Layout.row_eq_zero_iff]
    omega
  omega

/-- spec 070 FR5: when `columns > 0` and `row > 0`, a single sample fits inside one row. -/
theorem Layout.sample_le_row {layout : Layout} (hcol : 0 < layout.columns) (hrow : 0 < layout.row) :
    layout.sample ≤ layout.row := by
  unfold Layout.sample Layout.row at *
  have h1 : layout.colors * layout.bitsPerComponent ≤
      layout.columns * layout.colors * layout.bitsPerComponent := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hcol
  omega

/-- spec 070 FR5: for byte-aligned samples (`8 ∣ colors * bitsPerComponent`, positive),
row width is exactly `columns * sample`. -/
theorem Layout.row_eq_mul_sample_of_aligned {layout : Layout}
    (hpos : 0 < layout.colors * layout.bitsPerComponent)
    (hdvd : 8 ∣ layout.colors * layout.bitsPerComponent) :
    layout.row = layout.columns * layout.sample := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp [hk] at hpos
    · exact h
  have hsample : layout.sample = k := by
    unfold Layout.sample
    rw [hk]
    omega
  rw [hsample]
  unfold Layout.row
  rw [Nat.mul_assoc, hk, show layout.columns * (8 * k) = 8 * (layout.columns * k) by
    rw [← Nat.mul_assoc, Nat.mul_comm layout.columns 8, Nat.mul_assoc]]
  omega

/-! ## 3. `back` and `pngRow` invariants -/

/-- spec 070 FR5: bytes outside the decoded buffer read as `0`. -/
theorem back_of_gt {output : ByteArray} {distance : Nat} (h : output.size < distance) :
    back output distance = 0 := by
  unfold back
  simp [Nat.not_le_of_gt h]

/-- spec 070 FR5: in-bounds `back` reads `output[output.size - distance]!`. -/
theorem back_of_le {output : ByteArray} {distance : Nat} (h : distance ≤ output.size) :
    back output distance = output[output.size - distance]! := by
  unfold back
  simp [h]

/-- spec 070 FR5: `back` on an empty buffer at any positive distance returns `0`. -/
theorem back_empty_of_pos {distance : Nat} (h : 0 < distance) :
    back .empty distance = 0 :=
  back_of_gt (by simpa using h)

/-- spec 070 FR5: `pngRow` appends exactly `count` bytes. -/
theorem pngRow_size (layout : Layout) (type : FilterType) (data : ByteArray)
    (count at' pos : Nat) (output : ByteArray) :
    (pngRow layout type data count at' pos output).size = output.size + count := by
  induction count generalizing at' pos output with
  | zero => simp [pngRow]
  | succ n ih =>
    simp only [pngRow]
    rw [ih, ByteArray.size_push]
    omega

/-- spec 070 FR5: `pngRow` never mutates bytes already present in `output`. -/
theorem pngRow_prefix (layout : Layout) (type : FilterType) (data : ByteArray)
    (count at' pos : Nat) (output : ByteArray) {i : Nat} (hi : i < output.size) :
    (pngRow layout type data count at' pos output)[i]! = output[i]! := by
  induction count generalizing at' pos output with
  | zero => simp [pngRow]
  | succ n ih =>
    simp only [pngRow]
    have hi' : i < (output.push (type.recon data[pos]!
        (if layout.sample ≤ at' then back output layout.sample else 0)
        (back output layout.row)
        (if layout.sample ≤ at' then back output (layout.row + layout.sample) else 0))).size := by
      rw [ByteArray.size_push]; omega
    rw [ih _ _ _ hi', ba_getElem!_push_lt hi]

/-- spec 070 FR5: filter type `none` copies `count` raw bytes unchanged. -/
theorem pngRow_none_getElem! (layout : Layout) (data : ByteArray)
    (count at' pos : Nat) (output : ByteArray) {j : Nat} (hj : j < count) :
    (pngRow layout .none data count at' pos output)[output.size + j]! = data[pos + j]! := by
  induction count generalizing at' pos output j with
  | zero => omega
  | succ n ih =>
    simp only [pngRow, FilterType.recon]
    cases j with
    | zero =>
      have hlt : output.size < (output.push data[pos]!).size := by rw [ByteArray.size_push]; omega
      simp only [Nat.add_zero]
      rw [pngRow_prefix _ _ _ _ _ _ _ hlt, ba_getElem!_push_eq]
    | succ j' =>
      have hj' : j' < n := by omega
      have hidx : output.size + (j' + 1) = (output.push data[pos]!).size + j' := by
        rw [ByteArray.size_push]; omega
      rw [hidx, ih (at' + 1) (pos + 1) (output.push data[pos]!) hj']
      congr 1; omega

/-- spec 070 FR5: filter type `none` equals appending the slice `data.extract pos (pos + count)`. -/
theorem pngRow_none_eq_append (layout : Layout) (data : ByteArray)
    (count at' pos : Nat) (output : ByteArray) (hbound : pos + count ≤ data.size) :
    pngRow layout .none data count at' pos output = output ++ data.extract pos (pos + count) := by
  have hextract_size : (data.extract pos (pos + count)).size = count := by
    rw [ByteArray.size_extract]; omega
  apply ba_ext_getElem!
  · rw [pngRow_size, ByteArray.size_append, hextract_size]
  · intro i hi
    rw [pngRow_size] at hi
    by_cases hlt : i < output.size
    · rw [pngRow_prefix _ _ _ _ _ _ _ hlt, ba_getElem!_append_left hlt]
    · have hle : output.size ≤ i := Nat.le_of_not_lt hlt
      have hj : i - output.size < count := by omega
      have h1 : i = output.size + (i - output.size) := by omega
      have hlhs : (pngRow layout .none data count at' pos output)[i]! =
          data[pos + (i - output.size)]! := by
        calc (pngRow layout .none data count at' pos output)[i]!
            = (pngRow layout .none data count at' pos output)[output.size + (i - output.size)]! := by
              congr 1
          _ = data[pos + (i - output.size)]! := pngRow_none_getElem! layout data count at' pos output hj
      rw [hlhs, ba_getElem!_append_right hle]
      have hpos_j : pos + (i - output.size) < data.size := by omega
      have hslice : i - output.size < (data.extract pos (pos + count)).size := by
        rw [hextract_size]; exact hj
      rw [getElem!_pos (data.extract pos (pos + count)) (i - output.size) hslice,
          getElem!_pos data (pos + (i - output.size)) hpos_j, ByteArray.getElem_extract]

/-- spec 070 FR5: the very first byte of row 0 (where `at' = 0` and `output.size < layout.row`)
is reconstructed identically for every PNG filter type. -/
theorem pngRow_first_row_first_byte (layout : Layout) (type : FilterType) (data : ByteArray)
    (count pos : Nat) (output : ByteArray) (hrow : output.size < layout.row) :
    (pngRow layout type data (count + 1) 0 pos output)[output.size]! = data[pos]! := by
  simp only [pngRow]
  have hnot : ¬(layout.sample ≤ 0) := by
    have := layout.sample_pos
    omega
  have hb : back output layout.row = 0 := back_of_gt hrow
  have hrecon : type.recon data[pos]! (if layout.sample ≤ 0 then back output layout.sample else 0)
      (back output layout.row) (if layout.sample ≤ 0 then back output (layout.row + layout.sample) else 0) =
      data[pos]! := by
    simp only [hnot, ↓reduceIte, hb, filterType_recon_zero_neighbors]
  rw [hrecon]
  have hlt : output.size < (output.push data[pos]!).size := by rw [ByteArray.size_push]; omega
  rw [pngRow_prefix _ _ _ _ _ _ _ hlt, ba_getElem!_push_eq]

/-! ## 4. `png` invariants and PNG encoder invertibility -/

/-- spec 070 FR5: `png` never mutates bytes already in `output`. -/
theorem png_prefix (layout : Layout) (data : ByteArray) (fuel pos : Nat)
    (output out : ByteArray) (h : png layout data fuel pos output = .ok out)
    {i : Nat} (hi : i < output.size) : out[i]! = output[i]! := by
  induction fuel generalizing pos output with
  | zero =>
    simp [png] at h
    subst h; rfl
  | succ f ih =>
    simp only [png] at h
    split at h
    · split at h
      · next type _ =>
        have hi' : i < (pngRow layout type data (min layout.row (data.size - (pos + 1))) 0 (pos + 1) output).size := by
          rw [pngRow_size]; omega
        rw [ih _ _ h hi', pngRow_prefix _ _ _ _ _ _ _ hi]
      · cases h
    · simp at h
      subst h; rfl

/-- spec 070 FR5, FR22: `png` never expands output past the remaining input bytes:
`output.size ≤ out.size ≤ output.size + (data.size - pos)`. -/
theorem png_size_bounds (layout : Layout) (data : ByteArray) (fuel pos : Nat)
    (output out : ByteArray) (h : png layout data fuel pos output = .ok out) :
    output.size ≤ out.size ∧ out.size ≤ output.size + (data.size - pos) := by
  induction fuel generalizing pos output with
  | zero =>
    simp [png] at h
    subst h; omega
  | succ f ih =>
    simp only [png] at h
    split at h
    · next hpos =>
      split at h
      · have ⟨hlo, hhi⟩ := ih _ _ h
        rw [pngRow_size] at hlo hhi
        omega
      · cases h
    · simp at h
      subst h; omega

/-- spec 070 FR5, FR22: on non-empty remaining input, `png` strictly shrinks the output size
relative to `output.size + (data.size - pos)` because each row strips its filter-type byte. -/
theorem png_size_lt_of_pos_lt (layout : Layout) (data : ByteArray) (fuel pos : Nat)
    (output out : ByteArray) (hpos : pos < data.size)
    (h : png layout data (fuel + 1) pos output = .ok out) :
    out.size < output.size + (data.size - pos) := by
  simp only [png, hpos, ↓reduceIte] at h
  split at h
  · have ⟨_, hhi⟩ := png_size_bounds layout data fuel _ _ out h
    rw [pngRow_size] at hhi
    omega
  · cases h

/-- spec 070 FR5: any error from `png` has wrong-kind `.data` and points to an in-bounds byte
whose value is not a valid PNG filter type (`≥ 5`). -/
theorem png_error_info (layout : Layout) (data : ByteArray) (fuel pos : Nat)
    (output : ByteArray) (f : Fault) (h : png layout data fuel pos output = .error f) :
    f.wrong = .data ∧ pos ≤ f.place ∧ f.place < data.size ∧ 5 ≤ data[f.place]!.toNat := by
  induction fuel generalizing pos output with
  | zero => simp [png] at h
  | succ fn ih =>
    simp only [png] at h
    split at h
    · next hpos =>
      split at h
      · have ⟨hw, hlo, hhi, hval⟩ := ih _ _ h
        exact ⟨hw, by omega, hhi, hval⟩
      · next hnone =>
        simp only [Except.error.injEq] at h
        subst h
        exact ⟨rfl, Nat.le_refl _, hpos, (filterType_of?_none_iff _).mp hnone⟩
    · simp at h

/-- spec 070 FR5: an invalid PNG filter byte (`≥ 5`) at `pos` immediately triggers `.error ⟨pos, .data⟩`. -/
theorem png_error_of_bad_filter (layout : Layout) (data : ByteArray) (fuel pos : Nat)
    (output : ByteArray) (hpos : pos < data.size) (hbad : 5 ≤ data[pos]!.toNat) :
    png layout data (fuel + 1) pos output = .error ⟨pos, .data⟩ := by
  simp only [png, hpos, ↓reduceIte, filterType_of?_none_of_ge_five hbad]

/-- `pngRow` only reads bytes at positions `pos, pos + 1, ..., pos + count - 1`. -/
private theorem pngRow_congr_data (layout : Layout) (type : FilterType) (d₁ d₂ : ByteArray)
    (count at' pos : Nat) (output : ByteArray)
    (h : ∀ j, j < count → d₁[pos + j]! = d₂[pos + j]!) :
    pngRow layout type d₁ count at' pos output = pngRow layout type d₂ count at' pos output := by
  induction count generalizing at' pos output with
  | zero => rfl
  | succ n ih =>
    simp only [pngRow]
    have h0 : d₁[pos]! = d₂[pos]! := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0]
    exact ih (at' + 1) (pos + 1) _ (fun j hj => by
      have := h (j + 1) (by omega)
      have heq : pos + 1 + j = pos + (j + 1) := by omega
      rwa [heq])

/-- `Encode.pngRow` has exact size `layout.row`. -/
private theorem encode_pngRow_size (layout : Layout) (type : FilterType) (data : ByteArray) (row : Nat) :
    (Encode.pngRow layout type data row).size = layout.row := by
  unfold Encode.pngRow
  suffices ∀ (xs : List Nat) (acc : ByteArray),
      (xs.foldl (fun output i =>
        let place := row * layout.row + i
        let isBehind := layout.sample ≤ i
        let a := if isBehind then data[place - layout.sample]! else 0
        let b := if row ≠ 0 then data[place - layout.row]! else 0
        let c := if isBehind && row ≠ 0 then data[place - layout.row - layout.sample]! else 0
        output.push (type.filt data[place]! a b c)) acc).size = acc.size + xs.length by
    simpa [List.length_range] using this (List.range layout.row) .empty
  intro xs acc
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ByteArray.size_push]
    omega

/-- Exact value of byte `i < layout.row` in `Encode.pngRow`. -/
private theorem encode_pngRow_getElem! (layout : Layout) (type : FilterType) (data : ByteArray)
    (row i : Nat) (hi : i < layout.row) :
    (Encode.pngRow layout type data row)[i]! =
      let place := row * layout.row + i
      let isBehind := layout.sample ≤ i
      let a := if isBehind then data[place - layout.sample]! else 0
      let b := if row ≠ 0 then data[place - layout.row]! else 0
      let c := if isBehind && row ≠ 0 then data[place - layout.row - layout.sample]! else 0
      type.filt data[place]! a b c := by
  unfold Encode.pngRow
  let step (acc : ByteArray) (k : Nat) : ByteArray :=
    let place := row * layout.row + k
    let isBehind := layout.sample ≤ k
    let a := if isBehind then data[place - layout.sample]! else 0
    let b := if row ≠ 0 then data[place - layout.row]! else 0
    let c := if isBehind && row ≠ 0 then data[place - layout.row - layout.sample]! else 0
    acc.push (type.filt data[place]! a b c)
  have hlen : ∀ (xs : List Nat) (a : ByteArray), (xs.foldl step a).size = a.size + xs.length := by
    intro xs a
    induction xs generalizing a with
    | nil => simp
    | cons x rest ihr =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ihr]; dsimp [step]; rw [ByteArray.size_push]; omega
  have hrange : ∀ (n : Nat) (acc : ByteArray) {j : Nat}, j < n →
      ((List.range n).foldl step acc)[acc.size + j]! =
        let place := row * layout.row + j
        let isBehind := layout.sample ≤ j
        let a := if isBehind then data[place - layout.sample]! else 0
        let b := if row ≠ 0 then data[place - layout.row]! else 0
        let c := if isBehind && row ≠ 0 then data[place - layout.row - layout.sample]! else 0
        type.filt data[place]! a b c := by
    intro n
    induction n with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro acc j hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hacc_size : ((List.range m).foldl step acc).size = acc.size + m := by
        simpa [List.length_range] using hlen (List.range m) acc
      by_cases hjm : j < m
      · have hlt : acc.size + j < ((List.range m).foldl step acc).size := by omega
        change (((List.range m).foldl step acc).push _)[acc.size + j]! = _
        rw [ba_getElem!_push_lt hlt, ih acc hjm]
      · have heq : j = m := by omega
        rw [heq]
        change (((List.range m).foldl step acc).push _)[acc.size + m]! = _
        rw [← hacc_size, ba_getElem!_push_eq]
  have h := hrange layout.row .empty hi
  simpa [step] using h

/-- spec 070 FR5, FR22: `pngRow` exactly inverts `Encode.pngRow` for every PNG filter type
(`none`, `sub`, `up`, `average`, `paeth`), recovering row `row` of `data` given the already-decoded
prefix of length `row * layout.row`. -/
theorem pngRow_inverts_encode_pngRow (layout : Layout) (type : FilterType) (data : ByteArray)
    (row : Nat) (output : ByteArray)
    (hbound : (row + 1) * layout.row ≤ data.size)
    (hsize : output.size = row * layout.row)
    (hprev : ∀ i, i < row * layout.row → output[i]! = data[i]!) :
    pngRow layout type (Encode.pngRow layout type data row) layout.row 0 0 output =
      output ++ data.extract (row * layout.row) ((row + 1) * layout.row) := by
  have hrow_eq : row * layout.row + layout.row = (row + 1) * layout.row := by
    rw [Nat.add_mul, Nat.one_mul]
  have hstep : ∀ (rem at' : Nat) (acc : ByteArray),
      rem + at' = layout.row →
      acc.size = row * layout.row + at' →
      (∀ i, i < acc.size → acc[i]! = data[i]!) →
      pngRow layout type (Encode.pngRow layout type data row) rem at' at' acc =
        output ++ data.extract (row * layout.row) ((row + 1) * layout.row) := by
    intro rem
    induction rem with
    | zero =>
      intro at' acc hsum hasize haprev
      simp only [pngRow]
      have hat : at' = layout.row := by omega
      subst hat
      apply ba_ext_getElem!
      · rw [ByteArray.size_append, ByteArray.size_extract, hasize, hsize]
        omega
      · intro i hi
        rw [haprev i hi]
        by_cases hlt : i < output.size
        · rw [ba_getElem!_append_left hlt, hprev i (hsize ▸ hlt)]
        · have hle : output.size ≤ i := Nat.le_of_not_lt hlt
          rw [ba_getElem!_append_right hle]
          have hsub : i - output.size < (data.extract (row * layout.row) ((row + 1) * layout.row)).size := by
            rw [ByteArray.size_extract]; omega
          have hdi : i < data.size := by omega
          rw [getElem!_pos (data.extract (row * layout.row) ((row + 1) * layout.row)) (i - output.size) hsub,
              getElem!_pos data i hdi, ByteArray.getElem_extract]
          congr 1; omega
    | succ r ih =>
      intro at' acc hsum hasize haprev
      simp only [pngRow]
      have hat_lt : at' < layout.row := by omega
      have hbyte := encode_pngRow_getElem! layout type data row at' hat_lt
      have ha_eq : (if layout.sample ≤ at' then back acc layout.sample else 0) =
          if layout.sample ≤ at' then data[row * layout.row + at' - layout.sample]! else 0 := by
        split
        · next hs =>
          have hspos : 1 ≤ layout.sample := layout.sample_pos
          have hsub : acc.size - layout.sample = row * layout.row + at' - layout.sample := by omega
          rw [back_of_le (by omega), hsub, haprev _ (by omega)]
        · rfl
      have hb_eq : back acc layout.row =
          if row ≠ 0 then data[row * layout.row + at' - layout.row]! else 0 := by
        by_cases hr : row = 0
        · subst hr
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          exact back_of_gt (by omega)
        · have hge : layout.row ≤ row * layout.row :=
            Nat.le_mul_of_pos_left layout.row (Nat.pos_of_ne_zero hr)
          simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
          have hsub : acc.size - layout.row = row * layout.row + at' - layout.row := by omega
          rw [back_of_le (by omega), hsub, haprev _ (by omega)]
      have hc_eq : (if layout.sample ≤ at' then back acc (layout.row + layout.sample) else 0) =
          if (decide (layout.sample ≤ at') && decide (row ≠ 0)) then
            data[row * layout.row + at' - layout.row - layout.sample]!
          else 0 := by
        by_cases hs : layout.sample ≤ at'
        · by_cases hr : row = 0
          · subst hr
            simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, decide_true, decide_false, Bool.and_false]
            exact back_of_gt (by omega)
          · have hge : layout.row ≤ row * layout.row :=
              Nat.le_mul_of_pos_left layout.row (Nat.pos_of_ne_zero hr)
            simp only [hs, hr, ne_eq, not_false_eq_true, ↓reduceIte, decide_true, Bool.and_self]
            rw [back_of_le (by omega), hasize, haprev _ (by omega)]
            congr 1; omega
        · simp [hs]
      have hrecon : type.recon (Encode.pngRow layout type data row)[at']!
          (if layout.sample ≤ at' then back acc layout.sample else 0)
          (back acc layout.row)
          (if layout.sample ≤ at' then back acc (layout.row + layout.sample) else 0) =
          data[row * layout.row + at']! := by
        rw [hbyte, ha_eq, hb_eq, hc_eq]
        simpa using FilterType.recon_filt type data[row * layout.row + at']! _ _ _
      rw [hrecon]
      apply ih (at' + 1) (acc.push data[row * layout.row + at']!)
      · omega
      · rw [ByteArray.size_push, hasize]; omega
      · intro i hi
        rw [ByteArray.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [ba_getElem!_push_lt hlt, haprev i hlt]
        · have heq : i = acc.size := by omega
          subst heq
          rw [ba_getElem!_push_eq, hasize]
  exact hstep layout.row 0 output (Nat.add_zero _) (by rw [Nat.add_zero]; exact hsize)
    (fun i hi => hprev i (hsize ▸ hi))

/-- Prefix-size invariant for `Encode.png` over the first `k` rows. -/
private theorem encode_png_prefix_size (layout : Layout) (type : Nat → FilterType)
    (data : ByteArray) (k : Nat) :
    ((List.range k).foldl (init := ByteArray.empty) fun output row =>
      output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row).size =
      k * (1 + layout.row) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ByteArray.size_append, ByteArray.size_push, ih, encode_pngRow_size]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Decomposition of `Encode.png` prefix into row `k` plus remaining rows. -/
private theorem encode_png_decomp (layout : Layout) (type : Nat → FilterType)
    (data : ByteArray) (k n : Nat) (h : k ≤ n) :
    let step (output : ByteArray) (row : Nat) :=
      output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row
    ∃ tail : ByteArray,
      (List.range n).foldl step .empty =
        (List.range k).foldl step .empty ++ tail ∧
      tail.size = (n - k) * (1 + layout.row) := by
  intro step
  have hsplit : ∀ (m : Nat), k ≤ m → List.range m = List.range k ++ (List.range (m - k)).map (k + ·) := by
    intro m hm
    induction hm with
    | refl => simp
    | @step m' hm' ih =>
      have hk_le : k ≤ m' := hm'
      rw [List.range_succ, ih, show m' + 1 - k = (m' - k) + 1 by exact Nat.succ_sub hk_le,
          List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
      have : k + (m' - k) = m' := Nat.add_sub_of_le hk_le
      rw [this]
  have hsplit_n := hsplit n h
  have hfold_acc : ∀ (xs : List Nat) (a b : ByteArray),
      xs.foldl step (a ++ b) = a ++ xs.foldl step b := by
    intro xs
    induction xs with
    | nil => intro a b; rfl
    | cons x rest ih =>
      intro a b
      simp only [List.foldl_cons]
      have : step (a ++ b) x = a ++ step b x := by
        dsimp [step]
        rw [ba_push_eq_append, ba_push_eq_append]
        simp only [ByteArray.append_assoc]
      rw [this, ih]
  refine ⟨((List.range (n - k)).map (k + ·)).foldl step .empty, ?_, ?_⟩
  · rw [hsplit_n, List.foldl_append]
    simpa [ByteArray.append_empty] using
      hfold_acc ((List.range (n - k)).map (k + ·)) ((List.range k).foldl step .empty) .empty
  · have hlen : ∀ (xs : List Nat) (acc : ByteArray),
        (xs.foldl step acc).size = acc.size + xs.length * (1 + layout.row) := by
      intro xs acc
      induction xs generalizing acc with
      | nil => simp
      | cons x rest ih =>
        simp only [List.foldl_cons, List.length_cons]
        rw [ih]; dsimp [step]
        rw [ByteArray.size_append, ByteArray.size_push, encode_pngRow_size]
        rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [List.length_map, List.length_range] using
      hlen ((List.range (n - k)).map (k + ·)) .empty

/-- Exact slice of `Encode.png` corresponding to row `row < data.size / layout.row`. -/
private theorem encode_png_row_getElem! (layout : Layout) (type : Nat → FilterType)
    (data : ByteArray) (row : Nat) (hrow : row < data.size / layout.row) :
    (Encode.png layout type data)[row * (1 + layout.row)]! = (type row).number.toUInt8 ∧
    ∀ j, j < layout.row →
      (Encode.png layout type data)[row * (1 + layout.row) + 1 + j]! =
        (Encode.pngRow layout (type row) data row)[j]! := by
  let step (output : ByteArray) (r : Nat) :=
    output.push (type r).number.toUInt8 ++ Encode.pngRow layout (type r) data r
  have hfold_eq : Encode.png layout type data = (List.range (data.size / layout.row)).foldl step .empty := rfl
  obtain ⟨tail, hdecomp, _⟩ := encode_png_decomp layout type data (row + 1) (data.size / layout.row) hrow
  have hpref_size : ((List.range row).foldl step .empty).size = row * (1 + layout.row) :=
    encode_png_prefix_size layout type data row
  have hstep_eq : (List.range (row + 1)).foldl step .empty =
      (List.range row).foldl step .empty ++
        (⟨#[(type row).number.toUInt8]⟩ ++ Encode.pngRow layout (type row) data row) := by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp [step]
    rw [ba_push_eq_append, ByteArray.append_assoc]
  have hrow_block_size : (⟨#[(type row).number.toUInt8]⟩ ++ Encode.pngRow layout (type row) data row).size =
      1 + layout.row := by
    rw [ByteArray.size_append, encode_pngRow_size]; rfl
  rw [hfold_eq, hdecomp, hstep_eq]
  constructor
  · have hlt : row * (1 + layout.row) <
        ((List.range row).foldl step .empty ++
          (⟨#[(type row).number.toUInt8]⟩ ++ Encode.pngRow layout (type row) data row)).size := by
      rw [ByteArray.size_append, hpref_size, hrow_block_size]; omega
    rw [ba_getElem!_append_left hlt, ba_getElem!_append_right (by omega), hpref_size, Nat.sub_self]
    rw [ba_getElem!_append_left (by show 0 < 1; omega)]
    rfl
  · intro j hj
    have hlt : row * (1 + layout.row) + 1 + j <
        ((List.range row).foldl step .empty ++
          (⟨#[(type row).number.toUInt8]⟩ ++ Encode.pngRow layout (type row) data row)).size := by
      rw [ByteArray.size_append, hpref_size, hrow_block_size]; omega
    rw [ba_getElem!_append_left hlt, ba_getElem!_append_right (by omega), hpref_size]
    have hsub : row * (1 + layout.row) + 1 + j - row * (1 + layout.row) = 1 + j := by omega
    rw [hsub, ba_getElem!_append_right (by show 1 ≤ 1 + j; omega)]
    change (Encode.pngRow layout (type row) data row)[1 + j - 1]! = _
    congr 1; omega

/-- spec 070 FR5, FR22: `png` decodes `Encode.png` back to the original byte array for any
row-filter assignment `type : Nat → FilterType`, whenever `layout.row > 0` and `data.size` is a
multiple of `layout.row`. -/
theorem png_inverts_encode_png (layout : Layout) (type : Nat → FilterType) (data : ByteArray)
    (hrow : 0 < layout.row) (hmult : data.size % layout.row = 0) :
    png layout (Encode.png layout type data) ((Encode.png layout type data).size + 1) 0 .empty =
      .ok data := by
  let encoded := Encode.png layout type data
  let numRows := data.size / layout.row
  have hdata_size : data.size = numRows * layout.row := by
    dsimp only [numRows]
    have hdm := Nat.div_add_mod data.size layout.row
    rw [Nat.mul_comm] at hdm
    omega
  have henc_size : encoded.size = numRows * (1 + layout.row) :=
    encode_png_prefix_size layout type data numRows
  have hgo : ∀ (rem r : Nat) (fuel : Nat) (acc : ByteArray),
      rem + r = numRows →
      rem < fuel →
      acc.size = r * layout.row →
      (∀ i, i < r * layout.row → acc[i]! = data[i]!) →
      png layout encoded fuel (r * (1 + layout.row)) acc = .ok data := by
    intro rem
    induction rem with
    | zero =>
      intro r fuel acc hsum hfuel hasize haprev
      cases fuel with
      | zero => omega
      | succ f =>
        have hr : r = numRows := by omega
        subst hr
        simp only [png, henc_size, Nat.lt_irrefl, ↓reduceIte]
        congr 1
        apply ba_ext_getElem!
        · rw [hasize, hdata_size]
        · intro i hi
          exact haprev i (hasize ▸ hi)
    | succ rem' ih =>
      intro r fuel acc hsum hfuel hasize haprev
      cases fuel with
      | zero => omega
      | succ f =>
        have hr_lt : r < numRows := by omega
        have hpos_lt : r * (1 + layout.row) < encoded.size := by
          rw [henc_size]
          exact Nat.mul_lt_mul_of_pos_right hr_lt (by omega)
        have ⟨hhdr, hbody⟩ := encode_png_row_getElem! layout type data r hr_lt
        have hhdr_nat : encoded[r * (1 + layout.row)]!.toNat = (type r).number := by
          rw [hhdr]
          have hlt5 : (type r).number < 5 := filterType_number_lt_five (type r)
          change (type r).number % 256 = (type r).number
          omega
        have hcount : min layout.row (encoded.size - (r * (1 + layout.row) + 1)) = layout.row := by
          apply Nat.min_eq_left
          have hstep_le : (r + 1) * (1 + layout.row) ≤ numRows * (1 + layout.row) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hstep_le
          omega
        simp only [png, hpos_lt, ↓reduceIte, hcount, hhdr_nat, filterType_of?_number]
        have hcongr : pngRow layout (type r) encoded layout.row 0 (r * (1 + layout.row) + 1) acc =
            pngRow layout (type r) (Encode.pngRow layout (type r) data r) layout.row 0 0 acc := by
          have hshift : ∀ (d₁ d₂ : ByteArray) (cnt at' p₁ p₂ : Nat) (o : ByteArray),
              (∀ j, j < cnt → d₁[p₁ + j]! = d₂[p₂ + j]!) →
              pngRow layout (type r) d₁ cnt at' p₁ o = pngRow layout (type r) d₂ cnt at' p₂ o := by
            intro d₁ d₂ cnt
            induction cnt with
            | zero => intro _ _ _ _ _; rfl
            | succ c ihc =>
              intro at' p₁ p₂ o hd
              simp only [pngRow]
              have h0 : d₁[p₁]! = d₂[p₂]! := by simpa using hd 0 (Nat.zero_lt_succ c)
              rw [h0]
              exact ihc (at' + 1) (p₁ + 1) (p₂ + 1) _ (fun j hj => by
                have := hd (j + 1) (by omega)
                rw [show p₁ + 1 + j = p₁ + (j + 1) by omega,
                    show p₂ + 1 + j = p₂ + (j + 1) by omega]
                exact this)
          exact hshift encoded (Encode.pngRow layout (type r) data r) layout.row 0
            (r * (1 + layout.row) + 1) 0 acc (fun j hj => by
              simpa using hbody j hj)
        rw [hcongr]
        have hbound : (r + 1) * layout.row ≤ data.size := by
          rw [hdata_size]
          exact Nat.mul_le_mul_right _ (by omega)
        rw [pngRow_inverts_encode_pngRow layout (type r) data r acc hbound hasize haprev]
        have hnext_pos : r * (1 + layout.row) + 1 + layout.row = (r + 1) * (1 + layout.row) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hnext_pos]
        apply ih (r + 1) f _ (by omega) (by omega)
        · rw [ByteArray.size_append, ByteArray.size_extract, hasize,
              Nat.add_mul, Nat.one_mul]
          rw [Nat.add_mul, Nat.one_mul] at hbound
          omega
        · intro i hi
          rw [Nat.add_mul, Nat.one_mul] at hi
          by_cases hlt : i < acc.size
          · rw [ba_getElem!_append_left hlt, haprev i (hasize ▸ hlt)]
          · have hle : acc.size ≤ i := Nat.le_of_not_lt hlt
            rw [ba_getElem!_append_right hle]
            have hbound' : r * layout.row + layout.row ≤ data.size := by
              rw [Nat.add_mul, Nat.one_mul] at hbound; exact hbound
            have hsub : i - acc.size < (data.extract (r * layout.row) ((r + 1) * layout.row)).size := by
              rw [ByteArray.size_extract, Nat.add_mul, Nat.one_mul]; omega
            have hdi : i < data.size := by omega
            rw [getElem!_pos (data.extract (r * layout.row) ((r + 1) * layout.row)) (i - acc.size) hsub,
                getElem!_pos data i hdi, ByteArray.getElem_extract]
            congr 1; omega
  have hfuel : numRows < encoded.size + 1 := by
    rw [henc_size]
    have : numRows * 1 ≤ numRows * (1 + layout.row) := Nat.mul_le_mul_left _ (by omega)
    omega
  simpa only [Nat.zero_mul] using
    hgo numRows 0 (encoded.size + 1) .empty (Nat.add_zero _) hfuel
      (by simp [ByteArray.size_empty]) (fun _ hi => by omega)

/-! ## 5. `component`, `tiffRow`, and `tiff` invariants -/

/-- spec 070 FR5: `component` always returns a value strictly less than `2 ^ count` for any
supported bit depth `count ∈ {1, 2, 4, 8, 16}` (in fact whenever `count = 16` or `count ≤ 8`). -/
theorem component_lt_pow (data : ByteArray) (row bit count : Nat)
    (h : count = 16 ∨ 0 < count) : component data row bit count < 2 ^ count := by
  unfold component
  split
  · next h16 =>
    subst h16
    have h1 : (data[row + bit / 8]?.getD 0).toNat < 256 := UInt8.toNat_lt _
    have h2 : (data[row + bit / 8 + 1]?.getD 0).toNat < 256 := UInt8.toNat_lt _
    dsimp only
    rw [show (2 : Nat) ^ 16 = 65536 from rfl]; omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos count)

/-- spec 070 FR5: for 8-bit components aligned on byte boundaries, `component` simply reads the byte. -/
theorem component_eight_aligned (data : ByteArray) (row index : Nat) :
    component data row (index * 8) 8 = (data[row + index]?.getD 0).toNat := by
  unfold component
  have hdiv : index * 8 / 8 = index := by omega
  have hmod : index * 8 % 8 = 0 := by omega
  simp only [show (8 : Nat) = 16 ↔ False by decide, ↓reduceIte, hdiv, hmod, Nat.sub_zero]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)

/-- Helper: exact byte-count formula for `tiffRow` on any valid TIFF bit depth. -/
private theorem tiffRow_size_aux (layout : Layout) (data : ByteArray) (row : Nat)
    (count at' : Nat) (last : List Nat) (byte : Nat) (output : ByteArray)
    (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    (tiffRow layout data row count at' last byte output).size =
      output.size + (at' * layout.bitsPerComponent % 8 + count * layout.bitsPerComponent + 7) / 8 := by
  induction count generalizing at' last byte output with
  | zero =>
    simp only [tiffRow, Nat.zero_mul, Nat.add_zero]
    split
    · next h0 => rw [h0]; omega
    · next hne =>
      rw [ByteArray.size_push]
      have hlt : at' * layout.bitsPerComponent % 8 < 8 := Nat.mod_lt _ (by decide)
      omega
  | succ n ih =>
    simp only [tiffRow]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h
    · rw [h] at ih ⊢; simp only [show (1 : Nat) = 16 ↔ False by decide, ↓reduceIte]
      split
      · rw [ih, ByteArray.size_push]; rw [Nat.add_mul, Nat.one_mul] at *; omega
      · rw [ih]; rw [Nat.add_mul, Nat.one_mul] at *; omega
    · rw [h] at ih ⊢; simp only [show (2 : Nat) = 16 ↔ False by decide, ↓reduceIte]
      split
      · rw [ih, ByteArray.size_push]; rw [Nat.add_mul, Nat.one_mul] at *; omega
      · rw [ih]; rw [Nat.add_mul, Nat.one_mul] at *; omega
    · rw [h] at ih ⊢; simp only [show (4 : Nat) = 16 ↔ False by decide, ↓reduceIte]
      split
      · rw [ih, ByteArray.size_push]; rw [Nat.add_mul, Nat.one_mul] at *; omega
      · rw [ih]; rw [Nat.add_mul, Nat.one_mul] at *; omega
    · rw [h] at ih ⊢; simp only [show (8 : Nat) = 16 ↔ False by decide, ↓reduceIte]
      split
      · rw [ih, ByteArray.size_push]; rw [Nat.add_mul, Nat.one_mul] at *; omega
      · rw [ih]; rw [Nat.add_mul, Nat.one_mul] at *; omega
    · rw [h] at ih ⊢; simp only [↓reduceIte]
      rw [ih, ByteArray.size_push, ByteArray.size_push]; rw [Nat.add_mul, Nat.one_mul] at *; omega

/-- spec 070 FR5, FR22: a full `tiffRow` emits exactly `layout.row` bytes for every allowed bit
depth `{1, 2, 4, 8, 16}`. -/
theorem tiffRow_row_size (layout : Layout) (data : ByteArray) (row : Nat)
    (last : List Nat) (output : ByteArray)
    (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    (tiffRow layout data row (layout.columns * layout.colors) 0 last 0 output).size =
      output.size + layout.row := by
  rw [tiffRow_size_aux layout data row _ 0 last 0 output hb]
  simp [Layout.row]

/-- spec 070 FR5: `tiffRow` never mutates bytes already present in `output`. -/
theorem tiffRow_prefix (layout : Layout) (data : ByteArray) (row : Nat)
    (count at' : Nat) (last : List Nat) (byte : Nat) (output : ByteArray)
    {i : Nat} (hi : i < output.size) :
    (tiffRow layout data row count at' last byte output)[i]! = output[i]! := by
  induction count generalizing at' last byte output with
  | zero =>
    simp only [tiffRow]
    split
    · rfl
    · exact ba_getElem!_push_lt hi
  | succ n ih =>
    simp only [tiffRow]
    split
    · have hi' : i < ((output.push ((component data row (at' * layout.bitsPerComponent) layout.bitsPerComponent + last.headD 0) % 2 ^ layout.bitsPerComponent / 256).toUInt8).push
          ((component data row (at' * layout.bitsPerComponent) layout.bitsPerComponent + last.headD 0) % 2 ^ layout.bitsPerComponent).toUInt8).size := by
        rw [ByteArray.size_push, ByteArray.size_push]; omega
      rw [ih _ _ _ _ hi', ba_getElem!_push_lt (by rw [ByteArray.size_push]; omega),
          ba_getElem!_push_lt hi]
    · split
      · have hi' : i < (output.push ((byte <<< layout.bitsPerComponent |||
            (component data row (at' * layout.bitsPerComponent) layout.bitsPerComponent + last.headD 0) % 2 ^ layout.bitsPerComponent).toUInt8)).size := by
          rw [ByteArray.size_push]; omega
        rw [ih _ _ _ _ hi', ba_getElem!_push_lt hi]
      · exact ih _ _ _ _ hi

/-- spec 070 FR5, FR22: `tiff` emits exactly `rows * layout.row` bytes for every allowed bit depth
`{1, 2, 4, 8, 16}`. -/
theorem tiff_size (layout : Layout) (data : ByteArray) (rows row : Nat) (output : ByteArray)
    (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    (tiff layout data rows row output).size = output.size + rows * layout.row := by
  induction rows generalizing row output with
  | zero => simp [tiff]
  | succ n ih =>
    simp only [tiff]
    rw [ih, tiffRow_row_size layout data row _ output hb, Nat.add_mul, Nat.one_mul]
    omega

/-- spec 070 FR5: `tiff` never mutates bytes already present in `output`. -/
theorem tiff_prefix (layout : Layout) (data : ByteArray) (rows row : Nat) (output : ByteArray)
    {i : Nat} (hi : i < output.size) :
    (tiff layout data rows row output)[i]! = output[i]! := by
  induction rows generalizing row output with
  | zero => simp [tiff]
  | succ n ih =>
    simp only [tiff]
    have hge : output.size ≤ (tiffRow layout data row (layout.columns * layout.colors) 0
        (List.replicate layout.colors 0) 0 output).size := by
      have : ∀ (c a : Nat) (l : List Nat) (b : Nat) (o : ByteArray),
          o.size ≤ (tiffRow layout data row c a l b o).size := by
        intro c
        induction c with
        | zero =>
          intro a l b o; simp only [tiffRow]; split
          · exact Nat.le_refl _
          · rw [ByteArray.size_push]; omega
        | succ m ihm =>
          intro a l b o; simp only [tiffRow]; split
          · exact Nat.le_trans (by rw [ByteArray.size_push, ByteArray.size_push]; omega) (ihm _ _ _ _)
          · split
            · exact Nat.le_trans (by rw [ByteArray.size_push]; omega) (ihm _ _ _ _)
            · exact ihm _ _ _ _
      exact this _ _ _ _ _
    rw [ih _ _ (Nat.lt_of_lt_of_le hi hge), tiffRow_prefix _ _ _ _ _ _ _ _ hi]

/-! ### 8-bit TIFF round-trip against `Encode.tiff` -/

/-- For `Encode.Bits` starting empty, adding `width = 8` bytes simply pushes each byte. -/
private theorem bits_add_eight (bs : ByteArray) (v : Nat) :
    (Encode.Bits.add { count := 0, value := 0, output := bs } 8 v).all = bs.push v.toUInt8 := by
  unfold Encode.Bits.add Encode.Bits.all
  simp only [Nat.zero_add, Nat.zero_shiftLeft, Nat.zero_or]
  have hwhole : Encode.Bits.add.whole 8 v bs 8 = { count := 0, value := 0, output := bs.push v.toUInt8 } := by
    unfold Encode.Bits.add.whole
    simp only [show ¬(8 < 8) by decide, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mod_one,
               Nat.shiftRight_zero]
    unfold Encode.Bits.add.whole
    simp only [show (0 : Nat) < 8 by decide, ↓reduceIte]
  rw [hwhole]
  simp

/-- Folding `Bits.add 8` over a list of values pushes each `v.toUInt8` in order. -/
private theorem bits_foldl_eight (vs : List Nat) (bs : ByteArray) :
    (vs.foldl (init := ({ count := 0, value := 0, output := bs } : Encode.Bits))
      fun all value => all.add 8 value).all =
    vs.foldl (fun o v => o.push v.toUInt8) bs := by
  have hstep : ∀ (v : Nat) (o : ByteArray),
      Encode.Bits.add { count := 0, value := 0, output := o } 8 v =
        { count := 0, value := 0, output := o.push v.toUInt8 } := by
    intro v o
    unfold Encode.Bits.add
    simp only [Nat.zero_add, Nat.zero_shiftLeft, Nat.zero_or]
    unfold Encode.Bits.add.whole
    simp only [show ¬(8 < 8) by decide, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mod_one,
               Nat.shiftRight_zero]
    unfold Encode.Bits.add.whole
    simp only [show (0 : Nat) < 8 by decide, ↓reduceIte]
  induction vs generalizing bs with
  | nil => simp [Encode.Bits.all]
  | cons v rest ih =>
    simp only [List.foldl_cons, hstep]
    exact ih (bs.push v.toUInt8)

/-- For 8-bit `layout`, `tiffRow` computes each output byte as `(inputByte + prevSameColor) % 256`. -/
private theorem tiffRow_eight_inverts (layout : Layout) (data encoded : ByteArray) (row : Nat)
    (hb : layout.bitsPerComponent = 8) (hclr : 0 < layout.colors)
    (henc : ∀ i, i < layout.columns * layout.colors →
      (encoded[row * layout.row + i]?.getD 0).toNat =
        let orig (j : Nat) := (data[row * layout.row + j]?.getD 0).toNat
        if i < layout.colors then orig i else (orig i + 256 - orig (i - layout.colors)) % 256)
    (output : ByteArray) :
    (tiffRow layout encoded (row * layout.row) (layout.columns * layout.colors) 0
      (List.replicate layout.colors 0) 0 output) =
    (List.range (layout.columns * layout.colors)).foldl
      (fun o i => o.push (data[row * layout.row + i]?.getD 0)) output := by
  have hstep : ∀ (rem at' : Nat) (last : List Nat) (acc : ByteArray),
      rem + at' = layout.columns * layout.colors →
      last.length = layout.colors →
      (∀ k, k < layout.colors →
        last[k]! = if at' + k < layout.colors then 0
                   else (data[row * layout.row + (at' + k - layout.colors)]?.getD 0).toNat) →
      tiffRow layout encoded (row * layout.row) rem at' last 0 acc =
        ((List.range rem).map (at' + ·)).foldl
          (fun o i => o.push (data[row * layout.row + i]?.getD 0)) acc := by
    intro rem
    induction rem with
    | zero =>
      intro at' last acc _ _ _
      simp only [tiffRow, hb, Nat.mul_mod_left, ↓reduceIte, List.range_zero, List.map_nil,
                 List.foldl_nil]
    | succ r ih =>
      intro at' last acc hsum hlen hlast
      have hat_lt : at' < layout.columns * layout.colors := by omega
      have hcomp : component encoded (row * layout.row) (at' * 8) 8 =
          (encoded[row * layout.row + at']?.getD 0).toNat :=
        component_eight_aligned encoded (row * layout.row) at'
      have hhead : last.headD 0 =
          if at' < layout.colors then 0
          else (data[row * layout.row + (at' - layout.colors)]?.getD 0).toNat := by
        have h0 : last.headD 0 = last[0]! := by
          cases last with
          | nil => simp at hlen; omega
          | cons x xs => simp
        rw [h0]
        simpa using hlast 0 hclr
      have hval : (component encoded (row * layout.row) (at' * 8) 8 + last.headD 0) % 256 =
          (data[row * layout.row + at']?.getD 0).toNat := by
        rw [hcomp, henc at' hat_lt, hhead]
        have horig : (data[row * layout.row + at']?.getD 0).toNat < 256 := UInt8.toNat_lt _
        by_cases hlt_c : at' < layout.colors
        · simp only [hlt_c, ↓reduceIte, Nat.add_zero]
          exact Nat.mod_eq_of_lt horig
        · simp only [hlt_c, ↓reduceIte]
          have hprev : (data[row * layout.row + (at' - layout.colors)]?.getD 0).toNat < 256 :=
            UInt8.toNat_lt _
          omega
      have hval_byte : ((component encoded (row * layout.row) (at' * 8) 8 + last.headD 0) % 256).toUInt8 =
          data[row * layout.row + at']?.getD 0 := by
        rw [hval]
        exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          change (data[row * layout.row + at']?.getD 0).toNat % 256 = _
          exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)))
      simp only [tiffRow, hb, show (8 : Nat) = 16 ↔ False by decide, ↓reduceIte,
                 Nat.zero_shiftLeft, Nat.zero_or, Nat.mul_mod_left]
      have hrange : List.range (r + 1) = 0 :: (List.range r).map Nat.succ := List.range_succ_eq_map
      rw [hrange, List.map_cons, List.foldl_cons, Nat.add_zero]
      rw [show ((List.range r).map Nat.succ).map (at' + ·) =
              (List.range r).map ((at' + 1) + ·) by
            simp only [List.map_map]
            apply List.map_congr_left
            intro a _
            change at' + (a + 1) = (at' + 1) + a
            omega]
      change tiffRow layout encoded (row * layout.row) r (at' + 1)
          (last.tail ++ [(component encoded (row * layout.row) (at' * 8) 8 + last.headD 0) % 2 ^ 8])
          0 (acc.push ((component encoded (row * layout.row) (at' * 8) 8 + last.headD 0) % 2 ^ 8).toUInt8) = _
      rw [show (2 : Nat) ^ 8 = 256 by decide, hval_byte]
      apply ih (at' + 1) _ _ (by omega)
      · rw [List.length_append, List.length_tail, hlen, List.length_singleton]; omega
      · intro k hk
        by_cases hlast_k : k + 1 < layout.colors
        · have hidx_lt : k < last.tail.length := by rw [List.length_tail, hlen]; omega
          rw [getElem!_pos _ k (by rw [List.length_append]; omega), List.getElem_append_left hidx_lt]
          have : last.tail[k]'hidx_lt = last[k + 1]'(by omega) := List.getElem_tail hidx_lt
          rw [this, ← getElem!_pos last (k + 1) (by omega), hlast (k + 1) hlast_k]
          have heq1 : at' + (k + 1) = at' + 1 + k := by omega
          rw [heq1]
        · have hkeq : k = layout.colors - 1 := by omega
          have htail_len : last.tail.length = layout.colors - 1 := by rw [List.length_tail, hlen]
          have hidx_last : k < (last.tail ++ [(component encoded (row * layout.row) (at' * 8) 8 + last.headD 0) % 256]).length := by
            rw [List.length_append, htail_len, List.length_singleton]; omega
          rw [getElem!_pos (last.tail ++ [(component encoded (row * layout.row) (at' * 8) 8 + last.headD 0) % 256]) k hidx_last,
              List.getElem_append_right (show last.tail.length ≤ k by omega)]
          simp only [hkeq, htail_len, Nat.sub_self, List.getElem_cons_zero]
          rw [hval]
          have hge : ¬(at' + 1 + (layout.colors - 1) < layout.colors) := by omega
          simp only [hge, ↓reduceIte]
          have hidx_eq : at' + 1 + (layout.colors - 1) - layout.colors = at' := by omega
          rw [hidx_eq]
  have hinit := hstep (layout.columns * layout.colors) 0 (List.replicate layout.colors 0) output
    (Nat.add_zero _) (List.length_replicate) (fun k hk => by
      rw [getElem!_pos _ k (by rw [List.length_replicate]; exact hk), List.getElem_replicate]
      simp [hk])
  simpa [Nat.zero_add] using hinit

/-- spec 070 FR5, FR22: for 8-bit TIFF layouts with positive row width and row-aligned input,
`tiff` exactly inverts `Encode.tiff`. -/
theorem tiff_inverts_encode_tiff_eight (layout : Layout) (data : ByteArray)
    (hb : layout.bitsPerComponent = 8) (hrow : 0 < layout.row)
    (hmult : data.size % layout.row = 0) :
    tiff layout (Encode.tiff layout data) (data.size / layout.row) 0 .empty = data := by
  have hclr : 0 < layout.colors := by
    have hne : layout.row ≠ 0 := by omega
    rw [ne_eq, Layout.row_eq_zero_iff] at hne
    omega
  have hrow_eq : layout.row = layout.columns * layout.colors := by
    unfold Layout.row
    rw [hb]
    omega
  let numRows := data.size / layout.row
  have hdata_size : data.size = numRows * layout.row := by
    dsimp only [numRows]
    have hdm := Nat.div_add_mod data.size layout.row
    rw [Nat.mul_comm] at hdm
    omega
  let encRow (r : Nat) : ByteArray :=
    let differences := (List.range (layout.columns * layout.colors)).map fun i =>
      if i < layout.colors then component data (r * layout.row) (i * 8) 8
      else (component data (r * layout.row) (i * 8) 8 + 2 ^ 8 -
            component data (r * layout.row) ((i - layout.colors) * 8) 8) % 2 ^ 8
    (differences.foldl (init := ({} : Encode.Bits)) fun all value => all.add 8 value).all
  have hencRow_eq : ∀ r, encRow r =
      ((List.range (layout.columns * layout.colors)).map fun i =>
        (if i < layout.colors then (data[r * layout.row + i]?.getD 0).toNat
         else ((data[r * layout.row + i]?.getD 0).toNat + 256 -
               (data[r * layout.row + (i - layout.colors)]?.getD 0).toNat) % 256).toUInt8).foldl
        (fun o v => o.push v) .empty := by
    intro r
    dsimp [encRow]
    rw [bits_foldl_eight]
    simp only [component_eight_aligned, List.foldl_map]
  have hfold_push_size : ∀ (xs : List UInt8) (o : ByteArray),
      (xs.foldl (fun a v => a.push v) o).size = o.size + xs.length := by
    intro xs o
    induction xs generalizing o with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ByteArray.size_push]; omega
  have hfold_push_get : ∀ (xs : List UInt8) (o : ByteArray) (i : Nat),
      i < xs.length → (xs.foldl (fun a v => a.push v) o)[o.size + i]! = xs[i]! := by
    intro xs
    induction xs with
    | nil => intro _ _ hi; simp at hi
    | cons x rest ih =>
      intro o i hi
      simp only [List.foldl_cons]
      cases i with
      | zero =>
        rw [Nat.add_zero]
        have hpref : ∀ (ys : List UInt8) (a : ByteArray) {k : Nat}, k < a.size →
            (ys.foldl (fun b v => b.push v) a)[k]! = a[k]! := by
          intro ys
          induction ys with
          | nil => intro _ _ _; rfl
          | cons y ys' ihy =>
            intro a k hk
            simp only [List.foldl_cons]
            rw [ihy _ (by rw [ByteArray.size_push]; omega), ba_getElem!_push_lt hk]
        rw [hpref rest (o.push x) (by rw [ByteArray.size_push]; omega), ba_getElem!_push_eq]
        rfl
      | succ j =>
        have := ih (o.push x) j (by simp at hi; omega)
        rw [ByteArray.size_push] at this
        have heq : o.size + (j + 1) = o.size + 1 + j := by omega
        rw [heq, this]
        rfl
  have hencRow_size : ∀ r, (encRow r).size = layout.row := by
    intro r
    rw [hencRow_eq, hfold_push_size, ByteArray.size_empty, List.length_map, List.length_range, hrow_eq]
    omega
  have henc_def : Encode.tiff layout data =
      (List.range numRows).foldl (init := .empty) (fun o r => o ++ encRow r) := by
    unfold Encode.tiff
    simp only [hb]
    rfl
  have henc_prefix_size : ∀ k, ((List.range k).foldl (init := .empty) (fun o r => o ++ encRow r)).size =
      k * layout.row := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ByteArray.size_append, ih, hencRow_size, Nat.add_mul, Nat.one_mul]
  have henc_get : ∀ r i, r < numRows → i < layout.columns * layout.colors →
      ((Encode.tiff layout data)[r * layout.row + i]?.getD 0).toNat =
        if i < layout.colors then (data[r * layout.row + i]?.getD 0).toNat
        else ((data[r * layout.row + i]?.getD 0).toNat + 256 -
              (data[r * layout.row + (i - layout.colors)]?.getD 0).toNat) % 256 := by
    intro r i hr hi
    have hsplit : ∀ k n, k ≤ n →
        ∃ tail : ByteArray,
          (List.range n).foldl (init := .empty) (fun o s => o ++ encRow s) =
            (List.range k).foldl (init := .empty) (fun o s => o ++ encRow s) ++ tail := by
      intro k n hkn
      induction hkn with
      | refl => exact ⟨.empty, by simp [ByteArray.append_empty]⟩
      | @step m hm ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨t ++ encRow m, ?_⟩
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ht,
            ByteArray.append_assoc]
    obtain ⟨tail, hdecomp⟩ := hsplit (r + 1) numRows hr
    rw [henc_def, hdecomp]
    have hpref_size : ((List.range r).foldl (init := .empty) (fun o s => o ++ encRow s)).size =
        r * layout.row := henc_prefix_size r
    have hrow_step : (List.range (r + 1)).foldl (init := .empty) (fun o s => o ++ encRow s) =
        (List.range r).foldl (init := .empty) (fun o s => o ++ encRow s) ++ encRow r := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hrow_step]
    have hlt1 : r * layout.row + i <
        ((List.range r).foldl (init := .empty) (fun o s => o ++ encRow s) ++ encRow r).size := by
      rw [ByteArray.size_append, hpref_size, hencRow_size, hrow_eq]; omega
    have hlt_all : r * layout.row + i <
        ((List.range r).foldl (init := .empty) (fun o s => o ++ encRow s) ++ encRow r ++ tail).size := by
      rw [ByteArray.size_append]; omega
    have hpos_val : (((List.range r).foldl (init := .empty) (fun o s => o ++ encRow s) ++ encRow r ++ tail)[r * layout.row + i]?.getD 0) =
        ((List.range r).foldl (init := .empty) (fun o s => o ++ encRow s) ++ encRow r ++ tail)[r * layout.row + i]! := by
      let arr := (List.range r).foldl (init := .empty) (fun o s => o ++ encRow s) ++ encRow r ++ tail
      change arr[r * layout.row + i]?.getD 0 = arr[r * layout.row + i]!
      rw [getElem?_pos arr (r * layout.row + i) hlt_all, Option.getD_some,
          getElem!_pos arr (r * layout.row + i) hlt_all]
    rw [hpos_val, ba_getElem!_append_left hlt1, ba_getElem!_append_right (by omega), hpref_size,
        show r * layout.row + i - r * layout.row = i by omega, hencRow_eq]
    have hgi := hfold_push_get
      ((List.range (layout.columns * layout.colors)).map fun j =>
        (if j < layout.colors then (data[r * layout.row + j]?.getD 0).toNat
         else ((data[r * layout.row + j]?.getD 0).toNat + 256 -
               (data[r * layout.row + (j - layout.colors)]?.getD 0).toNat) % 256).toUInt8)
      .empty i (by rw [List.length_map, List.length_range]; exact hi)
    have hzero_sz : (ByteArray.empty).size = 0 := rfl
    rw [hzero_sz, Nat.zero_add] at hgi
    rw [hgi, getElem!_pos _ i (by rw [List.length_map, List.length_range]; exact hi),
        List.getElem_map, List.getElem_range]
    have hlt256 : (if i < layout.colors then (data[r * layout.row + i]?.getD 0).toNat
      else ((data[r * layout.row + i]?.getD 0).toNat + 256 -
            (data[r * layout.row + (i - layout.colors)]?.getD 0).toNat) % 256) < 256 := by
      split
      · exact UInt8.toNat_lt _
      · exact Nat.mod_lt _ (by decide)
    change _ % 256 = _
    exact Nat.mod_eq_of_lt hlt256
  have hgo : ∀ (rem r : Nat) (acc : ByteArray),
      rem + r = numRows →
      acc.size = r * layout.row →
      (∀ k, k < r * layout.row → acc[k]! = data[k]!) →
      tiff layout (Encode.tiff layout data) rem (r * layout.row) acc = data := by
    intro rem
    induction rem with
    | zero =>
      intro r acc hsum hasize haprev
      simp only [tiff]
      have hr : r = numRows := by omega
      subst hr
      apply ba_ext_getElem!
      · rw [hasize, hdata_size]
      · intro k hk; exact haprev k (hasize ▸ hk)
    | succ rem' ih =>
      intro r acc hsum hasize haprev
      have hr_lt : r < numRows := by omega
      simp only [tiff]
      rw [tiffRow_eight_inverts layout data (Encode.tiff layout data) r hb hclr
          (fun i hi => henc_get r i hr_lt hi) acc]
      have hnext_size : ((List.range (layout.columns * layout.colors)).foldl
          (fun o i => o.push (data[r * layout.row + i]?.getD 0)) acc).size = (r + 1) * layout.row := by
        rw [← List.foldl_map (f := fun i => data[r * layout.row + i]?.getD 0),
            hfold_push_size, List.length_map, List.length_range, hasize, ← hrow_eq,
            Nat.add_mul, Nat.one_mul]
      have hnext_eq : ∀ k, k < (r + 1) * layout.row →
          ((List.range (layout.columns * layout.colors)).foldl
            (fun o i => o.push (data[r * layout.row + i]?.getD 0)) acc)[k]! = data[k]! := by
        intro k hk
        rw [← List.foldl_map (f := fun i => data[r * layout.row + i]?.getD 0)]
        by_cases hlt : k < acc.size
        · have hpref : ∀ (ys : List UInt8) (a : ByteArray) {m : Nat}, m < a.size →
              (ys.foldl (fun b v => b.push v) a)[m]! = a[m]! := by
            intro ys
            induction ys with
            | nil => intro _ _ _; rfl
            | cons y ys' ihy =>
              intro a m hm
              simp only [List.foldl_cons]
              rw [ihy _ (by rw [ByteArray.size_push]; omega), ba_getElem!_push_lt hm]
          rw [hpref _ _ hlt, haprev k (hasize ▸ hlt)]
        · have hj : k - acc.size < layout.columns * layout.colors := by
            rw [Nat.add_mul, Nat.one_mul] at hk; omega
          have hidx : k = acc.size + (k - acc.size) := by omega
          rw [hidx, hfold_push_get _ acc (k - acc.size)
              (by rw [List.length_map, List.length_range]; exact hj),
              getElem!_pos _ _ (by rw [List.length_map, List.length_range]; exact hj),
              List.getElem_map, List.getElem_range]
          have hkd : r * layout.row + (k - acc.size) < data.size := by
            rw [hdata_size]
            have : (r + 1) * layout.row ≤ numRows * layout.row := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hdk : data[r * layout.row + (k - acc.size)]?.getD 0 = data[r * layout.row + (k - acc.size)]! := by
            rw [getElem?_pos data _ hkd, Option.getD_some, getElem!_pos data _ hkd]
          rw [hdk]
          congr 1; omega
      have hpos_eq : r * layout.row + layout.row = (r + 1) * layout.row := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hpos_eq]
      exact ih (r + 1) _ (by omega) hnext_size hnext_eq
  simpa only [Nat.zero_mul] using
    hgo numRows 0 .empty (Nat.add_zero _) (by simp [ByteArray.size_empty]) (fun _ hi => by omega)

/-! ## 6. Top-level `Predictor.undo` invariants (ISO 32000-2 Clause 7.4.4.4, Table 10) -/

private theorem bad_layout_false {layout : Layout} (hrow : 0 < layout.row)
    (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    (decide (layout.row = 0) || ![1, 2, 4, 8, 16].contains layout.bitsPerComponent) = false := by
  have hrowb : decide (layout.row = 0) = false := by simp; omega
  have hcb : [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h <;> rw [h] <;> rfl
  simp only [hrowb, hcb, Bool.not_true, Bool.or_false]

private theorem not_bpc_mem_to_bool {b : Nat} (hb : b ∉ [1, 2, 4, 8, 16]) :
    [1, 2, 4, 8, 16].contains b = false := by
  have h1 : (b == 1) = false := beq_false_of_ne (fun h => hb (by simp [h]))
  have h2 : (b == 2) = false := beq_false_of_ne (fun h => hb (by simp [h]))
  have h4 : (b == 4) = false := beq_false_of_ne (fun h => hb (by simp [h]))
  have h8 : (b == 8) = false := beq_false_of_ne (fun h => hb (by simp [h]))
  have h16 : (b == 16) = false := beq_false_of_ne (fun h => hb (by simp [h]))
  change (match b == 1 with
    | true => true
    | false => match b == 2 with
      | true => true
      | false => match b == 4 with
        | true => true
        | false => match b == 8 with
          | true => true
          | false => match b == 16 with
            | true => true
            | false => false) = false
  rw [h1, h2, h4, h8, h16]

private theorem bpc_bool_to_mem {b : Nat} (hc : [1, 2, 4, 8, 16].contains b = true) :
    b ∈ [1, 2, 4, 8, 16] := by
  change (match b == 1 with
    | true => true
    | false => match b == 2 with
      | true => true
      | false => match b == 4 with
        | true => true
        | false => match b == 8 with
          | true => true
          | false => match b == 16 with
            | true => true
            | false => false) = true at hc
  by_cases h1 : b = 1
  · simp [h1]
  by_cases h2 : b = 2
  · simp [h2]
  by_cases h4 : b = 4
  · simp [h4]
  by_cases h8 : b = 8
  · simp [h8]
  by_cases h16 : b = 16
  · simp [h16]
  rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h4,
      beq_false_of_ne h8, beq_false_of_ne h16] at hc
  cases hc

/-- spec 070 FR5: predictor `1` (no prediction) is the exact identity on every input and layout. -/
theorem undo_one (layout : Layout) (data : ByteArray) :
    undo 1 layout data = .ok data := by
  simp [undo]

/-- spec 070 FR5: any predictor other than `1` rejects a zero-width row layout with `.data`. -/
theorem undo_error_of_row_zero {predictor : Nat} (layout : Layout) (data : ByteArray)
    (hp : predictor ≠ 1) (hrow : layout.row = 0) :
    undo predictor layout data = .error ⟨0, .data⟩ := by
  simp [undo, hp, hrow]

/-- spec 070 FR5: any predictor other than `1` rejects bit depths outside `{1, 2, 4, 8, 16}`. -/
theorem undo_error_of_bad_bpc {predictor : Nat} (layout : Layout) (data : ByteArray)
    (hp : predictor ≠ 1) (hb : layout.bitsPerComponent ∉ [1, 2, 4, 8, 16]) :
    undo predictor layout data = .error ⟨0, .data⟩ := by
  unfold undo
  simp only [hp, ↓reduceIte]
  have hnc := not_bpc_mem_to_bool hb
  simp only [hnc, Bool.not_false, Bool.or_true, ↓reduceIte]

/-- spec 070 FR5: predictor numbers other than `1`, `2`, and `≥ 10` are rejected with `.data`. -/
theorem undo_error_of_invalid_predictor {predictor : Nat} (layout : Layout) (data : ByteArray)
    (hp1 : predictor ≠ 1) (hp2 : predictor ≠ 2) (hp10 : predictor < 10) :
    undo predictor layout data = .error ⟨0, .data⟩ := by
  unfold undo
  simp only [hp1, hp2, show ¬(10 ≤ predictor) by omega, ↓reduceIte]
  split <;> rfl

/-- spec 070 FR5: every successful `undo` uses a valid predictor number (`1`, `2`, or `≥ 10`). -/
theorem undo_valid_predictor_of_ok {predictor : Nat} {layout : Layout} {data out : ByteArray}
    (h : undo predictor layout data = .ok out) :
    predictor = 1 ∨ predictor = 2 ∨ 10 ≤ predictor := by
  unfold undo at h
  split at h
  · exact .inl ‹_›
  · split at h
    · cases h
    · split at h
      · exact .inr (.inl ‹_›)
      · split at h
        · exact .inr (.inr ‹_›)
        · cases h

/-- spec 070 FR5: every successful non-identity `undo` has positive row width and valid bit depth. -/
theorem undo_valid_layout_of_ok {predictor : Nat} {layout : Layout} {data out : ByteArray}
    (hp : predictor ≠ 1) (h : undo predictor layout data = .ok out) :
    0 < layout.row ∧ layout.bitsPerComponent ∈ [1, 2, 4, 8, 16] := by
  unfold undo at h
  simp only [hp, ↓reduceIte] at h
  split at h
  · cases h
  · next hok =>
    rw [Bool.or_eq_true, not_or] at hok
    have hrow : 0 < layout.row := by
      have : layout.row ≠ 0 := fun hz => hok.1 (by simp [hz])
      omega
    have hcb : [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true := by
      cases hc : [1, 2, 4, 8, 16].contains layout.bitsPerComponent
      · exfalso; exact hok.2 (by rw [hc]; rfl)
      · rfl
    exact ⟨hrow, bpc_bool_to_mem hcb⟩

/-- spec 070 FR5, FR22: all PNG predictor numbers `≥ 10` (including Table 10 entries 10–15) behave
identically because each row carries its own filter-type byte. -/
theorem undo_png_independent {p₁ p₂ : Nat} (layout : Layout) (data : ByteArray)
    (h₁ : 10 ≤ p₁) (h₂ : 10 ≤ p₂) :
    undo p₁ layout data = undo p₂ layout data := by
  unfold undo
  have h1ne1 : p₁ ≠ 1 := by omega
  have h2ne1 : p₂ ≠ 1 := by omega
  have h1ne2 : p₁ ≠ 2 := by omega
  have h2ne2 : p₂ ≠ 2 := by omega
  simp [h1ne1, h2ne1, h1ne2, h2ne2, h₁, h₂]

/-- spec 070 FR5, FR22: TIFF predictor `2` never errors on any valid layout and produces an exact
whole number of rows. -/
theorem undo_tiff_ok_size (layout : Layout) (data : ByteArray)
    (hrow : 0 < layout.row) (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    ∃ out : ByteArray, undo 2 layout data = .ok out ∧
      out.size = ((data.size + layout.row - 1) / layout.row) * layout.row := by
  unfold undo
  have hbad := bad_layout_false hrow hb
  refine ⟨tiff layout data ((data.size + layout.row - 1) / layout.row) 0 .empty, ?_, ?_⟩
  · simp only [show (2 : Nat) ≠ 1 by decide, hbad, Bool.false_eq_true, ↓reduceIte]
  · simpa using tiff_size layout data ((data.size + layout.row - 1) / layout.row) 0 .empty hb

/-- spec 070 FR5, FR22: on row-aligned input (`layout.row ∣ data.size`), TIFF predictor `2`
preserves the exact byte length. -/
theorem undo_tiff_size_eq_of_dvd (layout : Layout) (data : ByteArray)
    (hrow : 0 < layout.row) (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16])
    (hdvd : layout.row ∣ data.size) :
    ∃ out : ByteArray, undo 2 layout data = .ok out ∧ out.size = data.size := by
  obtain ⟨out, hok, hsize⟩ := undo_tiff_ok_size layout data hrow hb
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨out, hok, ?_⟩
  rw [hsize, hk]
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add]
    have : (layout.row - 1) / layout.row = 0 := Nat.div_eq_of_lt (by omega)
    rw [this, Nat.zero_mul]
  | succ m =>
    have hdiv : (layout.row * (m + 1) + layout.row - 1) / layout.row = m + 1 := by
      have heq : layout.row * (m + 1) + layout.row - 1 = layout.row * (m + 1) + (layout.row - 1) := by
        omega
      rw [heq, Nat.mul_add_div hrow, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv, Nat.mul_comm]

/-- spec 070 FR5, FR22: TIFF predictor `2` output size satisfies
`data.size ≤ out.size < data.size + layout.row`. -/
theorem undo_tiff_size_bounds {layout : Layout} {data out : ByteArray}
    (h : undo 2 layout data = .ok out) :
    data.size ≤ out.size ∧ out.size < data.size + layout.row := by
  have ⟨hrow, hb⟩ := undo_valid_layout_of_ok (by decide) h
  obtain ⟨out', hok, hsize⟩ := undo_tiff_ok_size layout data hrow hb
  rw [h] at hok
  injection hok with heq
  subst heq
  rw [hsize]
  have hmod := Nat.div_add_mod (data.size + layout.row - 1) layout.row
  have hrem := Nat.mod_lt (data.size + layout.row - 1) hrow
  have hcomm : (data.size + layout.row - 1) / layout.row * layout.row =
      layout.row * ((data.size + layout.row - 1) / layout.row) := Nat.mul_comm _ _
  omega

/-- spec 070 FR5, FR22: PNG predictors `≥ 10` never increase byte length (`out.size ≤ data.size`),
and strictly shrink any non-empty input. -/
theorem undo_png_size_le {predictor : Nat} {layout : Layout} {data out : ByteArray}
    (hp : 10 ≤ predictor) (h : undo predictor layout data = .ok out) :
    out.size ≤ data.size ∧ (0 < data.size → out.size < data.size) := by
  unfold undo at h
  simp only [show predictor ≠ 1 by omega, show predictor ≠ 2 by omega, hp, ↓reduceIte] at h
  split at h
  · cases h
  · have ⟨_, hhi⟩ := png_size_bounds layout data (data.size + 1) 0 .empty out h
    refine ⟨by simpa using hhi, fun hpos => ?_⟩
    have hlt := png_size_lt_of_pos_lt layout data data.size 0 .empty out hpos h
    simpa using hlt

/-- spec 070 FR5, FR22: unified output-size bound across all predictors — no `Predictor.undo`
call can produce `data.size + max 1 layout.row` or more bytes. (Note: `Predictor.undo` itself does
not take a `Limits` argument; stream-level `Limits.data` rejection is enforced by the surrounding
stream filters in `Pdf.Filter.Decode`.) -/
theorem undo_size_bound {predictor : Nat} {layout : Layout} {data out : ByteArray}
    (h : undo predictor layout data = .ok out) :
    out.size < data.size + max 1 layout.row := by
  rcases undo_valid_predictor_of_ok h with rfl | rfl | hp
  · simp [undo] at h; subst h; omega
  · have ⟨_, hlt⟩ := undo_tiff_size_bounds h; omega
  · have ⟨hle, _⟩ := undo_png_size_le hp h; omega

/-- spec 070 FR5: every fault returned by `Predictor.undo` has wrong-kind `.data`. -/
theorem undo_error_wrong_is_data {predictor : Nat} {layout : Layout} {data : ByteArray}
    {f : Fault} (h : undo predictor layout data = .error f) :
    f.wrong = .data := by
  unfold undo at h
  split at h
  · cases h
  · split at h
    · simp only [Except.error.injEq] at h; subst h; rfl
    · split at h
      · cases h
      · split at h
        · exact (png_error_info layout data (data.size + 1) 0 .empty f h).1
        · simp only [Except.error.injEq] at h; subst h; rfl

/-- spec 070 FR5: on empty input, every valid predictor (`1`, `2`, or `≥ 10`) returns `.ok .empty`. -/
theorem undo_empty_of_valid {predictor : Nat} {layout : Layout}
    (hp : predictor = 1 ∨ predictor = 2 ∨ 10 ≤ predictor)
    (hrow : 0 < layout.row) (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    undo predictor layout .empty = .ok .empty := by
  rcases hp with rfl | rfl | h10
  · exact undo_one layout .empty
  · obtain ⟨out, hok, hsize⟩ := undo_tiff_ok_size layout .empty hrow hb
    rw [hok]
    congr 1
    apply ba_ext_getElem!
    · rw [hsize]; simp only [ByteArray.size_empty, Nat.zero_add]
      rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul]
    · intro i hi; rw [hsize] at hi; simp only [ByteArray.size_empty, Nat.zero_add] at hi
      rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul] at hi; omega
  · unfold undo
    have hbad := bad_layout_false hrow hb
    simp only [show predictor ≠ 1 by omega, show predictor ≠ 2 by omega, h10, hbad,
               Bool.false_eq_true, ↓reduceIte, png, ByteArray.size_empty, Nat.lt_irrefl]

/-- spec 070 FR5, FR22: top-level PNG predictor round-trip — for every predictor `≥ 10`, valid
layout, per-row filter assignment, and row-aligned `data`, `undo` exactly inverts `Encode.png`. -/
theorem undo_png_inverts_encode_png {predictor : Nat} (layout : Layout)
    (type : Nat → FilterType) (data : ByteArray)
    (hp : 10 ≤ predictor) (hrow : 0 < layout.row)
    (hb : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16])
    (hmult : data.size % layout.row = 0) :
    undo predictor layout (Encode.png layout type data) = .ok data := by
  unfold undo
  have hbad := bad_layout_false hrow hb
  simp only [show predictor ≠ 1 by omega, show predictor ≠ 2 by omega, hp, hbad,
             Bool.false_eq_true, ↓reduceIte]
  exact png_inverts_encode_png layout type data hrow hmult

/-- spec 070 FR5, FR22: top-level 8-bit TIFF predictor round-trip — `undo 2` exactly inverts
`Encode.tiff` on row-aligned 8-bit data. -/
theorem undo_tiff_inverts_encode_tiff_eight (layout : Layout) (data : ByteArray)
    (hb : layout.bitsPerComponent = 8) (hrow : 0 < layout.row)
    (hmult : data.size % layout.row = 0) :
    undo 2 layout (Encode.tiff layout data) = .ok data := by
  have hbmem : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16] := by rw [hb]; simp
  have hbad := bad_layout_false hrow hbmem
  have hrow_eq : layout.row = layout.columns * layout.colors := by
    unfold Layout.row; rw [hb]; omega
  have hdata_size : data.size = (data.size / layout.row) * layout.row := by
    have hdm := Nat.div_add_mod data.size layout.row
    rw [Nat.mul_comm] at hdm
    omega
  have henc_size : (Encode.tiff layout data).size = data.size := by
    have hstep_sz : ∀ (r : Nat),
        (((List.range (layout.columns * layout.colors)).map fun i =>
          if i < layout.colors then component data (r * layout.row) (i * 8) 8
          else (component data (r * layout.row) (i * 8) 8 + 2 ^ 8 -
                component data (r * layout.row) ((i - layout.colors) * 8) 8) % 2 ^ 8).foldl
          (init := ({} : Encode.Bits)) (fun all value => all.add 8 value)).all.size = layout.row := by
      intro r
      rw [bits_foldl_eight]
      have hlen : ∀ (xs : List Nat) (o : ByteArray),
          (xs.foldl (fun a v => a.push v.toUInt8) o).size = o.size + xs.length := by
        intro xs o
        induction xs generalizing o with
        | nil => simp
        | cons x rest ih =>
          simp only [List.foldl_cons, List.length_cons]
          rw [ih, ByteArray.size_push]; omega
      rw [hlen, List.length_map, List.length_range, hrow_eq]
      exact Nat.zero_add _
    have hpref : ∀ k, ((List.range k).foldl (init := .empty) fun output row =>
        let differences := (List.range (layout.columns * layout.colors)).map fun i =>
          if i < layout.colors then component data (row * layout.row) (i * 8) 8
          else (component data (row * layout.row) (i * 8) 8 + 2 ^ 8 -
                component data (row * layout.row) ((i - layout.colors) * 8) 8) % 2 ^ 8
        output ++ (differences.foldl (init := ({} : Encode.Bits)) fun all value => all.add 8 value).all).size =
        k * layout.row := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ByteArray.size_append, ih, hstep_sz, Nat.add_mul, Nat.one_mul]
    rw [show (Encode.tiff layout data).size = (data.size / layout.row) * layout.row by
      unfold Encode.tiff; simp only [hb]; exact hpref (data.size / layout.row)]
    exact hdata_size.symm
  have hrows : ((Encode.tiff layout data).size + layout.row - 1) / layout.row =
      data.size / layout.row := by
    rw [henc_size]
    cases hq : data.size / layout.row with
    | zero =>
      rw [hq, Nat.zero_mul] at hdata_size
      simp only [hdata_size, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    | succ m =>
      have hd : data.size = (m + 1) * layout.row := by rw [← hq]; exact hdata_size
      rw [hd]
      have heq : (m + 1) * layout.row + layout.row - 1 = layout.row * (m + 1) + (layout.row - 1) := by
        rw [Nat.mul_comm (m + 1) layout.row]; omega
      rw [heq, Nat.mul_add_div hrow, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  unfold undo
  simp only [show (2 : Nat) ≠ 1 by decide, hbad, Bool.false_eq_true, ↓reduceIte, hrows]
  exact congrArg Except.ok (tiff_inverts_encode_tiff_eight layout data hb hrow hmult)

end Pdf.Filter.Predictor
