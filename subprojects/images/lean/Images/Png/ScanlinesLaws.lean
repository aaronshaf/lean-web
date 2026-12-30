import Compression.Bytes
import Images.Png.Scanlines

/-!
# Filtering loses nothing (PNG 3 §4.6.3, §9)

Whatever filter types an encoder chooses, the scanlines come back from the filtered ones.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## Bytes that begin like others -/

/-- Whether some bytes begin with others. -/
def Begins (a b : ByteArray) : Prop := a.size ≤ b.size ∧ ∀ k < a.size, b[k]! = a[k]!

theorem Begins.refl (a : ByteArray) : Begins a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Begins.trans {a b c : ByteArray} (h : Begins a b) (h' : Begins b c) : Begins a c :=
  ⟨Nat.le_trans h.1 h'.1, fun k hk => (h'.2 k (Nat.lt_of_lt_of_le hk h.1)).trans (h.2 k hk)⟩

theorem getElem!_push_lt (a : ByteArray) (x : UInt8) {k : Nat} (h : k < a.size) : (a.push x)[k]! = a[k]! := by
  rw [← ByteArray.append_toByteArray_singleton, Compression.getElem!_append_left _ h]

theorem getElem!_push_size (a : ByteArray) (x : UInt8) : (a.push x)[a.size]! = x := by
  have h : 0 < [x].toByteArray.size := by rw [List.size_toByteArray]; exact Nat.one_pos
  have := Compression.getElem!_append_right a h
  rw [Nat.add_zero, ByteArray.append_toByteArray_singleton] at this
  rw [this]
  rfl

theorem begins_push (a : ByteArray) (x : UInt8) : Begins a (a.push x) :=
  ⟨by rw [ByteArray.size_push]; omega, fun _ hk => getElem!_push_lt a x hk⟩

/-- The first bytes of some, and one more. -/
theorem extract_push {a : ByteArray} {n : Nat} (h : n < a.size) : (a.extract 0 n).push a[n]! = a.extract 0 (n + 1) := by
  have h1 : (a.extract n (n + 1)) = [a[n]!].toByteArray := by
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract, List.size_toByteArray, List.length_singleton]; omega
    · intro i hi hi'
      rw [List.size_toByteArray, List.length_singleton] at hi'
      have : i = 0 := by omega
      subst this
      rw [ByteArray.getElem_extract]
      simp only [Nat.add_zero]
      rw [← getElem!_pos a n h]
      rfl
  rw [← ByteArray.append_toByteArray_singleton, ← h1, ByteArray.extract_append_extract]
  rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]

/-! ## One scanline -/

variable {type : FilterType} {pixelBytes rowBytes : Nat} {isFirst : Bool} {data : ByteArray}

theorem size_filterRow (more i n : Nat) (out : ByteArray) :
    (filterRow type pixelBytes rowBytes isFirst data more i n out).size = out.size + more := by
  induction more generalizing i n out with
  | zero => rfl
  | succ more ih => rw [filterRow, ih, ByteArray.size_push]; omega

theorem begins_filterRow (more i n : Nat) (out : ByteArray) :
    Begins out (filterRow type pixelBytes rowBytes isFirst data more i n out) := by
  induction more generalizing i n out with
  | zero => exact .refl _
  | succ more ih => exact (begins_push _ _).trans (ih ..)

/-- The bytes beside one are the same where only the ones before it are there yet. -/
theorem beside_extract {n i : Nat} (hn : n ≤ data.size) (hp : 0 < pixelBytes) (hr : 0 < rowBytes) (hi : i ≤ n)
    (hf : isFirst = false → rowBytes + i ≤ n) :
    left pixelBytes (data.extract 0 n) n i = left pixelBytes data n i ∧
    above rowBytes isFirst (data.extract 0 n) n = above rowBytes isFirst data n ∧
    corner pixelBytes rowBytes isFirst (data.extract 0 n) n i = corner pixelBytes rowBytes isFirst data n i := by
  have get {m : Nat} (hm : m < n) : (data.extract 0 n)[m]! = data[m]! := by
    have := Compression.getElem!_extract data (start := 0) (stop := n) (i := m) (by omega) hn
    rwa [Nat.zero_add] at this
  refine ⟨?_, ?_, ?_⟩
  · unfold left
    split
    · rfl
    · exact get (by omega)
  · unfold above
    cases isFirst
    · exact get (by have := hf rfl; omega)
    · rfl
  · unfold corner
    cases isFirst
    · have := hf rfl
      simp only [Bool.false_or, decide_eq_true_eq]
      split
      · rfl
      · exact get (by omega)
    · rfl

/-- A scanline comes back from its filtered bytes, wherever these stand. -/
theorem reconRow_filterRow (hp : 0 < pixelBytes) {all : ByteArray} (more i n : Nat) (out : ByteArray) (hr : i + more = rowBytes)
    (hn : n + more ≤ data.size) (hi : i ≤ n) (hf : isFirst = false → rowBytes + i ≤ n)
    (ha : Begins (filterRow type pixelBytes rowBytes isFirst data more i n out) all) :
    reconRow type pixelBytes rowBytes isFirst all more i out.size (data.extract 0 n) = data.extract 0 (n + more) := by
  induction more generalizing i n out with
  | zero => rfl
  | succ more ih =>
    rw [filterRow] at ha
    have hs : (data.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
    have hb := (begins_filterRow more (i + 1) (n + 1) (out.push _)).trans ha |>.2 out.size (by rw [ByteArray.size_push]; omega)
    rw [getElem!_push_size] at hb
    obtain ⟨h1, h2, h3⟩ := beside_extract (isFirst := isFirst) (show n ≤ data.size by omega) hp (show 0 < rowBytes by omega) hi hf
    rw [reconRow]
    simp only [hs, hb, h1, h2, h3, FilterType.recon_filt]
    rw [extract_push (by omega)]
    have := ih (i + 1) (n + 1) (out.push _) (by omega) (by omega) (by omega) (by intro h; have := hf h; omega) ha
    rw [ByteArray.size_push] at this
    rw [this]
    congr 1
    omega

/-! ## The scanlines of a reduced image, and all of them -/

variable {types : Nat → FilterType}

theorem begins_filterRows (rows : Nat) (isFirst : Bool) (n : Nat) (out : ByteArray) :
    Begins out (filterRows types pixelBytes rowBytes data rows isFirst n out) := by
  induction rows generalizing isFirst n out with
  | zero => exact .refl _
  | succ rows ih => exact ((begins_push _ _).trans (begins_filterRow ..)).trans (ih ..)

theorem size_filterRows (rows : Nat) (isFirst : Bool) (n : Nat) (out : ByteArray) :
    (filterRows types pixelBytes rowBytes data rows isFirst n out).size = out.size + rows * (rowBytes + 1) := by
  induction rows generalizing isFirst n out with
  | zero => rw [filterRows]; omega
  | succ rows ih => rw [filterRows, ih, size_filterRow, ByteArray.size_push, Nat.succ_mul]; omega

theorem of?_number (type : FilterType) : FilterType.of? type.number.toUInt8.toNat = some type := by cases type <;> rfl

theorem reconRows_filterRows (hp : 0 < pixelBytes) {all : ByteArray} (rows : Nat) (isFirst : Bool) (n : Nat) (out : ByteArray)
    (hn : n + rows * rowBytes ≤ data.size) (hf : isFirst = false → rowBytes ≤ n)
    (ha : Begins (filterRows types pixelBytes rowBytes data rows isFirst n out) all) :
    reconRows pixelBytes rowBytes all rows isFirst out.size (data.extract 0 n) =
      (data.extract 0 (n + rows * rowBytes), .done, out.size + rows * (rowBytes + 1)) := by
  induction rows generalizing isFirst n out with
  | zero => rw [reconRows, Nat.zero_mul, Nat.zero_mul]; rfl
  | succ rows ih =>
    rw [Nat.succ_mul] at hn
    have hr := (begins_filterRows (types := types) (pixelBytes := pixelBytes) (rowBytes := rowBytes) (data := data) rows false
      (n + rowBytes) (filterRow (types n) pixelBytes rowBytes isFirst data rowBytes 0 n (out.push (types n).number.toUInt8))).trans ha
    have hs := size_filterRow (type := types n) (pixelBytes := pixelBytes) (rowBytes := rowBytes) (isFirst := isFirst) (data := data)
      rowBytes 0 n (out.push (types n).number.toUInt8)
    rw [ByteArray.size_push] at hs
    have ht := (begins_filterRow (type := types n) (pixelBytes := pixelBytes) (rowBytes := rowBytes) (isFirst := isFirst) (data := data)
      rowBytes 0 n (out.push (types n).number.toUInt8)).trans hr |>.2 out.size (by rw [ByteArray.size_push]; omega)
    rw [getElem!_push_size] at ht
    have hrow := reconRow_filterRow hp rowBytes 0 n (out.push (types n).number.toUInt8) (by omega) (by omega) (Nat.zero_le _)
      (by intro h; have := hf h; omega) hr
    rw [ByteArray.size_push] at hrow
    have hsize : out.size + 1 + rowBytes ≤ all.size := by have := hr.1; omega
    rw [reconRows, ite_eq_left hsize, ht, of?_number]
    simp only [hrow]
    have := ih false (n + rowBytes) _ (by omega) (by omega) ha
    rw [hs] at this
    rw [this, Nat.succ_mul, Nat.succ_mul]
    congr 2 <;> omega

theorem begins_filterPasses (passes : List Reduced) (n : Nat) (out : ByteArray) :
    Begins out (filterPasses types pixelBytes data passes n out) := by
  induction passes generalizing n out with
  | nil => exact .refl _
  | cons r rest ih => exact (begins_filterRows ..).trans (ih ..)

theorem reconPasses_filterPasses (hp : 0 < pixelBytes) {all : ByteArray} (passes : List Reduced) (n : Nat) (out : ByteArray)
    (hn : n + (passes.map fun r => r.rows * r.rowBytes).sum ≤ data.size)
    (ha : Begins (filterPasses types pixelBytes data passes n out) all) :
    reconPasses pixelBytes all passes out.size (data.extract 0 n) =
      (data.extract 0 (n + (passes.map fun r => r.rows * r.rowBytes).sum), .done) := by
  induction passes generalizing n out with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, List.sum_cons] at hn ⊢
    rw [filterPasses] at ha
    have hr := (begins_filterPasses (types := types) (pixelBytes := pixelBytes) (data := data) rest (n + r.rows * r.rowBytes) _).trans ha
    rw [reconPasses, reconRows_filterRows hp r.rows true n out (by omega) (by intro h; cases h) hr]
    have := ih (n + r.rows * r.rowBytes) _ (by omega) ha
    rw [size_filterRows] at this
    simp only [this, Nat.add_assoc]

/-- spec 066 FR17: the scanlines of an image come back from the filtered ones, whichever filter types were chosen. "This allows the decompressed
data to be reverse-filtered in order to obtain the original data." (§4.6.3) -/
theorem Header.reconstruct_filter (h : Header) (types : Nat → FilterType) {data : ByteArray} (hd : data.size = h.size)
    (hp : 0 < h.bitsPerPixel) : h.reconstruct (h.filter types data) = (data, .done) := by
  have hs : ((h.passes.map h.reduced).map fun r => r.rows * r.rowBytes).sum = data.size := by
    rw [hd, List.map_map]; rfl
  have := reconPasses_filterPasses (types := types) (pixelBytes := h.pixelBytes) (data := data)
    (by unfold Header.pixelBytes; omega) (h.passes.map h.reduced) 0 .empty (by omega) (.refl _)
  rw [hs, Nat.zero_add, ByteArray.extract_zero_size, ByteArray.extract_same] at this
  exact this

end Images.Png
