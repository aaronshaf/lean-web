import Images.Png.Samples
import Images.Png.ScanlinesLaws

/-!
# Interlacing and serialization lose nothing (PNG 3 §4.6, §7.2, §8)

Each pixel is in the pass that the pattern of the text gives it, and the samples come back from the scanlines.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## The passes are those of the pattern -/

/-- Where a pass begins before its first step ends, which rows it has depends only on the rest of their number. -/
theorem steps_iff {start step y : Nat} (h : start < step) : (start ≤ y ∧ (y - start) % step = 0) ↔ y % step = start := by
  constructor
  · rintro ⟨hs, hm⟩
    have := Nat.div_add_mod (y - start) step
    rw [hm, Nat.add_zero] at this
    have hy : y = start + step * ((y - start) / step) := by omega
    rw [hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · intro hm
    have := Nat.div_add_mod y step
    have hy : y - start = step * (y / step) := by omega
    exact ⟨by omega, by rw [hy, Nat.mul_mod_right]⟩

theorem Pass.has_iff {p : Pass} (hr : p.row < p.rowStep) (hc : p.column < p.columnStep) (x y : Nat) :
    p.has x y = true ↔ y % p.rowStep = p.row ∧ x % p.columnStep = p.column := by
  rw [← steps_iff hr, ← steps_iff hc]
  simp only [Pass.has, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Every step of a pass divides 8, and a pass begins before its first step ends. -/
theorem adam7Passes_steps : ∀ p ∈ adam7Passes, p.row < p.rowStep ∧ p.column < p.columnStep ∧ p.rowStep ∣ 8 ∧ p.columnStep ∣ 8 := by
  decide

theorem Pass.has_mod {p : Pass} (hp : p ∈ adam7Passes) (x y : Nat) : p.has x y = p.has (x % 8) (y % 8) := by
  obtain ⟨hr, hc, hr8, hc8⟩ := adam7Passes_steps p hp
  rw [Bool.eq_iff_iff, has_iff hr hc, has_iff hr hc, Nat.mod_mod_of_dvd _ hr8, Nat.mod_mod_of_dvd _ hc8]

private theorem has_iff_pattern_of_8 : ∀ i : Fin adam7Passes.length, ∀ a : Fin 8, ∀ b : Fin 8,
    (adam7Passes[i].has a b = true ↔ adam7[b.val]![a.val]! = i.val + 1) := by decide

/-- spec 066 FR1: a pixel is in the pass that the pattern says, and in no other: \"The pass in which each pixel is transmitted (numbered from 1 to 7) is
defined by replicating the following 8-by-8 pattern over the entire image\" (§8.1). So the arrays of the code in §13.10 say the same as the pattern. -/
theorem has_iff_pattern (i : Nat) (hi : i < adam7Passes.length) (x y : Nat) :
    adam7Passes[i].has x y = true ↔ adam7[y % 8]![x % 8]! = i + 1 := by
  rw [Pass.has_mod (List.getElem_mem hi)]
  have hy := Nat.mod_lt y (by decide : 0 < 8)
  have hx := Nat.mod_lt x (by decide : 0 < 8)
  exact has_iff_pattern_of_8 ⟨i, hi⟩ ⟨x % 8, hx⟩ ⟨y % 8, hy⟩

/-- Every pixel is in a pass. -/
theorem Header.exists_pass (h : Header) (x y : Nat) : ∃ p ∈ h.passes, p.has x y = true := by
  unfold Header.passes
  split
  · have : ∀ a : Fin 8, ∀ b : Fin 8, ∃ p ∈ adam7Passes, p.has a b = true := by decide
    obtain ⟨p, hp, h⟩ := this ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
    exact ⟨p, hp, by rw [Pass.has_mod hp]; exact h⟩
  · refine ⟨nullPass, List.mem_singleton.2 rfl, ?_⟩
    simp only [Pass.has, nullPass, Nat.sub_zero, Nat.mod_one, Nat.zero_le, decide_true, Bool.and_self, beq_self_eq_true]

/-! ## The samples of a scanline -/

/-- The bit depths that there are. -/
def IsDepth (d : Nat) : Prop := d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16

theorem size_pushAll (byte : Nat → Nat) (more j : Nat) (out : ByteArray) : (pushAll byte more j out).size = out.size + more := by
  induction more generalizing j out with
  | zero => rfl
  | succ more ih => rw [pushAll, ih, ByteArray.size_push]; omega

theorem begins_pushAll (byte : Nat → Nat) (more j : Nat) (out : ByteArray) : Begins out (pushAll byte more j out) := by
  induction more generalizing j out with
  | zero => exact .refl _
  | succ more ih => exact (begins_push _ _).trans (ih ..)

theorem getElem!_pushAll (byte : Nat → Nat) (more j : Nat) (out : ByteArray) {k : Nat} (hk : k < more) :
    (pushAll byte more j out)[out.size + k]! = (byte (j + k)).toUInt8 := by
  induction more generalizing j out k with
  | zero => omega
  | succ more ih =>
    rw [pushAll]
    cases k with
    | zero =>
      rw [(begins_pushAll byte more (j + 1) (out.push _)).2 _ (by rw [ByteArray.size_push]; omega), Nat.add_zero, getElem!_push_size,
        Nat.add_zero]
    | succ k =>
      have := ih (j + 1) (out.push (byte j).toUInt8) (k := k) (by omega)
      rw [ByteArray.size_push] at this
      rw [show out.size + (k + 1) = out.size + 1 + k by omega, this, show j + 1 + k = j + (k + 1) by omega]

private theorem toNat_toUInt8 (n : Nat) : n.toUInt8.toNat = n % 256 := rfl

/-- A sample comes back from the bytes of its scanline. -/
theorem sampleAt_packed {d : Nat} (hd : IsDepth d) {s : Nat → Nat} (hs : ∀ k, s k < 2 ^ d) {data : ByteArray} {start bytes k : Nat}
    (hb : ∀ j < bytes, data[start + j]! = (packed d s j).toUInt8) (hk : (k + 1) * d ≤ 8 * bytes) : sampleAt d data start k = s k := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · have h0 := hs (k / 8 * 8); have h1 := hs (k / 8 * 8 + 1); have h2 := hs (k / 8 * 8 + 2); have h3 := hs (k / 8 * 8 + 3)
    have h4 := hs (k / 8 * 8 + 4); have h5 := hs (k / 8 * 8 + 5); have h6 := hs (k / 8 * 8 + 6); have h7 := hs (k / 8 * 8 + 7)
    rw [sampleAt, ite_eq_right (by decide), Nat.mul_one, hb (k / 8) (by omega), toNat_toUInt8]
    simp only [packed, packed.go, ite_eq_right (show ¬(1 = 16) by decide), Nat.div_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow,
      Nat.add_zero] at *
    have hm := Nat.mod_lt k (by decide : 0 < 8)
    have hk' : k = k / 8 * 8 + k % 8 := by omega
    generalize k / 8 = q at *
    generalize k % 8 = m at *
    subst hk'
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reducePow, Nat.add_zero] <;> omega
  · have h0 := hs (k / 4 * 4); have h1 := hs (k / 4 * 4 + 1); have h2 := hs (k / 4 * 4 + 2); have h3 := hs (k / 4 * 4 + 3)
    have hj : k * 2 / 8 = k / 4 := by omega
    rw [sampleAt, ite_eq_right (by decide), hj, hb (k / 4) (by omega), toNat_toUInt8]
    simp only [packed, packed.go, ite_eq_right (show ¬(2 = 16) by decide), Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow,
      Nat.add_zero] at *
    have hm := Nat.mod_lt k (by decide : 0 < 4)
    have hk' : k = k / 4 * 4 + k % 4 := by omega
    have hr : k * 2 % 8 = k % 4 * 2 := by omega
    rw [hr]
    generalize k / 4 = q at *
    generalize k % 4 = m at *
    subst hk'
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.add_zero] <;> omega
  · have h0 := hs (k / 2 * 2); have h1 := hs (k / 2 * 2 + 1)
    have hj : k * 4 / 8 = k / 2 := by omega
    rw [sampleAt, ite_eq_right (by decide), hj, hb (k / 2) (by omega), toNat_toUInt8]
    simp only [packed, packed.go, ite_eq_right (show ¬(4 = 16) by decide), Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow,
      Nat.add_zero] at *
    have hm := Nat.mod_lt k (by decide : 0 < 2)
    have hk' : k = k / 2 * 2 + k % 2 := by omega
    have hr : k * 4 % 8 = k % 2 * 4 := by omega
    rw [hr]
    generalize k / 2 = q at *
    generalize k % 2 = m at *
    subst hk'
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.add_zero] <;> omega
  · have h0 := hs k
    have hj : k * 8 / 8 = k := by omega
    have hr : k * 8 % 8 = 0 := by omega
    rw [sampleAt, ite_eq_right (by decide), hj, hr, hb k (by omega), toNat_toUInt8]
    simp only [packed, packed.go, ite_eq_right (show ¬(8 = 16) by decide), Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow,
      Nat.add_zero, Nat.mul_one] at *
    omega
  · have h0 := hs k
    have ha : 2 * k / 2 = k := by omega
    have hb' : (2 * k + 1) / 2 = k := by omega
    rw [sampleAt, ite_eq_left rfl, hb (2 * k) (by omega), Nat.add_assoc, hb (2 * k + 1) (by omega), toNat_toUInt8, toNat_toUInt8, packed, packed,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), ha, hb']
    simp only [Nat.reducePow] at h0
    omega

/-! ## Scanlines, and passes -/

variable {h : Header} {sample : (x y c : Nat) → Nat}

theorem size_writeRows (p : Pass) (more r : Nat) (out : ByteArray) :
    (h.writeRows sample p more r out).size = out.size + more * (h.reduced p).rowBytes := by
  induction more generalizing r out with
  | zero => rw [Header.writeRows]; omega
  | succ more ih => rw [Header.writeRows, ih, size_pushAll, Nat.succ_mul]; omega

theorem begins_writeRows (p : Pass) (more r : Nat) (out : ByteArray) : Begins out (h.writeRows sample p more r out) := by
  induction more generalizing r out with
  | zero => exact .refl _
  | succ more ih => exact (begins_pushAll ..).trans (ih ..)

theorem getElem!_writeRows (p : Pass) (more r : Nat) (out : ByteArray) {i j : Nat} (hi : i < more) (hj : j < (h.reduced p).rowBytes) :
    (h.writeRows sample p more r out)[out.size + i * (h.reduced p).rowBytes + j]! =
      (packed h.bitDepth (h.sampleOf sample p (r + i)) j).toUInt8 := by
  induction more generalizing r out i with
  | zero => omega
  | succ more ih =>
    rw [Header.writeRows]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [(begins_writeRows p more (r + 1) _).2 _ (by rw [size_pushAll]; omega), getElem!_pushAll _ _ _ _ hj, Nat.zero_add]
    | succ i =>
      have := ih (r + 1) (pushAll (packed h.bitDepth (h.sampleOf sample p r)) (h.reduced p).rowBytes 0 out) (i := i) (by omega)
      rw [size_pushAll] at this
      rw [Nat.succ_mul, show out.size + (i * (h.reduced p).rowBytes + (h.reduced p).rowBytes) + j =
        out.size + (h.reduced p).rowBytes + i * (h.reduced p).rowBytes + j by omega, this, show r + 1 + i = r + (i + 1) by omega]

theorem size_writePasses (passes : List Pass) (out : ByteArray) : (h.writePasses sample passes out).size = out.size + h.sizeOf passes := by
  induction passes generalizing out with
  | nil => rfl
  | cons p rest ih =>
    rw [Header.writePasses, ih, size_writeRows, Header.sizeOf, Header.sizeOf, List.map_cons, List.sum_cons]
    omega

theorem begins_writePasses (passes : List Pass) (out : ByteArray) : Begins out (h.writePasses sample passes out) := by
  induction passes generalizing out with
  | nil => exact .refl _
  | cons p rest ih => exact (begins_writeRows ..).trans (ih ..)

/-- spec 066 FR17: the scanlines of an image have the size that its header says. -/
theorem Header.size_scanlines (h : Header) (sample : (x y c : Nat) → Nat) : (h.scanlines sample).size = h.size := by
  rw [Header.scanlines, size_writePasses]
  exact Nat.zero_add _

/-- Where a counter stands that begins at `start`, below a limit. -/
private theorem step_lt {start step stop y : Nat} (hs : 0 < step) (hy : start ≤ y) (hy' : y < stop) :
    (y - start) / step < (stop - start + step - 1) / step := by
  rw [Nat.lt_div_iff_mul_lt hs]
  have := Nat.div_mul_le_self (y - start) step
  omega

/-- A counter that is within a pass is within the image. -/
private theorem lt_of_step {start step stop i : Nat} (h : i < (stop - start + step - 1) / step) : start + i * step < stop := by
  have hs : 0 < step := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [Nat.div_zero] at h
    omega
  have := (Nat.le_div_iff_mul_le hs).1 (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

/-- The steps of the passes of an image are no 0. -/
theorem Header.steps_pos (h : Header) : ∀ p ∈ h.passes, 0 < p.rowStep ∧ 0 < p.columnStep := by
  unfold Header.passes
  split
  · decide
  · decide

/-- What a pass says of a pixel that it has: its scanline and its place there, and that these lead back to the pixel. -/
theorem Pass.of_has {p : Pass} (hr : 0 < p.rowStep) (hc : 0 < p.columnStep) {x y : Nat} (hx : x < h.width) (hy : y < h.height)
    (hp : p.has x y = true) :
    (y - p.row) / p.rowStep < (h.reduced p).rows ∧ (x - p.column) / p.columnStep < p.width h.width ∧
    p.row + (y - p.row) / p.rowStep * p.rowStep = y ∧ p.column + (x - p.column) / p.columnStep * p.columnStep = x := by
  simp only [Pass.has, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  have hw : (x - p.column) / p.columnStep < p.width h.width := step_lt hc h3 hx
  have hh : (y - p.row) / p.rowStep < p.height h.height := step_lt hr h1 hy
  refine ⟨?_, hw, ?_, ?_⟩
  · rw [Header.reduced]
    dsimp only
    rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hw))]
    exact hh
  · rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]; omega
  · rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h4)]; omega

/-- The samples of a pixel are in its scanline. -/
theorem sample_writePasses (hd : IsDepth h.bitDepth) (hc : 0 < h.channels)
    (hs : ∀ x < h.width, ∀ y < h.height, ∀ c < h.channels, sample x y c < 2 ^ h.bitDepth) {x y c : Nat}
    (hx : x < h.width) (hy : y < h.height) (hc' : c < h.channels) {all : ByteArray} (passes : List Pass)
    (hp : ∀ p ∈ passes, 0 < p.rowStep ∧ 0 < p.columnStep) (he : ∃ p ∈ passes, p.has x y = true) (out : ByteArray)
    (ha : Begins (h.writePasses sample passes out) all) :
    sampleAt h.bitDepth all (h.placeIn x y passes out.size).1 ((h.placeIn x y passes out.size).2 * h.channels + c) = sample x y c := by
  induction passes generalizing out with
  | nil => obtain ⟨_, hm, _⟩ := he; cases hm
  | cons p rest ih =>
    rw [Header.placeIn]
    split
    · next hq =>
      obtain ⟨hr, hcs⟩ := hp p (List.mem_cons_self ..)
      obtain ⟨h1, h2, h3, h4⟩ := Pass.of_has (h := h) hr hcs hx hy hq
      dsimp only
      generalize hi : (y - p.row) / p.rowStep = i at *
      generalize hj : (x - p.column) / p.columnStep = j at *
      have hk : (j * h.channels + c) / h.channels = j := by
        rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hc', Nat.add_zero]
      have hk' : (j * h.channels + c) % h.channels = c := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
      have hb : ∀ b < (h.reduced p).rowBytes, all[out.size + i * (h.reduced p).rowBytes + b]! =
          (packed h.bitDepth (h.sampleOf sample p i) b).toUInt8 := by
        intro b hb
        have hlt : out.size + i * (h.reduced p).rowBytes + b < (h.writeRows sample p (h.reduced p).rows 0 out).size := by
          rw [size_writeRows]
          have : (i + 1) * (h.reduced p).rowBytes ≤ (h.reduced p).rows * (h.reduced p).rowBytes := Nat.mul_le_mul_right _ h1
          rw [Nat.succ_mul] at this
          omega
        rw [((begins_writePasses rest _).trans ha).2 _ hlt, getElem!_writeRows p _ 0 out h1 hb, Nat.zero_add]
      have hbound : ∀ k, h.sampleOf sample p i k < 2 ^ h.bitDepth := by
        intro k
        unfold Header.sampleOf
        dsimp only
        split
        · next hw =>
          have hi' : i < p.height h.height := by
            rw [Header.reduced] at h1
            dsimp only at h1
            split at h1
            · omega
            · exact h1
          exact hs _ (lt_of_step hw) _ (lt_of_step hi') _ (Nat.mod_lt _ hc)
        · exact Nat.two_pow_pos _
      rw [sampleAt_packed hd hbound hb]
      · rw [Header.sampleOf]
        dsimp only
        rw [hk, hk', ite_eq_left h2, h4, h3]
      · show (j * h.channels + c + 1) * h.bitDepth ≤ 8 * ((p.width h.width * (h.bitDepth * h.channels) + 7) / 8)
        have h5 : (j * h.channels + c + 1) * h.bitDepth ≤ p.width h.width * h.channels * h.bitDepth := by
          apply Nat.mul_le_mul_right
          have : (j + 1) * h.channels ≤ p.width h.width * h.channels := Nat.mul_le_mul_right _ h2
          rw [Nat.succ_mul] at this
          omega
        rw [Nat.mul_assoc, Nat.mul_comm h.channels] at h5
        omega
    · next hq =>
      have := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (by
          obtain ⟨q, hm, hh⟩ := he
          rcases List.mem_cons.1 hm with rfl | hm
          · exact absurd hh hq
          · exact ⟨q, hm, hh⟩)
        (h.writeRows sample p (h.reduced p).rows 0 out) ha
      rw [size_writeRows] at this
      exact this

/-- spec 066 FR17: every sample of an image comes back from its scanlines, interlaced or not, at every bit depth. -/
theorem Header.sample_scanlines (h : Header) (hd : IsDepth h.bitDepth) (hc : 0 < h.channels) {sample : (x y c : Nat) → Nat}
    (hs : ∀ x < h.width, ∀ y < h.height, ∀ c < h.channels, sample x y c < 2 ^ h.bitDepth) {x y c : Nat} (hx : x < h.width) (hy : y < h.height)
    (hc' : c < h.channels) : h.sample (h.scanlines sample) x y c = sample x y c :=
  sample_writePasses hd hc hs hx hy hc' h.passes h.steps_pos (h.exists_pass x y) .empty (.refl _)

end Images.Png
