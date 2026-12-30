import Images.Png.Reference
import Images.Png.SamplesLaws

/-!
# A reference image comes back from its PNG image (PNG 3 §4.2, §4.4, §12.4)

First that every way to scale samples up can be undone, then that every transformation can.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## Samples get more bits, and lose them again (§12.4) -/

theorem two_pow_split {d D : Nat} (h : d ≤ D) : 2 ^ D = 2 ^ d * 2 ^ (D - d) := by rw [← Nat.pow_add]; congr 1; omega

/-- The linear equation keeps the high bits. -/
theorem scale_bounds {s d D : Nat} (hs : s < 2 ^ d) (hd : 0 < d) (h : d ≤ D) :
    s * 2 ^ (D - d) ≤ scale s (2 ^ d - 1) (2 ^ D - 1) ∧ scale s (2 ^ d - 1) (2 ^ D - 1) < (s + 1) * 2 ^ (D - d) := by
  have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hd
  have hP : 0 < 2 ^ (D - d) := Nat.two_pow_pos _
  unfold scale
  rw [two_pow_split h]
  generalize 2 ^ (D - d) = P at *
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ d = a + 1 := ⟨2 ^ d - 1, by omega⟩
  rw [ha] at hs h2 ⊢
  rw [Nat.add_sub_cancel]
  have ha' : 0 < 2 * a := by omega
  have e : (a + 1) * P - 1 = a * P + (P - 1) := by rw [Nat.succ_mul]; omega
  rw [e]
  have hsP : s * (P - 1) ≤ a * (P - 1) := Nat.mul_le_mul_right _ (by omega)
  have hP' : a * (P - 1) + a = a * P := by rw [← Nat.mul_succ]; congr 1; omega
  constructor
  · rw [Nat.le_div_iff_mul_le ha']
    have : 2 * s * (a * P + (P - 1)) = s * P * (2 * a) + 2 * (s * (P - 1)) := by grind
    omega
  · rw [Nat.div_lt_iff_lt_mul ha']
    have : 2 * s * (a * P + (P - 1)) = s * P * (2 * a) + 2 * (s * (P - 1)) := by grind
    have : (s + 1) * P * (2 * a) = s * P * (2 * a) + 2 * (a * P) := by grind
    omega

/-- What left bit replication computes: the bits of the sample again and again, at least as many as are wanted, without those that are too many. -/
theorem replicateBits_eq {s d : Nat} (to : Nat) (hd : 0 < d) :
    ∃ bits value, to ≤ bits ∧ d ≤ bits ∧ (2 ^ d - 1) * value = s * (2 ^ bits - 1) ∧ replicateBits s d to = value / 2 ^ (bits - to) := by
  have go : ∀ more value bits, d ≤ bits → to ≤ bits + more → (2 ^ d - 1) * value = s * (2 ^ bits - 1) →
      ∃ bits' value', to ≤ bits' ∧ d ≤ bits' ∧ (2 ^ d - 1) * value' = s * (2 ^ bits' - 1) ∧ replicateBits.go s d to value bits more = value' / 2 ^ (bits' - to) := by
    intro more
    induction more with
    | zero => intro value bits h1 h2 h3; exact ⟨bits, value, by omega, h1, h3, rfl⟩
    | succ more ih =>
      intro value bits h1 h2 h3
      rw [replicateBits.go]
      split
      · exact ⟨bits, value, ‹_›, h1, h3, rfl⟩
      · refine ih _ _ (by omega) (by omega) ?_
        have hb := Nat.two_pow_pos bits
        have hd' := Nat.two_pow_pos d
        rw [Nat.pow_add]
        generalize 2 ^ d = q at *
        generalize 2 ^ bits = B at *
        obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
        rw [Nat.add_sub_cancel] at h3 ⊢
        rw [Nat.add_sub_cancel] at h3
        have : (b + 1) * (a + 1) - 1 = b * (a + 1) + a := by rw [Nat.succ_mul]; omega
        rw [this]
        have : a * (value * (a + 1) + s) = a * value * (a + 1) + a * s := by grind
        rw [this, h3]
        grind
  exact go to s d (Nat.le_refl _) (by omega) (Nat.mul_comm ..)

/-- Left bit replication keeps the high bits. -/
theorem replicateBits_bounds {s d D : Nat} (hs : s < 2 ^ d) (hd : 0 < d) (h : d ≤ D) :
    s * 2 ^ (D - d) ≤ replicateBits s d D ∧ replicateBits s d D < (s + 1) * 2 ^ (D - d) := by
  obtain ⟨bits, value, h1, h2, h3, h4⟩ := replicateBits_eq (s := s) D hd
  rw [h4]
  have hM : 2 ^ bits = 2 ^ d * (2 ^ (D - d) * 2 ^ (bits - D)) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hd2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hd
  have hP := Nat.two_pow_pos (D - d)
  have hN := Nat.two_pow_pos (bits - D)
  rw [hM] at h3
  generalize 2 ^ (D - d) = P at *
  generalize 2 ^ (bits - D) = N at *
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ d = a + 1 := ⟨2 ^ d - 1, by omega⟩
  rw [ha, Nat.add_sub_cancel] at h3
  have ha0 : 0 < a := by omega
  have hsa : s ≤ a := by omega
  have hPN : 0 < P * N := Nat.mul_pos hP hN
  have e : (a + 1) * (P * N) - 1 = a * (P * N) + (P * N - 1) := by rw [Nat.succ_mul]; omega
  rw [e] at h3
  have e3 : s * (a * (P * N) + (P * N - 1)) = a * (s * P * N) + s * (P * N - 1) := by grind
  constructor
  · rw [Nat.le_div_iff_mul_le hN]
    apply Nat.le_of_mul_le_mul_left _ ha0
    rw [h3, e3]
    exact Nat.le_add_right ..
  · rw [Nat.div_lt_iff_lt_mul hN]
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [h3, e3]
    have h5 : s * (P * N - 1) ≤ a * (P * N - 1) := Nat.mul_le_mul_right _ hsa
    have h6 : a * (P * N - 1) + a = a * (P * N) := by rw [← Nat.mul_succ]; congr 1; omega
    have h7 : a * ((s + 1) * P * N) = a * (s * P * N) + a * (P * N) := by grind
    omega

/-- spec 066 FR1: the example of the text gives a value "which matches the value computed by the linear equation. Left bit replication usually gives the same value as linear scaling, and is never off by more than one." (§12.4) -/
theorem replicateBits_near_scale {s d : Nat} (D : Nat) (hs : s < 2 ^ d) (hd : 0 < d) :
    replicateBits s d D ≤ scale s (2 ^ d - 1) (2 ^ D - 1) + 1 ∧ scale s (2 ^ d - 1) (2 ^ D - 1) ≤ replicateBits s d D + 1 := by
  obtain ⟨bits, value, h1, h2, h3, h4⟩ := replicateBits_eq (s := s) D hd
  rw [h4]
  unfold scale
  have hM : 2 ^ bits = 2 ^ D * 2 ^ (bits - D) := by rw [← Nat.pow_add]; congr 1; omega
  have hd2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hd
  have hQ := Nat.two_pow_pos D
  have hN := Nat.two_pow_pos (bits - D)
  rw [hM] at h3
  generalize 2 ^ D = Q at *
  generalize 2 ^ (bits - D) = N at *
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ d = a + 1 := ⟨2 ^ d - 1, by omega⟩
  rw [ha, Nat.add_sub_cancel] at h3 ⊢
  have ha' : 0 < 2 * a := by omega
  -- What both divisions leave, times the other divisor.
  have r1 := Nat.div_mul_le_self value N
  have r2 := Nat.lt_div_mul_add (a := value) hN
  have l1 := Nat.div_mul_le_self (2 * s * (Q - 1) + a) (2 * a)
  have l2 := Nat.lt_div_mul_add (a := 2 * s * (Q - 1) + a) ha'
  generalize value / N = r at *
  generalize (2 * s * (Q - 1) + a) / (2 * a) = l at *
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at l1 l2
  have e : (q + 1) * (n + 1) - 1 = q * (n + 1) + n := by rw [Nat.succ_mul]; omega
  rw [e] at h3
  have r1' := Nat.mul_le_mul_left a r1
  have r2' := Nat.mul_le_mul_left a (Nat.succ_le_of_lt r2)
  have l1' := Nat.mul_le_mul_right (n + 1) l1
  have l2' := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt l2)
  have hsa : s ≤ a := by omega
  have hsn : s * n ≤ a * n := Nat.mul_le_mul_right _ hsa
  have w : a * (r * (n + 1)) = r * (a * (n + 1)) := by grind
  have w2 : a * (value + 1) = a * value + a := Nat.mul_succ ..
  have x : s * (q * (n + 1) + n) = s * q * (n + 1) + s * n := by grind
  have y : (2 * s * q + a) * (n + 1) = 2 * (s * q * (n + 1)) + a * (n + 1) := by grind
  have z : l * (2 * a) * (n + 1) = 2 * (l * (a * (n + 1))) := by grind
  have z2 : (l * (2 * a) + 2 * a) * (n + 1) = 2 * (l * (a * (n + 1))) + 2 * (a * (n + 1)) := by grind
  have y2 : (2 * s * q + a).succ * (n + 1) = 2 * (s * q * (n + 1)) + a * (n + 1) + (n + 1) := by grind
  have w3 : a * (r * (n + 1) + (n + 1)) = r * (a * (n + 1)) + a * (n + 1) := by grind
  have v : a * (n + 1) = a * n + a := Nat.mul_succ ..
  rw [w, h3, x] at r1'
  rw [w3] at r2'
  rw [y, z] at l1'
  rw [y2, z2] at l2'
  have r2'' : s * q * (n + 1) + s * n + a ≤ r * (a * (n + 1)) + a * (n + 1) := by
    have : a * value.succ = a * value + a := Nat.mul_succ ..
    rw [this, h3, x] at r2'; exact r2'
  constructor
  · apply Nat.le_of_not_lt
    intro hlt
    have : (l + 2) * (a * (n + 1)) ≤ r * (a * (n + 1)) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul] at this
    omega
  · apply Nat.le_of_not_lt
    intro hlt
    have : (r + 2) * (a * (n + 1)) ≤ l * (a * (n + 1)) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul] at this
    omega

/-- Every way keeps the high bits. -/
theorem Scaling.up_bounds (m : Scaling) {s d D : Nat} (hs : s < 2 ^ d) (hd : 0 < d) (h : d ≤ D) :
    s * 2 ^ (D - d) ≤ m.up s d D ∧ m.up s d D < (s + 1) * 2 ^ (D - d) := by
  cases m
  · exact scale_bounds hs hd h
  · exact replicateBits_bounds hs hd h
  · have := Nat.two_pow_pos (D - d)
    exact ⟨Nat.le_refl _, by show s * 2 ^ (D - d) < _; rw [Nat.succ_mul]; omega⟩

/-- spec 066 FR1: "This allows decoders to recover the original data by shifting right." (§12.4) -/
theorem Scaling.down_up (m : Scaling) {s d D : Nat} (hs : s < 2 ^ d) (hd : 0 < d) (h : d ≤ D) : shiftDown (m.up s d D) D d = s :=
  let ⟨h1, h2⟩ := m.up_bounds hs hd h
  Nat.div_eq_of_lt_le h1 h2

theorem Scaling.up_lt (m : Scaling) {s d D : Nat} (hs : s < 2 ^ d) (hd : 0 < d) (h : d ≤ D) : m.up s d D < 2 ^ D := by
  refine Nat.lt_of_lt_of_le (m.up_bounds hs hd h).2 ?_
  rw [two_pow_split h]
  exact Nat.mul_le_mul_right _ hs

theorem Scaling.up_inj (m : Scaling) {s t d D : Nat} (hs : s < 2 ^ d) (ht : t < 2 ^ d) (hd : 0 < d) (h : d ≤ D) : m.up s d D = m.up t d D ↔ s = t :=
  ⟨fun e => by rw [← m.down_up hs hd h, e, m.down_up ht hd h], fun e => by rw [e]⟩

/-! ## Images come back (§4.4) -/

/-- What a reference image is: with depths from 1 to 16 and samples that have no more bits (§4.2). -/
structure Reference.IsWellFormed (r : Reference) : Prop where
  red : 0 < r.red
  green : 0 < r.green
  blue : 0 < r.blue
  alpha : ∀ d, r.alpha = some d → 0 < d
  samples : ∀ x < r.width, ∀ y < r.height, (r.pixel x y).red < 2 ^ r.red ∧ (r.pixel x y).green < 2 ^ r.green ∧ (r.pixel x y).blue < 2 ^ r.blue ∧
    ∀ d, r.alpha = some d → (r.pixel x y).alpha < 2 ^ d

theorem Reference.mem_places {r : Reference} {x y : Nat} : (x, y) ∈ r.places ↔ x < r.width ∧ y < r.height := by
  simp only [places, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨y', hy, x', hx, rfl, rfl⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩; exact ⟨y, hy, x, hx, rfl, rfl⟩

theorem Reference.all_iff {r : Reference} {p : Nat → Nat → Bool} : r.all p = true ↔ ∀ x < r.width, ∀ y < r.height, p x y = true := by
  rw [Reference.all, List.all_eq_true]
  constructor
  · intro h x hx y hy; exact h (x, y) (mem_places.2 ⟨hx, hy⟩)
  · rintro h ⟨x, y⟩ hm; obtain ⟨hx, hy⟩ := mem_places.1 hm; exact h x hx y hy

theorem isDepth_of_mem {type : ImageType} {d : Nat} (h : type.bitDepths.contains d = true) : IsDepth d := by
  rw [List.contains_eq_mem, decide_eq_true_eq] at h
  cases type <;> simp only [ImageType.bitDepths, List.mem_cons, List.not_mem_nil, or_false] at h <;> unfold IsDepth <;> omega

/-- The opacity of a pixel, by its alpha sample. -/
theorem opacity_of {n m : Nat} (h : 0 < m) : (n = m → ((n : Rat) / (m : Nat)) = 1) ∧ (n = 0 → ((n : Rat) / (m : Nat)) = 0) := by
  constructor
  · rintro rfl
    have : (n : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast h)
    rw [Rat.div_def, Rat.mul_inv_cancel _ this]
  · rintro rfl
    simp [Rat.div_def]

theorem most_pos {d : Nat} (h : 0 < d) : 0 < 2 ^ d - 1 := by
  have : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) h
  omega

/-- What an alpha channel says after it was scaled. -/
theorem alpha_back {r : Reference} (hr : r.IsWellFormed) (m : Scaling) {D x y : Nat} (hD : 0 < D) (hx : x < r.width) (hy : y < r.height)
    (h : r.alpha.all (· ≤ D) = true) :
    let up := match r.alpha with | none => 2 ^ D - 1 | some own => m.forAlpha.up (r.pixel x y).alpha own D
    up < 2 ^ D ∧ ((shiftDown up D (r.alpha.getD D) : Nat) : Rat) / (2 ^ r.alpha.getD D - 1 : Nat) = r.opacity x y := by
  cases ha : r.alpha with
  | none =>
    simp only [Option.getD_none, Reference.opacity, ha]
    refine ⟨by have := Nat.two_pow_pos D; omega, ?_⟩
    rw [shiftDown, Nat.sub_self, Nat.pow_zero, Nat.div_one]
    exact (opacity_of (most_pos hD)).1 rfl
  | some d =>
    rw [ha] at h
    simp only [Option.all_some, decide_eq_true_eq] at h
    have hs := (hr.samples x hx y hy).2.2.2 d ha
    simp only [Option.getD_some, Reference.opacity, ha]
    exact ⟨m.forAlpha.up_lt hs (hr.alpha d ha) h, by rw [m.forAlpha.down_up hs (hr.alpha d ha) h]⟩


/-- Only the samples that a pixel has matter. -/
theorem Image.pixelOf_congr (image : Image) {s t : Nat → Nat} (h : ∀ k < image.header.channels, s k = t k) : image.pixelOf s = image.pixelOf t := by
  obtain ⟨⟨_, _, type, _, _⟩, _, _, _⟩ := image
  replace h : ∀ k < type.samples.length, s k = t k := h
  cases type <;> unfold pixelOf <;> dsimp only
  · rw [h 0 (by decide)]
  · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · rw [h 0 (by decide)]
  · rw [h 0 (by decide), h 1 (by decide)]
  · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem channels_pos (h : Header) : 0 < h.channels := by unfold Header.channels; cases h.type <;> decide

/-- The pixels of an image whose scanlines were made from samples. -/
theorem Image.pixel_scanlines (header : Header) (palette : Array PLTE.Entry) (transparency : Option tRNS) {f : Nat → Nat → Nat → Nat} (hd : IsDepth header.bitDepth)
    (hs : ∀ x < header.width, ∀ y < header.height, ∀ c < header.channels, f x y c < 2 ^ header.bitDepth) {x y : Nat} (hx : x < header.width)
    (hy : y < header.height) :
    (Image.mk header palette transparency (header.scanlines f)).pixel x y = (Image.mk header palette transparency (header.scanlines f)).pixelOf (f x y) :=
  Image.pixelOf_congr _ fun _ hk => header.sample_scanlines hd (channels_pos header) hs hx hy hk

theorem reference_truecolorWithAlpha {r : Reference} (hr : r.IsWellFormed) {D : Nat} {i : Bool} {m : Scaling} {e : Represented}
    (he : r.represent ⟨.truecolorWithAlpha, D, i, m⟩ = some e) : (e.image.reference e.depths).Equivalent r := by
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : ImageType.truecolorWithAlpha.bitDepths.contains D = true := by simpa using hb
    have hd := isDepth_of_mem hb
    have hD : 0 < D := by unfold IsDepth at hd; omega
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx y hy
      obtain ⟨s1, s2, s3, -⟩ := hr.samples x hx y hy
      have a := (alpha_back hr m hD hx hy h4).2
      unfold Reference.opacity Image.reference Header.original
      dsimp only
      rw [Image.pixel_scanlines _ _ _ hd ?_ hx hy]
      · exact ⟨m.down_up s1 hr.red h1, m.down_up s2 hr.green h2, m.down_up s3 hr.blue h3, a⟩
      · intro x hx y hy k hk
        obtain ⟨s1, s2, s3, -⟩ := hr.samples x hx y hy
        have a := (alpha_back hr m hD hx hy h4).1
        replace hk : k < 4 := hk
        show _ < 2 ^ D
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact m.up_lt s1 hr.red h1
        · exact m.up_lt s2 hr.green h2
        · exact m.up_lt s3 hr.blue h3
        · exact a
    · cases he

theorem reference_greyscaleWithAlpha {r : Reference} (hr : r.IsWellFormed) {D : Nat} {i : Bool} {m : Scaling} {e : Represented}
    (he : r.represent ⟨.greyscaleWithAlpha, D, i, m⟩ = some e) : (e.image.reference e.depths).Equivalent r := by
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : ImageType.greyscaleWithAlpha.bitDepths.contains D = true := by simpa using hb
    have hd := isDepth_of_mem hb
    have hD : 0 < D := by unfold IsDepth at hd; omega
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq, Reference.isGrey, Reference.all_iff] at hc
      obtain ⟨⟨⟨⟨h1, -⟩, -⟩, h4⟩, ⟨g1, g2⟩, g3⟩ := hc
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx y hy
      obtain ⟨s1, -, -, -⟩ := hr.samples x hx y hy
      obtain ⟨p1, p2⟩ := g3 x hx y hy
      have a := (alpha_back hr m hD hx hy h4).2
      unfold Reference.opacity Image.reference Header.original
      dsimp only
      rw [Image.pixel_scanlines _ _ _ hd ?_ hx hy]
      · have own := m.down_up s1 hr.red h1
        exact ⟨own, by rw [← g1, ← p1]; exact own, by rw [← g2, ← g1, ← p2, ← p1]; exact own, a⟩
      · intro x hx y hy k hk
        obtain ⟨s1, -, -, -⟩ := hr.samples x hx y hy
        have a := (alpha_back hr m hD hx hy h4).1
        replace hk : k < 2 := hk
        show _ < 2 ^ D
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact m.up_lt s1 hr.red h1
        · exact a
    · cases he

/-- What `Reference.key?` finds: which pixels are fully transparent, and that all others are opaque. -/
theorem Reference.key?_some {r : Reference} {key : Option (Nat × Nat × Nat)} (h : r.key? = some key) {x y : Nat} (hx : x < r.width) (hy : y < r.height) :
    (key = some (r.color x y) → r.isTransparent x y = true) ∧ (key ≠ some (r.color x y) → r.isOpaque x y = true) ∧
      ∀ k, key = some k → ∃ x < r.width, ∃ y < r.height, k = r.color x y := by
  unfold key? at h
  split at h
  · next hf =>
    cases h
    refine ⟨nofun, fun _ => ?_, nofun⟩
    have := List.find?_eq_none.1 hf (x, y) (mem_places.2 ⟨hx, hy⟩)
    simpa using this
  · next x' y' hf =>
    dsimp only at h
    split at h
    · next hall =>
      cases h
      have := all_iff.1 hall x hx y hy
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rw [ite_eq_left (Option.some.inj e).symm] at this
        exact this
      · intro e
        rw [ite_eq_right fun e' => e (by rw [e'])] at this
        exact this
      · intro k e
        cases e
        obtain ⟨hx', hy'⟩ := mem_places.1 (List.mem_of_find?_eq_some hf)
        exact ⟨x', hx', y', hy', rfl⟩
    · cases h

theorem Reference.opacity_eq {r : Reference} (hr : r.IsWellFormed) (x y : Nat) :
    (r.isOpaque x y = true → r.opacity x y = 1) ∧ (r.isTransparent x y = true → r.opacity x y = 0) := by
  unfold isOpaque isTransparent opacity
  cases ha : r.alpha with
  | none => exact ⟨fun _ => rfl, nofun⟩
  | some d =>
    simp only [Option.all_some, Option.any_some, decide_eq_true_eq]
    exact opacity_of (most_pos (hr.alpha d ha))

/-- The opacity of a pixel whose alpha is that of a color. -/
theorem keyed_alpha {D : Nat} (hD : 0 < D) (b : Bool) :
    ((shiftDown (if b = true then 0 else 2 ^ D - 1) D D : Nat) : Rat) / (2 ^ D - 1 : Nat) = if b = true then 0 else 1 := by
  rw [shiftDown, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  cases b
  · exact (opacity_of (most_pos hD)).1 rfl
  · exact (opacity_of (most_pos hD)).2 rfl

theorem reference_truecolor {r : Reference} (hr : r.IsWellFormed) {D : Nat} {i : Bool} {m : Scaling} {e : Represented}
    (he : r.represent ⟨.truecolor, D, i, m⟩ = some e) : (e.image.reference e.depths).Equivalent r := by
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : ImageType.truecolor.bitDepths.contains D = true := by simpa using hb
    have hd := isDepth_of_mem hb
    have hD : 0 < D := by unfold IsDepth at hd; omega
    split at he
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.1 he
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx y hy
      obtain ⟨s1, s2, s3, -⟩ := hr.samples x hx y hy
      obtain ⟨k1, k2, k3⟩ := Reference.key?_some hk hx hy
      obtain ⟨o1, o2⟩ := Reference.opacity_eq hr x y
      unfold Reference.opacity Image.reference Header.original
      dsimp only
      rw [Image.pixel_scanlines _ _ _ hd ?_ hx hy]
      · refine ⟨m.down_up s1 hr.red h1, m.down_up s2 hr.green h2, m.down_up s3 hr.blue h3, ?_⟩
        cases key with
        | none => exact (o1 (k2 nofun)).symm
        | some key =>
          obtain ⟨x', hx', y', hy', rfl⟩ := k3 _ rfl
          obtain ⟨t1, t2, t3, -⟩ := hr.samples x' hx' y' hy'
          refine (keyed_alpha hD _).trans ?_
          have fits (own depth : Nat) (h : own < 2 ^ depth) (h0 : 0 < depth) (hl : depth ≤ D) : m.up own depth D % 2 ^ D = m.up own depth D :=
            Nat.mod_eq_of_lt (m.up_lt h h0 hl)
          show (if decide (m.up (r.pixel x y).red r.red D = m.up (r.pixel x' y').red r.red D % 2 ^ D ∧
            m.up (r.pixel x y).green r.green D = m.up (r.pixel x' y').green r.green D % 2 ^ D ∧
            m.up (r.pixel x y).blue r.blue D = m.up (r.pixel x' y').blue r.blue D % 2 ^ D) = true then (0 : Rat) else 1) = r.opacity x y
          simp only [fits _ _ t1 hr.red h1, fits _ _ t2 hr.green h2, fits _ _ t3 hr.blue h3, m.up_inj s1 t1 hr.red h1, m.up_inj s2 t2 hr.green h2,
            m.up_inj s3 t3 hr.blue h3]
          by_cases hc : (r.pixel x y).red = (r.pixel x' y').red ∧ (r.pixel x y).green = (r.pixel x' y').green ∧ (r.pixel x y).blue = (r.pixel x' y').blue
          · rw [ite_eq_left (decide_eq_true hc)]
            exact (o2 (k1 (by obtain ⟨c1, c2, c3⟩ := hc; simp only [Reference.color, c1, c2, c3]))).symm
          · rw [ite_eq_right (by simpa using hc)]
            refine (o1 (k2 ?_)).symm
            intro e
            simp only [Reference.color, Option.some.injEq, Prod.mk.injEq] at e
            exact hc ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩
      · intro x hx y hy k hk
        obtain ⟨s1, s2, s3, -⟩ := hr.samples x hx y hy
        replace hk : k < 3 := hk
        show _ < 2 ^ D
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact m.up_lt s1 hr.red h1
        · exact m.up_lt s2 hr.green h2
        · exact m.up_lt s3 hr.blue h3
    · cases he

theorem reference_greyscale {r : Reference} (hr : r.IsWellFormed) {D : Nat} {i : Bool} {m : Scaling} {e : Represented}
    (he : r.represent ⟨.greyscale, D, i, m⟩ = some e) : (e.image.reference e.depths).Equivalent r := by
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : ImageType.greyscale.bitDepths.contains D = true := by simpa using hb
    have hd := isDepth_of_mem hb
    have hD : 0 < D := by unfold IsDepth at hd; omega
    split at he
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Reference.isGrey, Reference.all_iff] at hc
      obtain ⟨⟨⟨h1, -⟩, -⟩, ⟨g1, g2⟩, g3⟩ := hc
      obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.1 he
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx y hy
      obtain ⟨s1, -, -, -⟩ := hr.samples x hx y hy
      obtain ⟨p1, p2⟩ := g3 x hx y hy
      obtain ⟨k1, k2, k3⟩ := Reference.key?_some hk hx hy
      obtain ⟨o1, o2⟩ := Reference.opacity_eq hr x y
      unfold Reference.opacity Image.reference Header.original
      dsimp only
      rw [Image.pixel_scanlines _ _ _ hd ?_ hx hy]
      · have own := m.down_up s1 hr.red h1
        refine ⟨own, by rw [← g1, ← p1]; exact own, by rw [← g2, ← g1, ← p2, ← p1]; exact own, ?_⟩
        cases key with
        | none => exact (o1 (k2 nofun)).symm
        | some key =>
          obtain ⟨x', hx', y', hy', rfl⟩ := k3 _ rfl
          obtain ⟨t1, -, -, -⟩ := hr.samples x' hx' y' hy'
          obtain ⟨q1, q2⟩ := g3 x' hx' y' hy'
          refine (keyed_alpha hD _).trans ?_
          have fits : m.up (r.pixel x' y').red r.red D % 2 ^ D = m.up (r.pixel x' y').red r.red D := Nat.mod_eq_of_lt (m.up_lt t1 hr.red h1)
          show (if decide (m.up (r.pixel x y).red r.red D = m.up (r.pixel x' y').red r.red D % 2 ^ D) = true then (0 : Rat) else 1) = r.opacity x y
          simp only [fits, m.up_inj s1 t1 hr.red h1]
          by_cases hc : (r.pixel x y).red = (r.pixel x' y').red
          · rw [ite_eq_left (decide_eq_true hc)]
            refine (o2 (k1 ?_)).symm
            simp only [Reference.color, ← p2, ← p1, ← q2, ← q1, hc]
          · rw [ite_eq_right (by simpa using hc)]
            refine (o1 (k2 ?_)).symm
            intro e
            simp only [Reference.color, Option.some.injEq, Prod.mk.injEq] at e
            exact hc e.1.symm
      · intro x hx y hy k hk
        obtain ⟨s1, -, -, -⟩ := hr.samples x hx y hy
        replace hk : k < 1 := hk
        show _ < 2 ^ D
        rcases (by omega : k = 0) with rfl
        exact m.up_lt s1 hr.red h1
    · cases he

theorem Reference.mem_entries {r : Reference} {x y : Nat} (hx : x < r.width) (hy : y < r.height) : r.entry x y ∈ r.entries := by
  unfold entries
  dsimp only
  have : r.entry x y ∈ (r.places.map fun (x, y) => r.entry x y).eraseDups := List.mem_eraseDups.2 (List.mem_map.2 ⟨(x, y), mem_places.2 ⟨hx, hy⟩, rfl⟩)
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  by_cases h : (r.entry x y).alpha = 255
  · exact .inr ⟨this, by simpa using h⟩
  · exact .inl ⟨this, by simpa using h⟩

/-- The alpha table has the alpha of each entry, since those with 255 stand behind all others. -/
theorem Reference.alpha_of_index (r : Reference) {i : Nat} (hi : i < r.entries.length) :
    (((r.entries.map (·.alpha)).filter (· != 255))[i]?).getD 255 = r.entries[i].alpha := by
  have shape : ∃ a b : List Pixel, r.entries = a ++ b ∧ (∀ p ∈ a, p.alpha ≠ 255) ∧ ∀ p ∈ b, p.alpha = 255 :=
    ⟨_, _, rfl, fun p hp => by simpa using (List.mem_filter.1 hp).2, fun p hp => by simpa using (List.mem_filter.1 hp).2⟩
  obtain ⟨a, b, he, ha, hb⟩ := shape
  have hf : (r.entries.map (·.alpha)).filter (· != 255) = a.map (·.alpha) := by
    rw [he, List.map_append, List.filter_append]
    have h1 : (a.map (·.alpha)).filter (· != 255) = a.map (·.alpha) := by
      apply List.filter_eq_self.2
      intro n hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
      simpa using ha p hp
    have h2 : (b.map (·.alpha)).filter (· != 255) = [] := by
      apply List.filter_eq_nil_iff.2
      intro n hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
      simpa using hb p hp
    rw [h1, h2, List.append_nil]
  rw [hf]
  by_cases h : i < a.length
  · rw [List.getElem?_eq_getElem (by rwa [List.length_map]), Option.getD_some, List.getElem_map]
    simp only [he, List.getElem_append_left h]
  · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), Option.getD_none]
    simp only [he, List.getElem_append_right (Nat.le_of_not_lt h)]
    exact (hb _ (List.getElem_mem _)).symm

/-- The alpha of a palette entry says how opaque the pixel is. -/
theorem Reference.entry_alpha {r : Reference} (hr : r.IsWellFormed) (hc : r.alpha.all (· = 8) = true ∨
    (r.all fun x y => r.isTransparent x y || r.isOpaque x y) = true) {x y : Nat} (hx : x < r.width) (hy : y < r.height) :
    (((r.entry x y).alpha : Nat) : Rat) / (255 : Nat) = r.opacity x y := by
  obtain ⟨o1, o2⟩ := opacity_eq hr x y
  unfold entry
  dsimp only
  split
  · next h => rw [o1 h]; exact (opacity_of (by decide)).1 rfl
  · next h =>
    split
    · next h' => rw [o2 h']; exact (opacity_of (by decide)).2 rfl
    · next h' =>
      rcases hc with hc | hc
      · unfold opacity
        cases ha : r.alpha with
        | none => rw [isOpaque, ha] at h; exact absurd rfl h
        | some d =>
          rw [ha] at hc
          simp only [Option.all_some, decide_eq_true_eq] at hc
          subst hc
          rfl
      · have := all_iff.1 hc x hx y hy
        rw [Bool.or_eq_true] at this
        rcases this with h1 | h1
        · exact absurd h1 h'
        · exact absurd h1 h

/-- The color of an index, by a palette and an alpha table that were made from entries. -/
theorem colorOf_entries (header : Header) (scanlines : ByteArray) (entries : List Pixel) (f : Pixel → PLTE.Entry) (alphas : List Nat) {i : Nat}
    (hi : i < entries.length) :
    (Image.mk header (entries.map f).toArray (if alphas = [] then none else some (.colorType3 alphas.toArray)) scanlines).colorOf i =
      ⟨(f entries[i]).red, (f entries[i]).green, (f entries[i]).blue, alphas[i]?.getD 255⟩ := by
  unfold Image.colorOf
  have : ((entries.map f).toArray)[i]? = some (f entries[i]) := by
    rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  dsimp only
  rw [this]
  by_cases h : alphas = []
  · subst h; rfl
  · rw [ite_eq_right h]
    dsimp only
    rw [List.getElem?_toArray]

theorem reference_indexedColor {r : Reference} (hr : r.IsWellFormed) {D : Nat} {i : Bool} {m : Scaling} {e : Represented}
    (he : r.represent ⟨.indexedColor, D, i, m⟩ = some e) : (e.image.reference e.depths).Equivalent r := by
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : ImageType.indexedColor.bitDepths.contains D = true := by simpa using hb
    have hd := isDepth_of_mem hb
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Reference.canIndex] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx y hy
      obtain ⟨s1, s2, s3, -⟩ := hr.samples x hx y hy
      have hm := Reference.mem_entries (r := r) hx hy
      have hi : r.entries.idxOf (r.entry x y) < r.entries.length := List.idxOf_lt_length_iff.2 hm
      have hat : r.entries[r.entries.idxOf (r.entry x y)] = r.entry x y := List.getElem_idxOf hi
      have ha := r.alpha_of_index hi
      have ho := Reference.entry_alpha hr h4 hx hy
      rw [hat] at ha
      unfold Reference.opacity Image.reference Header.original
      dsimp only
      rw [Image.pixel_scanlines _ _ _ hd ?_ hx hy]
      · have color := colorOf_entries (Header.mk r.width r.height .indexedColor D i)
          ((Header.mk r.width r.height .indexedColor D i).scanlines fun x y _ => r.entries.idxOf (r.entry x y)) r.entries
          (fun p => ⟨m.up p.red r.red 8, m.up p.green r.green 8, m.up p.blue r.blue 8⟩) ((r.entries.map (·.alpha)).filter (· != 255)) hi
        rw [hat, ha] at color
        simp only [Image.pixelOf]
        rw [color]
        refine ⟨m.down_up s1 hr.red h1, m.down_up s2 hr.green h2, m.down_up s3 hr.blue h3, ?_⟩
        by_cases hn : (r.entries.map (·.alpha)).filter (· != 255) = []
        · refine Eq.trans ?_ ho
          rw [hn] at ha
          have ha' : (r.entry x y).alpha = 255 := ha.symm
          rw [ha']
          simp only [hn, ite_true]
          exact ((opacity_of (by decide)).1 rfl).symm
        · refine Eq.trans ?_ ho
          simp only [hn, ite_false]
          show ((shiftDown (r.entry x y).alpha 8 8 : Nat) : Rat) / (255 : Nat) = _
          rw [shiftDown, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · intro x hx y hy k hk
        show _ < 2 ^ D
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.2 (Reference.mem_entries hx hy)) h5
    · cases he

/-- spec 066 FR1, FR17: "The reference image, however, can always be recovered exactly from a PNG datastream." (§4.2) Whatever type, bit depth, order of passes and scaling an encoder
chooses, the image that it makes is the reference image but for how its alpha is written. -/
theorem Reference.reference_represent {r : Reference} (hr : r.IsWellFormed) {c : Choice} {e : Represented} (he : r.represent c = some e) :
    (e.image.reference e.depths).Equivalent r := by
  obtain ⟨type, depth, interlaced, scaling⟩ := c
  cases type
  · exact reference_greyscale hr he
  · exact reference_truecolor hr he
  · exact reference_indexedColor hr he
  · exact reference_greyscaleWithAlpha hr he
  · exact reference_truecolorWithAlpha hr he

/-- spec 066 FR1: "Every reference image can be represented exactly by a PNG datastream" (§4.2): as truecolor with alpha, when no channel has more than 16 bits. -/
theorem Reference.exists_represent (r : Reference) (h : r.red ≤ 16 ∧ r.green ≤ 16 ∧ r.blue ≤ 16 ∧ r.alpha.all (· ≤ 16) = true) :
    (r.represent { type := .truecolorWithAlpha, bitDepth := 16 }).isSome := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : (decide (r.red ≤ 16) && decide (r.green ≤ 16) && decide (r.blue ≤ 16) && r.alpha.all (· ≤ 16)) = true := by
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, h4]; rfl
  unfold represent
  dsimp only
  rw [hc]
  rfl

end Images.Png
