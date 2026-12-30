import Images.Png.Color
import Images.Png.EncodeLaws

/-!
# From a reference image to a datastream and back (PNG 3 §4.2)

"Every reference image can be represented exactly by a PNG datastream and every PNG datastream can be converted into a reference image." (§4.2) `ReferenceLaws` has that for
images, `EncodeLaws` for bytes, and here both are one: what an encoder writes of a reference image is that reference image for a decoder.
-/

namespace Images.Png

open Images.Gen.Png
open Raster (Layout)

/-- What is transparent in an image without a palette: a color whose samples have no more bits than the image. -/
def IsKeyOf (type : ImageType) (depth : Nat) : tRNS → Prop
  | .colorType0 grey => type = .greyscale ∧ grey < 2 ^ depth
  | .colorType2 red green blue => type = .truecolor ∧ red < 2 ^ depth ∧ green < 2 ^ depth ∧ blue < 2 ^ depth
  | .colorType3 _ => False

theorem isValid_of {header : Header} (hw : 0 < header.width ∧ header.width ≤ mostInteger) (hh : 0 < header.height ∧ header.height ≤ mostInteger)
    (hd : header.type.bitDepths.contains header.bitDepth = true) (hi : header.type ≠ .indexedColor) {transparency : Option tRNS}
    (ht : ∀ t, transparency = some t → IsKeyOf header.type header.bitDepth t) (f : (x y c : Nat) → Nat) :
    (Image.mk header #[] transparency (header.scanlines f)).IsValid ∧ (Image.mk header #[] transparency (header.scanlines f)).hasIndexBeyond = false := by
  have hdepth : header.bitDepth ∈ header.type.bitDepths := by rw [List.contains_eq_mem] at hd; exact of_decide_eq_true hd
  have hv : header.IsValid := ⟨hw, hh, hdepth⟩
  have h16 : 2 ^ header.bitDepth ≤ 256 ^ 2 := Nat.le_trans (Nat.pow_le_pow_right (by decide) (depth_le hv)) (by decide)
  have small {n : Nat} (h : n < 2 ^ header.bitDepth) : decide (n < 256 ^ 2) = true := decide_eq_true (Nat.lt_of_lt_of_le h h16)
  have big {n : Nat} (h : n < 2 ^ header.bitDepth) : decide (2 ^ header.bitDepth ≤ n) = false := decide_eq_false (Nat.not_le.2 h)
  refine ⟨⟨hv, ⟨?_, ?_⟩, ?_, header.size_scanlines f⟩, ?_⟩
  · dsimp only
    cases h : header.type <;> first | exact absurd h hi | rfl | exact Nat.zero_le _
  · intro entry h
    exact absurd h (Array.not_mem_empty _)
  · intro t h
    have := ht t h
    cases t with
    | colorType0 grey =>
      obtain ⟨h1, h2⟩ := this
      dsimp only
      constructor
      · rw [h1]; exact small h2
      · show wrongIf ([grey].any (2 ^ header.bitDepth ≤ ·)) _ = []
        simp only [List.any_cons, List.any_nil, big h2, Bool.or_false]
        rfl
    | colorType2 red green blue =>
      obtain ⟨h1, h2, h3, h4⟩ := this
      dsimp only
      constructor
      · rw [h1]
        show (decide (red < 256 ^ 2) && (decide (green < 256 ^ 2) && decide (blue < 256 ^ 2))) = true
        rw [small h2, small h3, small h4]
        rfl
      · show wrongIf ([red, green, blue].any (2 ^ header.bitDepth ≤ ·)) _ = []
        simp only [List.any_cons, List.any_nil, big h2, big h3, big h4, Bool.or_false]
        rfl
    | colorType3 _ => exact this.elim
  · unfold Image.hasIndexBeyond
    simp only [hi, decide_false, Bool.false_and]

/-- What is taken for the color of an image without alpha. -/
theorem key_color {r : Reference} (hr : r.IsWellFormed) {key : Option (Nat × Nat × Nat)} (h : r.key? = some key) (hw : 0 < r.width) (hh : 0 < r.height) :
    ∀ k, key = some k → k.1 < 2 ^ r.red ∧ k.2.1 < 2 ^ r.green ∧ k.2.2 < 2 ^ r.blue := by
  intro k hk
  obtain ⟨x, hx, y, hy, rfl⟩ := (Reference.key?_some h (x := 0) (y := 0) hw hh).2.2 k hk
  obtain ⟨h1, h2, h3, -⟩ := hr.samples x hx y hy
  exact ⟨h1, h2, h3⟩

theorem Reference.exists_of_mem_entries {r : Reference} {p : Pixel} (h : p ∈ r.entries) : ∃ x < r.width, ∃ y < r.height, p = r.entry x y := by
  unfold entries at h
  dsimp only at h
  rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_eraseDups] at h
  obtain ⟨⟨x, y⟩, hp, he⟩ := List.mem_map.1 (h.elim (·.1) (·.1))
  obtain ⟨hx, hy⟩ := mem_places.1 hp
  exact ⟨x, hx, y, hy, he.symm⟩

theorem Reference.entry_alpha_lt {r : Reference} (hr : r.IsWellFormed) (hc : r.alpha.all (· = 8) = true ∨ (r.all fun x y => r.isTransparent x y || r.isOpaque x y) = true)
    {x y : Nat} (hx : x < r.width) (hy : y < r.height) : (r.entry x y).alpha < 256 := by
  unfold entry
  dsimp only
  split
  · decide
  · next h =>
    split
    · decide
    · next h' =>
      rcases hc with hc | hc
      · cases ha : r.alpha with
        | none => rw [isOpaque, ha] at h; exact absurd rfl h
        | some d =>
          rw [ha] at hc
          simp only [Option.all_some, decide_eq_true_eq] at hc
          subst hc
          exact (hr.samples x hx y hy).2.2.2 8 ha
      · have := all_iff.1 hc x hx y hy
        rw [Bool.or_eq_true] at this
        exact this.elim (fun e => absurd e h') fun e => absurd e h

theorem Reference.represent_isValid {r : Reference} (hr : r.IsWellFormed) (hw : 0 < r.width ∧ r.width ≤ mostInteger) (hh : 0 < r.height ∧ r.height ≤ mostInteger) {c : Choice}
    {e : Represented} (he : r.represent c = some e) : e.image.IsValid ∧ e.image.hasIndexBeyond = false := by
  obtain ⟨type, D, i, m⟩ := c
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : type.bitDepths.contains D = true := by simpa using hb
    cases type <;> dsimp only at he
    · -- Greyscale.
      split at he
      · next hc =>
        obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.1 he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine isValid_of (header := ⟨r.width, r.height, .greyscale, D, i⟩) hw hh hb nofun ?_ _
        intro t ht
        obtain ⟨⟨a, b, c⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 ht
        exact ⟨rfl, m.up_lt (key_color hr hk hw.1 hh.1 _ rfl).1 hr.red hc.1.1.1⟩
      · cases he
    · -- Truecolor.
      split at he
      · next hc =>
        obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.1 he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine isValid_of (header := ⟨r.width, r.height, .truecolor, D, i⟩) hw hh hb nofun ?_ _
        intro t ht
        obtain ⟨⟨a, b, c⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 ht
        obtain ⟨h1, h2, h3⟩ := key_color hr hk hw.1 hh.1 _ rfl
        exact ⟨rfl, m.up_lt h1 hr.red hc.1.1, m.up_lt h2 hr.green hc.1.2, m.up_lt h3 hr.blue hc.2⟩
      · cases he
    · -- Indexed.
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Reference.canIndex] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
        have hdepth : D ∈ ImageType.indexedColor.bitDepths := by rw [List.contains_eq_mem] at hb; exact of_decide_eq_true hb
        have hv : Header.IsValid ⟨r.width, r.height, .indexedColor, D, i⟩ := ⟨hw, hh, hdepth⟩
        have hd := isDepth_of_mem hb
        have hpos : 0 < r.entries.length := List.length_pos_of_mem (Reference.mem_entries hw.1 hh.1)
        have hup : ∀ p ∈ r.entries, m.up p.red r.red 8 < 256 ∧ m.up p.green r.green 8 < 256 ∧ m.up p.blue r.blue 8 < 256 := by
          intro p hp
          obtain ⟨x, hx, y, hy, rfl⟩ := Reference.exists_of_mem_entries hp
          obtain ⟨s1, s2, s3, -⟩ := hr.samples x hx y hy
          exact ⟨m.up_lt s1 hr.red h1, m.up_lt s2 hr.green h2, m.up_lt s3 hr.blue h3⟩
        have halpha : ∀ p ∈ r.entries, p.alpha < 256 := by
          intro p hp
          obtain ⟨x, hx, y, hy, rfl⟩ := Reference.exists_of_mem_entries hp
          exact Reference.entry_alpha_lt hr h4 hx hy
        refine ⟨⟨hv, ⟨?_, ?_⟩, ?_, Header.size_scanlines _ _⟩, ?_⟩
        · show 0 < (r.entries.map _).toArray.size ∧ (r.entries.map _).toArray.size ≤ 2 ^ D
          rw [List.size_toArray, List.length_map]
          exact ⟨hpos, h5⟩
        · intro entry h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 h)
          exact hup p hp
        · intro t ht
          dsimp only at ht
          split at ht
          · cases ht
          · cases ht
            constructor
            · show (Array.all _ fun x => decide (x < 256 ^ 1) && decide (0 < (Raster.bigEndianBytes 1 x).size)) = true
              rw [Array.all_eq_true_iff_forall_mem]
              intro a ha
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_toArray.1 ha)).1
              rw [Raster.size_bigEndianBytes, decide_eq_true (halpha p hp)]
              rfl
            · show wrongIf (decide ((r.entries.map _).toArray.size < ((r.entries.map _).filter _).toArray.size)) _ = []
              rw [wrongIf_eq_nil, decide_eq_false_iff_not, Nat.not_lt, List.size_toArray, List.size_toArray, List.length_map]
              refine Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map _))
        · unfold Image.hasIndexBeyond
          rw [Bool.and_eq_false_iff]
          refine .inr (List.any_eq_false.2 fun y hy => ?_)
          rw [Bool.not_eq_true]
          refine List.any_eq_false.2 fun x hx => ?_
          rw [Bool.not_eq_true, Bool.and_eq_false_iff]
          refine .inr (decide_eq_false (Nat.not_le.2 ?_))
          have hx' : x < r.width := List.mem_range.1 hx
          have hy' : y < r.height := List.mem_range.1 hy
          show Header.sample _ (Header.scanlines _ _) x y 0 < (r.entries.map _).toArray.size
          rw [Header.sample_scanlines (Header.mk r.width r.height .indexedColor D i) hd Nat.one_pos ?_ hx' hy' Nat.one_pos, List.size_toArray, List.length_map]
          · exact List.idxOf_lt_length_iff.2 (Reference.mem_entries hx' hy')
          · intro x hx y hy c _
            exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.2 (Reference.mem_entries hx hy)) h5
      · cases he
    · split at he
      · cases he
        exact isValid_of (header := ⟨r.width, r.height, .greyscaleWithAlpha, D, i⟩) (transparency := none) hw hh hb nofun nofun _
      · cases he
    · split at he
      · cases he
        exact isValid_of (header := ⟨r.width, r.height, .truecolorWithAlpha, D, i⟩) (transparency := none) hw hh hb nofun nofun _
      · cases he

/-- What the depths of an image are, by its type. -/
def DepthsFit (type : ImageType) (depth : Nat) (d : Depths) : Prop :=
  let all := if type = .indexedColor then 8 else depth
  (0 < d.red ∧ d.red ≤ all) ∧ (0 < d.green ∧ d.green ≤ all) ∧ (0 < d.blue ∧ d.blue ≤ all) ∧ (0 < d.alpha ∧ d.alpha ≤ all) ∧
    (type = .greyscale ∨ type = .greyscaleWithAlpha → d.red = d.green ∧ d.green = d.blue) ∧ (type ≠ .greyscaleWithAlpha → type ≠ .truecolorWithAlpha → d.alpha = all)

theorem Reference.represent_depths {r : Reference} (hr : r.IsWellFormed) {c : Choice} {e : Represented} (he : r.represent c = some e) :
    DepthsFit e.image.header.type e.image.header.bitDepth e.depths := by
  obtain ⟨type, D, i, m⟩ := c
  unfold Reference.represent at he
  dsimp only at he
  split at he
  · cases he
  · next hb =>
    replace hb : type.bitDepths.contains D = true := by simpa using hb
    have hD : 0 < D := by have := isDepth_of_mem hb; unfold IsDepth at this; omega
    have halpha : r.alpha.all (· ≤ D) = true → 0 < r.alpha.getD D ∧ r.alpha.getD D ≤ D := by
      intro h
      cases ha : r.alpha with
      | none => exact ⟨hD, Nat.le_refl _⟩
      | some d =>
        rw [ha] at h
        exact ⟨hr.alpha d ha, by simpa using h⟩
    have hgrey : r.isGrey = true → r.red = r.green ∧ r.green = r.blue := by
      intro h
      simp only [isGrey, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    cases type <;> dsimp only at he
    · split at he
      · next hc =>
        obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.1 he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨⟨hr.red, hc.1.1.1⟩, ⟨hr.green, hc.1.1.2⟩, ⟨hr.blue, hc.1.2⟩, ⟨hD, Nat.le_refl _⟩, fun _ => hgrey hc.2, fun _ _ => rfl⟩
      · cases he
    · split at he
      · next hc =>
        obtain ⟨key, hk, rfl⟩ := Option.map_eq_some_iff.1 he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨⟨hr.red, hc.1.1⟩, ⟨hr.green, hc.1.2⟩, ⟨hr.blue, hc.2⟩, ⟨hD, Nat.le_refl _⟩, nofun, fun _ _ => rfl⟩
      · cases he
    · split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Reference.canIndex] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := hc
        exact ⟨⟨hr.red, h1⟩, ⟨hr.green, h2⟩, ⟨hr.blue, h3⟩, ⟨Nat.succ_pos 7, Nat.le_refl 8⟩, nofun, fun _ _ => rfl⟩
      · cases he
    · split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨⟨hr.red, hc.1.1.1.1⟩, ⟨hr.green, hc.1.1.1.2⟩, ⟨hr.blue, hc.1.1.2⟩, halpha hc.1.2, fun _ => hgrey hc.2, nofun⟩
      · cases he
    · split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨⟨hr.red, hc.1.1.1⟩, ⟨hr.green, hc.1.1.2⟩, ⟨hr.blue, hc.1.2⟩, halpha hc.2, nofun, fun _ => nofun⟩
      · cases he

/-- The depths that an encoder writes down can be written down, and come back. -/
theorem depths_back {e : Represented} (hv : e.image.header.IsValid) (hd : DepthsFit e.image.header.type e.image.header.bitDepth e.depths) :
    (∀ d, e.significant? = some d → e.image.AllowsDepths d) ∧
      ∀ reading : Reading, reading.find? significantIn = e.significant? → reading.depths e.image.header = e.depths := by
  obtain ⟨⟨⟨w, h, type, D, i⟩, palette, transparency, scanlines⟩, ⟨dr, dg, db, da⟩⟩ := e
  have h16 : D ≤ 16 := depth_le hv
  have ok {n all : Nat} (h : 0 < n ∧ n ≤ all) : (n == 0 || decide (all < n)) = false := by
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  have small {n all : Nat} (h : 0 < n ∧ n ≤ all) (ha : all ≤ 16) : decide (n < 256 ^ 1) = true := decide_eq_true (by omega)
  unfold DepthsFit at hd
  unfold Represented.significant? Image.AllowsDepths Reading.depths Header.sampleDepth
  dsimp only at hd ⊢
  cases type
  · simp only [reduceCtorEq, ite_false] at hd ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    split
    · next heq => exact ⟨nofun, fun reading hf => by rw [hf]; exact heq.symm⟩
    · refine ⟨?_, fun reading hf => ?_⟩
      · intro d hd
        cases hd
        refine ⟨small h1 h16, ?_⟩
        show wrongIf ([dr].any fun depth => depth == 0 || decide (D < depth)) _ = []
        simp only [List.any_cons, List.any_nil, ok h1, Bool.or_false]
        rfl
      · rw [hf]
        obtain ⟨rfl, rfl⟩ := h5 (.inl trivial)
        cases h6 nofun nofun
        rfl
  · simp only [reduceCtorEq, ite_false] at hd ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    split
    · next heq => exact ⟨nofun, fun reading hf => by rw [hf]; exact heq.symm⟩
    · refine ⟨?_, fun reading hf => ?_⟩
      · intro d hd
        cases hd
        constructor
        · show (decide (dr < 256 ^ 1) && (decide (dg < 256 ^ 1) && decide (db < 256 ^ 1))) = true
          rw [small h1 h16, small h2 h16, small h3 h16]
          rfl
        · show wrongIf ([dr, dg, db].any fun depth => depth == 0 || decide (D < depth)) _ = []
          simp only [List.any_cons, List.any_nil, ok h1, ok h2, ok h3, Bool.or_false]
          rfl
      · rw [hf]
        cases h6 nofun nofun
        rfl
  · simp only [reduceCtorEq, ite_true] at hd ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    split
    · next heq => exact ⟨nofun, fun reading hf => by rw [hf]; exact heq.symm⟩
    · refine ⟨?_, fun reading hf => ?_⟩
      · intro d hd
        cases hd
        constructor
        · show (decide (dr < 256 ^ 1) && (decide (dg < 256 ^ 1) && decide (db < 256 ^ 1))) = true
          rw [small h1 (by decide), small h2 (by decide), small h3 (by decide)]
          rfl
        · show wrongIf ([dr, dg, db].any fun depth => depth == 0 || decide (8 < depth)) _ = []
          simp only [List.any_cons, List.any_nil, ok h1, ok h2, ok h3, Bool.or_false]
          rfl
      · rw [hf]
        cases h6 nofun nofun
        rfl
  · simp only [reduceCtorEq, ite_false] at hd ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    split
    · next heq => exact ⟨nofun, fun reading hf => by rw [hf]; exact heq.symm⟩
    · refine ⟨?_, fun reading hf => ?_⟩
      · intro d hd
        cases hd
        constructor
        · show (decide (dr < 256 ^ 1) && decide (da < 256 ^ 1)) = true
          rw [small h1 h16, small h4 h16]
          rfl
        · show wrongIf ([dr, da].any fun depth => depth == 0 || decide (D < depth)) _ = []
          simp only [List.any_cons, List.any_nil, ok h1, ok h4, Bool.or_false]
          rfl
      · rw [hf]
        obtain ⟨rfl, rfl⟩ := h5 (.inr trivial)
        rfl
  · simp only [reduceCtorEq, ite_false] at hd ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    split
    · next heq => exact ⟨nofun, fun reading hf => by rw [hf]; exact heq.symm⟩
    · refine ⟨?_, fun reading hf => ?_⟩
      · intro d hd
        cases hd
        constructor
        · show (decide (dr < 256 ^ 1) && (decide (dg < 256 ^ 1) && (decide (db < 256 ^ 1) && decide (da < 256 ^ 1)))) = true
          rw [small h1 h16, small h2 h16, small h3 h16, small h4 h16]
          rfl
        · show wrongIf ([dr, dg, db, da].any fun depth => depth == 0 || decide (D < depth)) _ = []
          simp only [List.any_cons, List.any_nil, ok h1, ok h2, ok h3, ok h4, Bool.or_false]
          rfl
      · rw [hf]

/-- spec 066 FR1, FR14, FR17: "Every reference image can be represented exactly by a PNG datastream and every PNG datastream can be converted into a reference image." (§4.2) Whatever an
encoder chooses, the color type, the bit depth, the way to scale samples, the order of passes, the filter types, the sizes of the parts and how it compresses: a decoder that reads its
datastream finds nothing wrong, and has the reference image that it began with. -/
theorem reference_round_trip {r : Reference} (hr : r.IsWellFormed) (hw : 0 < r.width ∧ r.width ≤ mostInteger) (hh : 0 < r.height ∧ r.height ≤ mostInteger) {c : Choice}
    {e : Represented} (he : r.represent c = some e) {encoder : Encoder} (hc : MakesZlib encoder.compress) :
    (read (e.encode encoder)).2 = .atEnd ∧ (read (e.encode encoder)).1.problems = #[] ∧ ∃ image, (read (e.encode encoder)).1.static? = some ⟨image, true, []⟩ ∧
      (image.reference ((read (e.encode encoder)).1.depths image.header)).Equivalent r := by
  obtain ⟨hv, hb⟩ := Reference.represent_isValid hr hw hh he
  obtain ⟨hd, hback⟩ := depths_back hv.header (Reference.represent_depths hr he)
  obtain ⟨h1, h2, h3, h4⟩ := png_round_trip hv hc hd
  rw [show e.encode encoder = e.image.encode encoder (e.significant?.map ChunkData.sBIT).toList from rfl]
  rw [hb] at h4
  refine ⟨h1, h2, e.image, h4, ?_⟩
  rw [hback _ h3]
  exact Reference.reference_represent hr he

end Images.Png
