import Raster.Coverage

/-!
# Exact coverage is area

The area of a region is what the share of points inside comes to when more and more points are looked at, spread evenly.
`exact_coverage_is_area` says that of the centres of N × N equal cells of a pixel, the share that is inside is the
coverage, up to a constant over N (spec 065 FR2). Whether a centre is inside is decided exactly, by the winding number, so
the theorem ties the number that `coverage` computes to the definition of inside and to nothing else.

What follows needs no more than that: a coverage is between 0 and 1, and the coverages of regions without a common point
add up.
-/

namespace Raster

/-! ## On one horizontal line -/

/-- The winding number of a point, by the sides that the horizontal line through it crosses. -/
def rightOf (x y : Rat) : List Side → Int
  | [] => 0
  | s :: rest => (if x < s.xAt y then s.dir else 0) + rightOf x y rest

theorem winding_eq_rightOf (sides : List Side) (x y : Rat) : winding sides x y = rightOf x y (crossed sides y) := by
  induction sides with
  | nil => rfl
  | cons s sides ih =>
    simp only [winding, crossed, List.filter_cons] at ih ⊢
    cases s.meets y <;> simp [rightOf, ih]

theorem rightOf_insertSide (x y : Rat) (s : Side) (l : List Side) :
    rightOf x y (insertSide y s l) = (if x < s.xAt y then s.dir else 0) + rightOf x y l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [insertSide]; split <;> simp only [rightOf, ih] <;> omega

theorem rightOf_sortSides (x y : Rat) (l : List Side) : rightOf x y (sortSides y l) = rightOf x y l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [sortSides, rightOf_insertSide, ih, rightOf]

theorem mem_insertSide {y : Rat} {s t : Side} {l : List Side} : t ∈ insertSide y s l ↔ t = s ∨ t ∈ l := by
  induction l with
  | nil => simp [insertSide]
  | cons u l ih => simp only [insertSide]; split <;> simp only [List.mem_cons, ih] <;> grind

theorem mem_sortSides {y : Rat} {t : Side} {l : List Side} : t ∈ sortSides y l ↔ t ∈ l := by
  induction l with
  | nil => simp [sortSides]
  | cons s l ih => simp only [sortSides, mem_insertSide, ih, List.mem_cons]

theorem length_insertSide (y : Rat) (s : Side) (l : List Side) : (insertSide y s l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [insertSide]; split <;> simp [ih]

theorem length_sortSides (y : Rat) (l : List Side) : (sortSides y l).length = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [sortSides, length_insertSide, ih, List.length_cons]

/-- From left to right at height `y`. -/
def InOrder (y : Rat) (l : List Side) : Prop := l.Pairwise fun s t => s.xAt y ≤ t.xAt y

theorem inOrder_insertSide {y : Rat} {s : Side} {l : List Side} (h : InOrder y l) : InOrder y (insertSide y s l) := by
  induction l with
  | nil => simp [insertSide, InOrder]
  | cons t l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [insertSide]
    split
    · refine List.pairwise_cons.2 ⟨?_, h⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · assumption
      · exact Rat.le_trans (by assumption) (h1 u hu)
    · refine List.pairwise_cons.2 ⟨?_, ih h2⟩
      intro u hu
      rcases mem_insertSide.1 hu with rfl | hu
      · grind
      · exact h1 u hu

theorem inOrder_sortSides (y : Rat) (l : List Side) : InOrder y (sortSides y l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons s l ih => exact inOrder_insertSide ih

theorem rightOf_eq_turns {x y : Rat} {l : List Side} (h : ∀ s ∈ l, x < s.xAt y) : rightOf x y l = turns l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [rightOf, turns, h s (by simp), ite_true, ih fun t ht => h t (by simp [ht])]

/-- What a side adds to the inside on its left, against its right. -/
def gain (rule : FillRule) (s : Side) (rest : List Side) : Rat :=
  one (rule.fills (s.dir + turns rest)) - one (rule.fills (turns rest))

/-- Whether a point is inside, as a sum over the sides on its right. -/
theorem one_fills_rightOf (rule : FillRule) {x y : Rat} {s : Side} {l : List Side} (h : InOrder y (s :: l)) :
    one (rule.fills (rightOf x y (s :: l))) =
      gain rule s l * one (decide (x < s.xAt y)) + one (rule.fills (rightOf x y l)) := by
  have ⟨h1, _⟩ := List.pairwise_cons.1 h
  by_cases hx : x < s.xAt y
  · have h2 : rightOf x y l = turns l := rightOf_eq_turns fun t ht => by have := h1 t ht; grind
    simp only [rightOf, hx, ite_true, decide_true, h2, gain, one]
    grind
  · simp only [rightOf, hx, ite_false, decide_false, one, Bool.false_eq_true]
    grind

theorem gain_cases (rule : FillRule) (s : Side) (rest : List Side) :
    gain rule s rest = 0 ∨ gain rule s rest = 1 ∨ gain rule s rest = -1 := by
  unfold gain one
  cases rule.fills (s.dir + turns rest) <;> cases rule.fills (turns rest) <;> simp <;> grind

/-- The mean of a function's values in the middles of the `n` equal parts of [s, s + 1]. -/
def mean (n : Nat) (s : Rat) (f : Rat → Rat) : Rat := 1 / n * sum n fun k => f (s + (k + 1 / 2) * (1 / n))

theorem cells {n : Nat} (hn : 0 < n) (s : Rat) : s + n * (1 / n) = s + 1 := by
  have : (n : Rat) ≠ 0 := by have := Rat.natCast_pos.2 hn; grind
  grind

/-- How much of [l, l + 1] is left of `p`, as a mean. -/
theorem mean_left_of {n : Nat} (hn : 0 < n) (l p : Rat) :
    mean n l (fun x => one (decide (x < p))) - (clamp l (l + 1) p - l) ≤ 1 / n ∧
    clamp l (l + 1) p - l - mean n l (fun x => one (decide (x < p))) ≤ 1 / n := by
  have hw : (0 : Rat) ≤ 1 / n := by
    have := Rat.natCast_pos.2 hn
    have := Rat.inv_pos.2 this
    rw [Rat.div_def]
    grind
  have hs : Straight (fun x => one (decide (x < p))) [p] l (l + n * (1 / n)) := by
    intro u v _ _ _ hfree
    rcases hfree p (by simp) with h | h
    · exact ⟨0, 0, fun y h1 _ => by
        have : ¬ y < p := by grind
        simp only [this, decide_false, one, Bool.false_eq_true, ite_false]; grind⟩
    · exact ⟨1, 0, fun y _ h2 => by
        have : y < p := by grind
        simp only [this, decide_true, one, ite_true]; grind⟩
  have h := riemann hw hs (List.pairwise_singleton ..) (fun y => one_bounds _)
  rw [cells hn] at h
  have e : integral (fun x => one (decide (x < p))) [p] l (l + 1) = clamp l (l + 1) p - l := by
    simp only [integral, clamp, one, decide_eq_true_eq]
    grind
  rw [e] at h
  simp only [List.length_cons, List.length_nil] at h
  push_cast at h
  unfold mean
  constructor <;> grind

/-- On one line, the share of points inside is the length of the slice, up to one point for each side crossed. -/
theorem mean_filledLength (rule : FillRule) {n : Nat} (hn : 0 < n) (l y : Rat) {sides : List Side}
    (h : InOrder y sides) :
    mean n l (fun x => one (rule.fills (rightOf x y sides))) - filledLength rule l (l + 1) y sides ≤
      sides.length * (1 / n) ∧
    filledLength rule l (l + 1) y sides - mean n l (fun x => one (rule.fills (rightOf x y sides))) ≤
      sides.length * (1 / n) := by
  induction sides with
  | nil =>
    have : mean n l (fun x => one (rule.fills (rightOf x y []))) = 0 := by
      simp only [mean, rightOf, rule.fills_zero, one, Bool.false_eq_true, ite_false, sum_const]
      grind
    simp only [this, filledLength, List.length_nil]
    constructor <;> grind
  | cons s sides ih =>
    have ih := ih (List.pairwise_cons.1 h).2
    have p := mean_left_of hn l (s.xAt y)
    have e : mean n l (fun x => one (rule.fills (rightOf x y (s :: sides)))) =
        gain rule s sides * mean n l (fun x => one (decide (x < s.xAt y))) +
          mean n l (fun x => one (rule.fills (rightOf x y sides))) := by
      simp only [mean, one_fills_rightOf rule h, sum_add, sum_mul]
      grind
    have f : filledLength rule l (l + 1) y (s :: sides) =
        gain rule s sides * (clamp l (l + 1) (s.xAt y) - l) + filledLength rule l (l + 1) y sides := rfl
    rw [e, f, List.length_cons]
    push_cast
    rcases gain_cases rule s sides with g | g | g <;> rw [g] <;> constructor <;> grind

/-- On one line, the share of points inside is the length of the slice, up to one point for each side. -/
theorem mean_slice (rule : FillRule) (sides : List Side) {n : Nat} (hn : 0 < n) (l y : Rat) :
    mean n l (fun x => one (rule.fills (winding sides x y))) - slice rule sides l (l + 1) y ≤
      sides.length * (1 / n) ∧
    slice rule sides l (l + 1) y - mean n l (fun x => one (rule.fills (winding sides x y))) ≤
      sides.length * (1 / n) := by
  have h := mean_filledLength rule hn l y (inOrder_sortSides y (crossed sides y))
  have e : (fun x => one (rule.fills (rightOf x y (sortSides y (crossed sides y))))) =
      fun x => one (rule.fills (winding sides x y)) := by
    funext x; rw [rightOf_sortSides, ← winding_eq_rightOf]
  rw [e, length_sortSides] at h
  have len : ((crossed sides y).length : Rat) ≤ sides.length :=
    Rat.natCast_le_natCast.2 (List.length_filter_le ..)
  have hw : (0 : Rat) ≤ 1 / n := by
    rw [Rat.div_def]; have := Rat.inv_pos.2 (Rat.natCast_pos.2 hn); grind
  have := Rat.mul_le_mul_of_nonneg_right len hw
  unfold slice
  constructor <;> grind

theorem mean_bounds {n : Nat} (hn : 0 < n) (s : Rat) {f : Rat → Rat} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ mean n s f ∧ mean n s f ≤ 1 := by
  have hn' : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have hw : (0 : Rat) ≤ 1 / n := by rw [Rat.div_def]; have := Rat.inv_pos.2 hn'; grind
  have h1 := sum_nonneg (n := n) fun k _ => (h (s + (k + 1 / 2) * (1 / n))).1
  have h2 := sum_le (n := n) fun k _ => (h (s + (k + 1 / 2) * (1 / n))).2
  rw [sum_const] at h2
  have h3 := Rat.mul_nonneg hw h1
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 hw
  unfold mean
  constructor
  · exact h3
  · have : (n : Rat) ≠ 0 := by grind
    have : 1 / (n : Rat) * (n * 1) = 1 := by grind
    grind

theorem slice_bounds (rule : FillRule) (sides : List Side) (l y : Rat) :
    0 ≤ slice rule sides l (l + 1) y ∧ slice rule sides l (l + 1) y ≤ 1 := by
  constructor
  · have : 0 - slice rule sides l (l + 1) y ≤ 0 := nonpos_of_le_div (C := sides.length) fun n hn => by
      have h1 := (mean_slice rule sides hn l y).1
      have h2 := (mean_bounds hn l (f := fun x => one (rule.fills (winding sides x y))) fun x => one_bounds _).1
      grind
    grind
  · have : slice rule sides l (l + 1) y - 1 ≤ 0 := nonpos_of_le_div (C := sides.length) fun n hn => by
      have h1 := (mean_slice rule sides hn l y).2
      have h2 := (mean_bounds hn l (f := fun x => one (rule.fills (winding sides x y))) fun x => one_bounds _).2
      grind
    grind

/-! ## From line to line

Between two neighbouring heights of `heights`, the same sides are crossed, in the same order, and each is on the same side
of the pixel's left and right edges. So the slice is a sum of straight lines there. -/

/-- Nothing in `cuts` is strictly between `u` and `v`. -/
def Free (cuts : List Rat) (u v : Rat) : Prop := ∀ c ∈ cuts, c ≤ u ∨ v ≤ c

/-- A straight line is on one side of `x` where it does not reach it. -/
theorem lt_iff_of_free {base slope x u v y z : Rat} (h : Free (reaches base slope x) u v) (hy : u < y ∧ y < v)
    (hz : u < z ∧ z < v) : (base + slope * y < x ↔ base + slope * z < x) ∧ (x < base + slope * y ↔ x < base + slope * z) := by
  by_cases h0 : slope = 0
  · subst h0; constructor <;> grind
  · simp only [reaches, h0, ite_false, Free, List.mem_singleton, forall_eq] at h
    generalize hc : (x - base) / slope = c at h
    have e : x = base + slope * c := by
      rw [← hc, Rat.mul_comm, Rat.div_mul_cancel h0]; grind
    subst e
    have sign : slope < 0 ∨ 0 < slope := by grind
    rcases sign with hs | hs
    · have k : ∀ a b : Rat, base + slope * a < base + slope * b ↔ b < a := by
        intro a b
        have := Rat.mul_lt_mul_left (a := a) (b := b) (c := -slope) (by grind)
        grind
      rw [k, k, k, k]
      constructor <;> grind
    · have k : ∀ a b : Rat, base + slope * a < base + slope * b ↔ a < b := by
        intro a b
        have := Rat.mul_lt_mul_left (a := a) (b := b) (c := slope) hs
        grind
      rw [k, k, k, k]
      constructor <;> grind

theorem crossed_congr {sides : List Side} {y z : Rat} (h : ∀ s ∈ sides, s.meets y = s.meets z) :
    crossed sides y = crossed sides z := List.filter_congr h

theorem insertSide_congr {y z : Rat} {s : Side} {l : List Side}
    (h : ∀ t ∈ l, (s.xAt y ≤ t.xAt y ↔ s.xAt z ≤ t.xAt z)) : insertSide y s l = insertSide z s l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h1 := h t (by simp)
    simp only [insertSide, h1, ih fun u hu => h u (by simp [hu])]

theorem sortSides_congr {y z : Rat} {l : List Side}
    (h : ∀ s ∈ l, ∀ t ∈ l, (s.xAt y ≤ t.xAt y ↔ s.xAt z ≤ t.xAt z)) : sortSides y l = sortSides z l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [sortSides]
    rw [ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])]
    exact insertSide_congr fun t ht => h s (by simp) t (by simp [mem_sortSides.1 ht])

theorem Affine.const (c : Rat) (u v : Rat) : Affine (fun _ => c) u v := ⟨c, 0, fun _ _ _ => by grind⟩

theorem Affine.add {f g : Rat → Rat} {u v : Rat} (hf : Affine f u v) (hg : Affine g u v) :
    Affine (fun y => f y + g y) u v := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  exact ⟨a + c, b + d, fun y h1 h2 => by simp only [hf y h1 h2, hg y h1 h2]; grind⟩

theorem Affine.mul {f : Rat → Rat} {u v : Rat} (c : Rat) (hf : Affine f u v) : Affine (fun y => c * f y) u v := by
  obtain ⟨a, b, hf⟩ := hf
  exact ⟨c * a, c * b, fun y h1 h2 => by simp only [hf y h1 h2]; grind⟩

theorem Affine.congr {f g : Rat → Rat} {u v : Rat} (h : ∀ y, u < y → y < v → f y = g y) (hg : Affine g u v) :
    Affine f u v := by
  obtain ⟨a, b, hg⟩ := hg
  exact ⟨a, b, fun y h1 h2 => by rw [h y h1 h2, hg y h1 h2]⟩

/-- A side that does not reach the pixel's left and right edges between two heights stays left of the pixel, in it or
right of it. -/
theorem affine_clamp {s : Side} {l r u v : Rat} (hl : Free (reaches s.base s.slope l) u v)
    (hr : Free (reaches s.base s.slope r) u v) : Affine (fun y => clamp l r (s.xAt y) - l) u v := by
  by_cases huv : u < v
  · have hm : u < (u + v) / 2 ∧ (u + v) / 2 < v := by constructor <;> grind
    generalize (u + v) / 2 = m at hm
    by_cases h1 : s.xAt m < l
    · refine Affine.congr (g := fun _ => 0) (fun y a b => ?_) (Affine.const _ _ _)
      have : s.xAt y < l := (lt_iff_of_free hl ⟨a, b⟩ hm).1.2 h1
      simp only [clamp, this, ite_true]; grind
    · by_cases h2 : r < s.xAt m
      · refine Affine.congr (g := fun _ => r - l) (fun y a b => ?_) (Affine.const _ _ _)
        have h3 : r < s.xAt y := (lt_iff_of_free hr ⟨a, b⟩ hm).2.2 h2
        have h4 : ¬ s.xAt y < l := fun h => h1 ((lt_iff_of_free hl ⟨a, b⟩ hm).1.1 h)
        simp only [clamp, h3, h4, ite_true, ite_false]
      · refine ⟨s.base - l, s.slope, fun y a b => ?_⟩
        have h3 : ¬ r < s.xAt y := fun h => h2 ((lt_iff_of_free hr ⟨a, b⟩ hm).2.1 h)
        have h4 : ¬ s.xAt y < l := fun h => h1 ((lt_iff_of_free hl ⟨a, b⟩ hm).1.1 h)
        simp only [clamp, h3, h4, ite_false]
        simp only [Side.xAt]
        grind
  · exact ⟨0, 0, fun y a b => by grind⟩

theorem affine_filledLength (rule : FillRule) {sides : List Side} {l r u v : Rat}
    (h : ∀ s ∈ sides, Free (reaches s.base s.slope l) u v ∧ Free (reaches s.base s.slope r) u v) :
    Affine (fun y => filledLength rule l r y sides) u v := by
  induction sides with
  | nil => exact Affine.const _ _ _
  | cons s sides ih =>
    exact ((affine_clamp (h s (by simp)).1 (h s (by simp)).2).mul _).add (ih fun t ht => h t (by simp [ht]))

/-- Where no height of `heights` comes in between, a slice is a straight line. -/
theorem affine_slice (rule : FillRule) {sides : List Side} {l r u v : Rat} (h : Free (heights sides l r) u v) :
    Affine (slice rule sides l r) u v := by
  have side : ∀ s ∈ sides, (s.top ≤ u ∨ v ≤ s.top) ∧ (s.bottom ≤ u ∨ v ≤ s.bottom) ∧
      Free (reaches s.base s.slope l) u v ∧ Free (reaches s.base s.slope r) u v ∧
      ∀ t ∈ sides, Free (meetings s t) u v := by
    intro s hs
    have k : ∀ c, (c = s.top ∨ c = s.bottom ∨ c ∈ reaches s.base s.slope l ∨ c ∈ reaches s.base s.slope r ∨
        ∃ t ∈ sides, c ∈ meetings s t) → c ≤ u ∨ v ≤ c := by
      intro c hc
      apply h c
      simp only [heights, List.mem_flatMap, List.mem_cons, List.mem_append]
      refine ⟨s, hs, ?_⟩
      grind
    refine ⟨k _ (by simp), k _ (by simp), fun c hc => k c (by simp [hc]), fun c hc => k c (by simp [hc]),
      fun t ht c hc => k c ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, hc⟩)))
  by_cases huv : u < v
  · have hm : u < (u + v) / 2 ∧ (u + v) / 2 < v := by constructor <;> grind
    generalize (u + v) / 2 = m at hm
    refine Affine.congr (g := fun y => filledLength rule l r y (sortSides m (crossed sides m))) (fun y a b => ?_) ?_
    · have e1 : crossed sides y = crossed sides m := by
        apply crossed_congr
        intro s hs
        have ⟨h1, h2, _⟩ := side s hs
        have k1 : s.top ≤ y ↔ s.top ≤ m := by constructor <;> grind
        have k2 : y < s.bottom ↔ m < s.bottom := by constructor <;> grind
        simp only [Side.meets, k1, k2]
      have e2 : sortSides y (crossed sides m) = sortSides m (crossed sides m) := by
        apply sortSides_congr
        intro s hs t ht
        have h1 := (side s (List.mem_filter.1 hs).1).2.2.2.2 t (List.mem_filter.1 ht).1
        have h2 := (lt_iff_of_free h1 ⟨a, b⟩ hm).2
        have k : ∀ z, s.xAt z ≤ t.xAt z ↔ ¬ 0 < (s.base - t.base) + (s.slope - t.slope) * z := by
          intro z; simp only [Side.xAt]; constructor <;> grind
        rw [k, k, h2]
      simp only [slice, e1, e2]
    · apply affine_filledLength
      intro s hs
      have := side s (List.mem_filter.1 (mem_sortSides.1 hs)).1
      exact ⟨this.2.2.1, this.2.2.2.1⟩
  · exact ⟨0, 0, fun y a b => by grind⟩

/-! ## The whole pixel -/

theorem mem_cutsWithin {cuts : List Rat} {above below c : Rat} :
    c ∈ cutsWithin cuts above below ↔ c ∈ cuts ∧ above < c ∧ c < below := by
  simp [cutsWithin]

theorem ascending_cutsWithin (cuts : List Rat) (above below : Rat) : Ascending (cutsWithin cuts above below) := by
  have h := List.pairwise_mergeSort (le := fun a b : Rat => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact Rat.le_trans h1 h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Rat.le_total)
    (cuts.filter fun c => decide (above < c) && decide (c < below))
  exact h.imp fun h => by simpa using h

theorem straight_slice (rule : FillRule) (sides : List Side) (l r above below : Rat) :
    Straight (slice rule sides l r) (cutsWithin (heights sides l r) above below) above below := by
  intro u v hu huv hv hfree
  apply affine_slice
  intro c hc
  by_cases h : above < c ∧ c < below
  · exact hfree c (mem_cutsWithin.2 ⟨hc, h⟩)
  · grind

/-- The sides beside a row do not matter in it. -/
theorem winding_sidesWithin (sides : List Side) {above below y : Rat} (h1 : above < y) (h2 : y < below) (x : Rat) :
    winding (sidesWithin sides above below) x y = winding sides x y := by
  induction sides with
  | nil => rfl
  | cons s sides ih =>
    simp only [sidesWithin, List.filter_cons] at ih ⊢
    split
    · simp only [winding, ih]
    · rename_i h
      have : s.meets y = false := by
        simp only [Side.meets, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
        grind
      simp only [winding, ih, this, Bool.false_and, Bool.false_eq_true, ite_false]
      omega

theorem length_reaches_le (base slope x : Rat) : (reaches base slope x).length ≤ 1 := by
  unfold reaches; split <;> simp

theorem length_heights_le (sides : List Side) (l r : Rat) :
    (heights sides l r).length ≤ sides.length * (sides.length + 4) := by
  have inner : ∀ (s : Side) (ts : List Side), (ts.flatMap (meetings s)).length ≤ ts.length := by
    intro s ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have := length_reaches_le (s.base - t.base) (s.slope - t.slope) 0
      simp only [List.flatMap_cons, List.length_append, List.length_cons, meetings] at ih ⊢
      omega
  have outer : ∀ ts : List Side, (ts.flatMap fun s =>
      s.top :: s.bottom :: (reaches s.base s.slope l ++ reaches s.base s.slope r ++ sides.flatMap (meetings s))).length ≤
        ts.length * (sides.length + 4) := by
    intro ts
    induction ts with
    | nil => simp
    | cons s ts ih =>
      have h1 := length_reaches_le s.base s.slope l
      have h2 := length_reaches_le s.base s.slope r
      have h3 := inner s sides
      have e : (ts.length + 1) * (sides.length + 4) = ts.length * (sides.length + 4) + (sides.length + 4) := by grind
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  exact outer sides

/-- The mean over a pixel of the values in the centres of its n × n equal cells. -/
def mean₂ (n : Nat) (i j : Rat) (f : Rat → Rat → Rat) : Rat := mean n j fun y => mean n i fun x => f x y

theorem mean_le {n : Nat} (hn : 0 < n) (s : Rat) {f g : Rat → Rat} {e : Rat} (h : ∀ y, f y - g y ≤ e) :
    mean n s f - mean n s g ≤ e := by
  have hn' : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have hw : (0 : Rat) ≤ 1 / n := by rw [Rat.div_def]; have := Rat.inv_pos.2 hn'; grind
  have h1 := sum_le (n := n) fun k _ => h (s + (k + 1 / 2) * (1 / n))
  rw [sum_const, sum_sub] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hw
  have : (n : Rat) ≠ 0 := by grind
  have : 1 / (n : Rat) * (n * e) = e := by grind
  unfold mean
  grind

theorem mean_congr {n : Nat} {s : Rat} {f g : Rat → Rat}
    (h : ∀ k : Nat, k < n → f (s + (k + 1 / 2) * (1 / n)) = g (s + (k + 1 / 2) * (1 / n))) : mean n s f = mean n s g := by
  unfold mean; rw [sum_congr h]

/-- The centres of the cells are strictly inside. -/
theorem centre_inside {n : Nat} (s : Rat) {k : Nat} (hk : k < n) :
    s < s + ((k : Rat) + 1 / 2) * (1 / n) ∧ s + ((k : Rat) + 1 / 2) * (1 / n) < s + 1 := by
  have hn : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hw : (0 : Rat) < 1 / n := by rw [Rat.div_def]; have := Rat.inv_pos.2 hn; grind
  have hk' : ((k : Rat) + 1 / 2) < n := by
    have : ((k + 1 : Nat) : Rat) ≤ n := Rat.natCast_le_natCast.2 hk
    push_cast at this
    grind
  have h0 : (0 : Rat) < (k : Rat) + 1 / 2 := by have : (0 : Rat) ≤ k := Rat.natCast_nonneg; grind
  have h1 := Rat.mul_pos h0 hw
  have h2 := Rat.mul_lt_mul_of_pos_right hk' hw
  have : (n : Rat) * (1 / n) = 1 := by have : (n : Rat) ≠ 0 := by grind
                                       grind
  constructor <;> grind

theorem mean_coverage (rule : FillRule) (edges : List Edge) (i j : Int) {n : Nat} (hn : 0 < n) :
    let e := (edges.length * edges.length + 5 * edges.length : Rat) * (1 / n)
    let m := mean₂ n i j fun x y => one (inside rule edges ⟨x, y⟩)
    m - coverage rule edges i j ≤ e ∧ coverage rule edges i j - m ≤ e := by
  intro e m
  have hw : (0 : Rat) ≤ 1 / n := by rw [Rat.div_def]; have := Rat.inv_pos.2 (Rat.natCast_pos.2 hn); grind
  let sides := sidesWithin (sidesOf edges) j (j + 1)
  let cuts := cutsWithin (heights sides i (i + 1)) j (j + 1)
  -- Only the sides in the row count.
  have e1 : m = mean n j fun y => mean n i fun x => one (rule.fills (winding sides x y)) := by
    apply mean_congr
    intro k hk
    have ⟨h1, h2⟩ := centre_inside (j : Rat) hk
    simp only [inside, sides, winding_sidesWithin _ h1 h2]
  -- Line by line, the points inside are the slice.
  have h1 := mean_le hn j fun y => (mean_slice rule sides hn i y).1
  have h2 := mean_le hn j fun y => (mean_slice rule sides hn i y).2
  -- From line to line, the slices are the integral.
  have h3 := riemann (n := n) (w := 1 / n) (s := j) (cuts := cuts) hw
    (by rw [cells hn]; exact straight_slice rule sides i (i + 1) j (j + 1)) (ascending_cutsWithin ..)
    fun y => slice_bounds rule sides i y
  rw [cells hn] at h3
  have h3 : mean n j (slice rule sides i (i + 1)) - coverage rule edges i j ≤ cuts.length * (1 / n) ∧
      coverage rule edges i j - mean n j (slice rule sides i (i + 1)) ≤ cuts.length * (1 / n) := h3
  -- How many sides and heights there are.
  have l1 : sides.length ≤ edges.length :=
    Nat.le_trans (List.length_filter_le ..) (List.length_filterMap_le ..)
  have l2 : cuts.length ≤ sides.length * (sides.length + 4) := by
    refine Nat.le_trans ?_ (length_heights_le sides i (i + 1))
    simp only [cuts, cutsWithin, List.length_mergeSort]
    exact List.length_filter_le ..
  have l3 : sides.length * (sides.length + 4) ≤ edges.length * (edges.length + 4) := Nat.mul_le_mul l1 (by omega)
  have l4 : sides.length + cuts.length ≤ edges.length * edges.length + 5 * edges.length := by grind
  have l5 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 l4) hw
  push_cast at l5
  constructor <;> grind

/-! ## The theorems -/

/-- The centres of the N × N equal cells of the pixel (i, j). -/
def centres (i j : Int) (N : Nat) : List Point :=
  (List.range N).flatMap fun b : Nat => (List.range N).map fun a : Nat => ⟨i + (2 * a + 1) / (2 * N), j + (2 * b + 1) / (2 * N)⟩

theorem countP_range (n : Nat) (p : Nat → Bool) : (((List.range n).countP p : Nat) : Rat) = sum n fun k => one (p k) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    push_cast
    rw [ih]
    simp only [sum, List.countP_singleton, one]
    split <;> simp

theorem countP_centres (i j : Int) {N : Nat} (hN : 0 < N) (p : Point → Bool) :
    (((centres i j N).countP p : Nat) : Rat) / (N * N) = mean₂ N i j fun x y => one (p ⟨x, y⟩) := by
  have hN' : (N : Rat) ≠ 0 := by have := Rat.natCast_pos.2 hN; grind
  have cell : ∀ k : Nat, (2 * (k : Rat) + 1) / (2 * N) = ((k : Rat) + 1 / 2) * (1 / N) := by intro k; grind
  have rows : ∀ m : Nat, ((((List.range m).flatMap fun b : Nat => (List.range N).map fun a : Nat =>
      (⟨i + (2 * a + 1) / (2 * N), j + (2 * b + 1) / (2 * N)⟩ : Point)).countP p : Nat) : Rat) =
      sum m fun b => sum N fun a => one (p ⟨i + (a + 1 / 2) * (1 / N), j + (b + 1 / 2) * (1 / N)⟩) := by
    intro m
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.countP_append]
      push_cast
      rw [ih]
      simp only [sum, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_map]
      rw [countP_range]
      simp only [Function.comp, cell]
  unfold centres
  rw [rows N]
  simp only [mean₂, mean, sum_mul]
  grind

/-- What it means that a function gives the area of what is inside in each pixel: of the centres of N × N equal cells of the pixel,
the share that is inside is that number, up to a constant over N. The constant depends on the number of edges alone. -/
def IsArea (f : FillRule → List Edge → Int → Int → Rat) : Prop :=
  ∀ rule edges i j N, 0 < N → ((((centres i j N).countP (inside rule edges) : Nat) : Rat) / (N * N) - f rule edges i j).abs ≤
    (edges.length * edges.length + 5 * edges.length) / N

/-- spec 065 FR2: exact coverage is area. -/
theorem exact_coverage_is_area : IsArea coverage := by
  intro rule edges i j N hN
  rw [countP_centres i j hN]
  have h := mean_coverage rule edges i j hN
  simp only at h
  have e : ((edges.length : Rat) * edges.length + 5 * edges.length) / N =
      (edges.length * edges.length + 5 * edges.length) * (1 / N) := by grind
  rw [e]
  unfold Rat.abs
  split <;> grind

/-- Two numbers that are never further apart than a constant over n are the same. -/
theorem eq_of_le_div {x y C : Rat} (h : ∀ n : Nat, 0 < n → x - y ≤ C * (1 / n) ∧ y - x ≤ C * (1 / n)) : x = y := by
  have h1 := nonpos_of_le_div fun n hn => (h n hn).1
  have h2 := nonpos_of_le_div fun n hn => (h n hn).2
  grind

/-- spec 065 FR2: `IsArea` leaves no choice: no other function gives the area. -/
theorem IsArea.eq_coverage {f : FillRule → List Edge → Int → Int → Rat} (h : IsArea f) : f = coverage := by
  funext rule edges i j
  apply eq_of_le_div (C := 2 * (edges.length * edges.length + 5 * edges.length))
  intro n hn
  have a := h rule edges i j n hn
  have b := exact_coverage_is_area rule edges i j n hn
  generalize ((((centres i j n).countP (inside rule edges) : Nat) : Rat) / (n * n)) = share at a b
  have e : ((edges.length : Rat) * edges.length + 5 * edges.length) / n =
      (edges.length * edges.length + 5 * edges.length) * (1 / n) := by grind
  rw [e] at a b
  unfold Rat.abs at a b
  constructor <;> split at a <;> split at b <;> grind

/-- What it means that a function gives a part of each pixel. -/
def IsShare (f : FillRule → List Edge → Int → Int → Rat) : Prop := ∀ rule edges i j, 0 ≤ f rule edges i j ∧ f rule edges i j ≤ 1

/-- spec 065 FR2: every coverage is between 0 and 1. -/
theorem coverage_between_0_and_1 : IsShare coverage := by
  intro rule edges i j
  have b := fun y => slice_bounds rule (sidesWithin (sidesOf edges) j (j + 1)) i y
  have h := integral_bounds (cuts := cutsWithin (heights (sidesWithin (sidesOf edges) j (j + 1)) i (i + 1)) j (j + 1))
    (s := (j : Rat)) (t := j + 1) (lo := 0) (hi := 1) (by grind) (fun y _ _ => b y)
  unfold coverage
  constructor <;> grind

theorem winding_append (l m : List Side) (x y : Rat) : winding (l ++ m) x y = winding l x y + winding m x y := by
  induction l with
  | nil => simp [winding]
  | cons s l ih => simp only [List.cons_append, winding, ih]; omega

/-- With the edges of two regions that have no common point, what is inside is what is inside of one of them. -/
theorem inside_append (rule : FillRule) {es fs : List Edge} {p : Point}
    (h : ¬ (inside rule es p = true ∧ inside rule fs p = true)) :
    one (inside rule (es ++ fs) p) = one (inside rule es p) + one (inside rule fs p) := by
  simp only [inside, sidesOf, List.filterMap_append, winding_append] at h ⊢
  generalize winding (es.filterMap Edge.side?) p.x p.y = a at h ⊢
  generalize winding (fs.filterMap Edge.side?) p.x p.y = b at h ⊢
  cases rule with
  | nonzero =>
    simp only [FillRule.fills, bne_iff_ne] at h ⊢
    by_cases ha : a = 0
    · subst ha; simp [one]; grind
    · have hb : b = 0 := by grind
      subst hb; simp [one]; grind
  | evenodd =>
    simp only [FillRule.fills, bne_iff_ne] at h ⊢
    by_cases ha : a % 2 = 0
    · have : (a + b) % 2 = b % 2 := by omega
      simp [one, ha, this]; grind
    · have hb : b % 2 = 0 := by grind
      have : (a + b) % 2 = a % 2 := by omega
      simp [one, hb, this]; grind

/-- What it means that the numbers of regions without a common point add up. -/
def AddsUp (f : FillRule → List Edge → Int → Int → Rat) : Prop :=
  ∀ rule es fs, (∀ p, ¬ (inside rule es p = true ∧ inside rule fs p = true)) → ∀ i j,
    f rule (es ++ fs) i j = f rule es i j + f rule fs i j

/-- spec 065 FR2: the coverages of regions without a common point add up. -/
theorem coverage_adds : AddsUp coverage := by
  intro rule es fs h i j
  apply eq_of_le_div (C := (es ++ fs).length * (es ++ fs).length + 5 * (es ++ fs).length +
    (es.length * es.length + 5 * es.length) + (fs.length * fs.length + 5 * fs.length))
  intro n hn
  have h1 := mean_coverage rule (es ++ fs) i j hn
  have h2 := mean_coverage rule es i j hn
  have h3 := mean_coverage rule fs i j hn
  have e : (mean₂ n i j fun x y => one (inside rule (es ++ fs) ⟨x, y⟩)) =
      (mean₂ n i j fun x y => one (inside rule es ⟨x, y⟩)) + mean₂ n i j fun x y => one (inside rule fs ⟨x, y⟩) := by
    simp only [inside_append rule (h _), mean₂, mean, sum_add, sum_mul]
    grind
  simp only [e] at h1 h2 h3
  constructor <;> grind

end Raster
