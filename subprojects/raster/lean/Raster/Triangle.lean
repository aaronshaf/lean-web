import Raster.Area

/-!
# The coverage of a triangle

A triangle covers no more of a pixel than its whole area, which half a determinant gives. Two flattenings of a curve differ by
triangles, so this bounds the error of a flattening (`Raster.Curve`).
-/

namespace Raster

/-- Twice the area of the triangle a, b, c, with a sign for the way it turns. -/
def cross (a b c : Point) : Rat := (b.x - a.x) * (c.y - a.y) - (c.x - a.x) * (b.y - a.y)

/-- The edges of a triangle. -/
def triangle (a b c : Point) : List Edge := [⟨a, b⟩, ⟨b, c⟩, ⟨c, a⟩]

/-- Edges that have the same points inside have the same coverage. -/
theorem coverage_congr {rule rule' : FillRule} {es fs : List Edge} (h : ∀ p, inside rule es p = inside rule' fs p)
    (i j : Int) : coverage rule es i j = coverage rule' fs i j := by
  apply eq_of_le_div (C := (es.length * es.length + 5 * es.length) + (fs.length * fs.length + 5 * fs.length))
  intro n hn
  have h1 := mean_coverage rule es i j hn
  have h2 := mean_coverage rule' fs i j hn
  simp only [h] at h1 h2
  constructor <;> grind

/-- The winding number that one edge gives. -/
def windingOf (a b : Point) (x y : Rat) : Int := winding (sidesOf [⟨a, b⟩]) x y

theorem winding_cons_edge (e : Edge) (es : List Edge) (x y : Rat) :
    winding (sidesOf (e :: es)) x y = windingOf e.a e.b x y + winding (sidesOf es) x y := by
  have : sidesOf (e :: es) = sidesOf [e] ++ sidesOf es := by simp [sidesOf, List.filterMap_cons]; split <;> rfl
  rw [this, winding_append]
  rfl

/-- Whether the half line from (x, y) to the right crosses the side between `p` and `q`, where `p` is the upper end. -/
def hits (p q : Point) (x y : Rat) : Bool :=
  decide (p.y ≤ y) && decide (y < q.y) && decide (x < (Side.between p q 1).xAt y)

theorem windingOf_eq (a b : Point) (x y : Rat) : windingOf a b x y =
    if a.y < b.y then (if hits a b x y then 1 else 0) else if b.y < a.y then (if hits b a x y then -1 else 0) else 0 := by
  have one_side : ∀ (p q : Point) (d : Int), winding [Side.between p q d] x y = if hits p q x y then d else 0 := by
    intro p q d
    have : winding [Side.between p q d] x y = (if hits p q x y then d else 0) + 0 := rfl
    omega
  unfold windingOf sidesOf
  simp only [List.filterMap_cons, List.filterMap_nil, Edge.side?]
  by_cases h1 : a.y < b.y
  · simp only [h1, ite_true, one_side]
  · by_cases h2 : b.y < a.y
    · simp only [h1, h2, ite_true, ite_false, one_side]
    · simp only [h1, h2, ite_false]; rfl

/-- An edge the other way round counts the other way. -/
theorem windingOf_swap (a b : Point) (x y : Rat) : windingOf b a x y = - windingOf a b x y := by
  rw [windingOf_eq, windingOf_eq]
  by_cases h1 : a.y < b.y
  · have h2 : ¬ b.y < a.y := by grind
    simp only [h1, h2, ite_true, ite_false]
    cases hits a b x y <;> simp
  · by_cases h2 : b.y < a.y
    · simp only [h1, h2, ite_true, ite_false]
      cases hits b a x y <;> simp
    · simp only [h1, h2, ite_false]; rfl

theorem winding_triangle (a b c : Point) (x y : Rat) :
    winding (sidesOf (triangle a b c)) x y = windingOf a b x y + windingOf b c x y + windingOf c a x y := by
  simp only [triangle, winding_cons_edge]
  have : winding (sidesOf []) x y = 0 := rfl
  omega

theorem inside_triangle (a b c p : Point) :
    inside .nonzero (triangle a b c) p = (windingOf a b p.x p.y + windingOf b c p.x p.y + windingOf c a p.x p.y != 0) := by
  simp only [inside, FillRule.fills, winding_triangle]

theorem inside_triangle_rotate (a b c p : Point) :
    inside .nonzero (triangle b c a) p = inside .nonzero (triangle a b c) p := by
  rw [Bool.eq_iff_iff, inside_triangle, inside_triangle, bne_iff_ne, bne_iff_ne]
  constructor <;> intro <;> omega

theorem inside_triangle_swap (a b c p : Point) :
    inside .nonzero (triangle b a c) p = inside .nonzero (triangle a b c) p := by
  rw [Bool.eq_iff_iff, inside_triangle, inside_triangle, bne_iff_ne, bne_iff_ne]
  rw [windingOf_swap a b, windingOf_swap c a, windingOf_swap b c]
  constructor <;> intro <;> omega

/-- The width of a triangle at height `y`, as a part of its largest width: from 0 at its top to 1 at its middle corner
and back. -/
def tent (top middle bottom y : Rat) : Rat :=
  if y < top then 0
  else if y < middle then (y - top) / (middle - top)
  else if y < bottom then (bottom - y) / (bottom - middle)
  else 0

theorem div_bounds {a b : Rat} (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : 0 < b) : 0 ≤ a / b ∧ a / b ≤ 1 := by
  have hb' := Rat.inv_pos.2 hb
  have h2 := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hb')
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hb')
  have h4 := Rat.mul_inv_cancel b (by grind)
  rw [Rat.div_def]
  constructor <;> grind

theorem tent_bounds {top middle bottom : Rat} (y : Rat) : 0 ≤ tent top middle bottom y ∧ tent top middle bottom y ≤ 1 := by
  unfold tent
  split
  · constructor <;> grind
  · split
    · exact div_bounds (by grind) (by grind) (by grind)
    · split
      · exact div_bounds (by grind) (by grind) (by grind)
      · constructor <;> grind

theorem straight_tent (top middle bottom s t : Rat) :
    Straight (tent top middle bottom) [top, middle, bottom] s t := by
  intro u v _ huv _ hfree
  have a := hfree top (by simp)
  have b := hfree middle (by simp)
  have c := hfree bottom (by simp)
  rcases a with a | a
  · rcases b with b | b
    · rcases c with c | c
      · exact ⟨0, 0, fun y _ _ => by
          have e1 : ¬ y < top := by grind
          have e2 : ¬ y < middle := by grind
          have e3 : ¬ y < bottom := by grind
          simp only [tent, e1, e2, e3, ite_false]; grind⟩
      · exact ⟨bottom / (bottom - middle), -(1 / (bottom - middle)), fun y _ _ => by
          have e1 : ¬ y < top := by grind
          have e2 : ¬ y < middle := by grind
          have e3 : y < bottom := by grind
          simp only [tent, e1, e2, e3, ite_false, ite_true, Rat.div_def]; grind⟩
    · exact ⟨-(top / (middle - top)), 1 / (middle - top), fun y _ _ => by
        have e1 : ¬ y < top := by grind
        have e2 : y < middle := by grind
        simp only [tent, e1, e2, ite_false, ite_true, Rat.div_def]; grind⟩
  · exact ⟨0, 0, fun y _ _ => by
      have e1 : y < top := by grind
      simp only [tent, e1, ite_true]; grind⟩

/-- The integral of a tent is half its height, at most, wherever it is taken. -/
theorem integral_tent_le {top middle bottom : Rat} (h1 : top ≤ middle) (h2 : middle ≤ bottom) {s t : Rat} (hst : s ≤ t) :
    integral (tent top middle bottom) [top, middle, bottom] s t ≤ (bottom - top) / 2 := by
  have asc : Ascending [top, middle, bottom] := by
    simp only [Ascending, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨h1, Rat.le_trans h1 h2⟩, h2⟩
  -- Take it from above the tent to below it: that only adds to it.
  have ⟨lo, l1, l2⟩ : ∃ lo, lo < s ∧ lo < top := ⟨(if s < top then s else top) - 1, by grind, by grind⟩
  have ⟨hi, k1, k2⟩ : ∃ hi, t < hi ∧ bottom < hi := ⟨(if t < bottom then bottom else t) + 1, by grind, by grind⟩
  have e1 := integral_split (straight_tent top middle bottom lo hi) asc (m := s) (by grind) (by grind)
  have e2 := integral_split (straight_tent top middle bottom s hi) asc (m := t) (by grind) (by grind)
  have p1 := (integral_bounds (f := tent top middle bottom) (cuts := [top, middle, bottom]) (s := lo) (t := s) (lo := 0)
    (hi := 1) (by grind) fun y _ _ => tent_bounds y).1
  have p2 := (integral_bounds (f := tent top middle bottom) (cuts := [top, middle, bottom]) (s := t) (t := hi) (lo := 0)
    (hi := 1) (by grind) fun y _ _ => tent_bounds y).1
  have whole : integral (tent top middle bottom) [top, middle, bottom] lo hi = (bottom - top) / 2 := by
    have c1 : ¬ top ≤ lo := by grind
    have c2 : ¬ hi ≤ top := by grind
    have c3 : ¬ hi ≤ middle := by grind
    have c4 : ¬ hi ≤ bottom := by grind
    have t1 : tent top middle bottom ((lo + top) / 2) = 0 := by
      have : (lo + top) / 2 < top := by grind
      simp only [tent, this, ite_true]
    have t4 : tent top middle bottom ((bottom + hi) / 2) = 0 := by
      have e1 : ¬ (bottom + hi) / 2 < top := by grind
      have e2 : ¬ (bottom + hi) / 2 < middle := by grind
      have e3 : ¬ (bottom + hi) / 2 < bottom := by grind
      simp only [tent, e1, e2, e3, ite_false]
    have t2 : top < middle → (middle - top) * tent top middle bottom ((top + middle) / 2) = (middle - top) / 2 := by
      intro h
      have e1 : ¬ (top + middle) / 2 < top := by grind
      have e2 : (top + middle) / 2 < middle := by grind
      have e3 : middle - top ≠ 0 := by grind
      simp only [tent, e1, e2, ite_false, ite_true]
      grind
    have t3 : middle < bottom → (bottom - middle) * tent top middle bottom ((middle + bottom) / 2) = (bottom - middle) / 2 := by
      intro h
      have e1 : ¬ (middle + bottom) / 2 < top := by grind
      have e2 : ¬ (middle + bottom) / 2 < middle := by grind
      have e3 : (middle + bottom) / 2 < bottom := by grind
      have e4 : bottom - middle ≠ 0 := by grind
      simp only [tent, e1, e2, e3, ite_false, ite_true]
      grind
    simp only [integral, c1, c2, c3, c4, ite_false, t1]
    by_cases m1 : middle ≤ top
    · have : middle = top := by grind
      subst this
      simp only [Rat.le_refl, ite_true]
      by_cases m2 : bottom ≤ middle
      · have : bottom = middle := by grind
        subst this
        simp only [Rat.le_refl, ite_true, t4]; grind
      · simp only [m2, ite_false, t3 (by grind), t4]; grind
    · simp only [m1, ite_false, t2 (by grind)]
      by_cases m2 : bottom ≤ middle
      · have : bottom = middle := by grind
        subst this
        simp only [Rat.le_refl, ite_true, t4]; grind
      · simp only [m2, ite_false, t3 (by grind), t4]; grind
  grind

theorem inv_nonneg_of_pos {n : Nat} (hn : 0 < n) : (0 : Rat) ≤ 1 / n := by
  rw [Rat.div_def]; have := Rat.inv_pos.2 (Rat.natCast_pos.2 hn); grind

/-- On one line, the share of points between two places is no more than their distance, up to one point for each. -/
theorem mean_between {n : Nat} (hn : 0 < n) (l p q d : Rat) (h1 : p - q ≤ d) (h2 : q - p ≤ d) :
    mean n l (fun x => one (decide (x < p) != decide (x < q))) ≤ d + 2 * (1 / n) := by
  have order : ∀ p q : Rat, p ≤ q →
      mean n l (fun x => one (decide (x < p) != decide (x < q))) ≤ (q - p) + 2 * (1 / n) := by
    intro p q hpq
    have e : (fun x => one (decide (x < p) != decide (x < q))) =
        fun x => one (decide (x < q)) - one (decide (x < p)) := by
      funext x
      by_cases a : x < p
      · have b : x < q := by grind
        simp only [a, b, one]; grind
      · by_cases b : x < q <;> simp only [a, b, one] <;> grind
    have e2 : mean n l (fun x => one (decide (x < p) != decide (x < q))) =
        mean n l (fun x => one (decide (x < q))) - mean n l (fun x => one (decide (x < p))) := by
      rw [e]; simp only [mean, sum_sub]; grind
    have a := (mean_left_of hn l q).1
    have b := (mean_left_of hn l p).2
    have c : clamp l (l + 1) q - clamp l (l + 1) p ≤ q - p := by unfold clamp; grind
    grind
  by_cases h : p ≤ q
  · have := order p q h; grind
  · have := order q p (by grind)
    have e : (fun x => one (decide (x < p) != decide (x < q))) = fun x => one (decide (x < q) != decide (x < p)) := by
      funext x; cases decide (x < p) <;> cases decide (x < q) <;> rfl
    rw [e]; grind

theorem abs_scale {k x : Rat} (hk : 0 ≤ k) : k * x ≤ k * x.abs ∧ -(k * x) ≤ k * x.abs := by
  have h1 : x ≤ x.abs := by unfold Rat.abs; split <;> grind
  have h2 : -x ≤ x.abs := by unfold Rat.abs; split <;> grind
  have a := Rat.mul_le_mul_of_nonneg_left h1 hk
  have b := Rat.mul_le_mul_of_nonneg_left h2 hk
  constructor <;> grind

/-- On one line, a triangle with its corners from top to bottom covers no more than its width there. -/
theorem mean_triangle_row {a b c : Point} (h1 : a.y ≤ b.y) (h2 : b.y ≤ c.y) (h3 : a.y < c.y) {n : Nat} (hn : 0 < n)
    (l y : Rat) : mean n l (fun x => one (inside .nonzero (triangle a b c) ⟨x, y⟩)) ≤
      (cross a b c).abs / (c.y - a.y) * tent a.y b.y c.y y + 2 * (1 / n) := by
  have hn' := inv_nonneg_of_pos hn
  have ne3 : c.y - a.y ≠ 0 := by grind
  have pos3 := Rat.inv_pos.2 (show 0 < c.y - a.y by grind)
  by_cases y1 : y < a.y
  · -- Above the triangle.
    have e : (fun x => one (inside .nonzero (triangle a b c) ⟨x, y⟩)) = fun _ => 0 := by
      funext x
      have : inside .nonzero (triangle a b c) ⟨x, y⟩ = false := by
        have k1 : ¬ a.y ≤ y := by grind
        have k2 : ¬ b.y ≤ y := by grind
        have k3 : ¬ c.y ≤ y := by grind
        simp only [inside_triangle, windingOf_eq, hits, k1, k2, k3, decide_false, Bool.false_and, Bool.false_eq_true,
          ite_false, ite_self]
        rfl
      rw [this]; rfl
    rw [e]
    simp only [mean, sum_const, tent, y1, ite_true]
    grind
  by_cases y2 : y < b.y
  · -- Between the sides a b and a c.
    have pos2 : 0 < b.y - a.y := by grind
    have ne2 : b.y - a.y ≠ 0 := by grind
    have e : (fun x => one (inside .nonzero (triangle a b c) ⟨x, y⟩)) = fun x =>
        one (decide (x < (Side.between a b 1).xAt y) != decide (x < (Side.between a c 1).xAt y)) := by
      funext x
      have k1 : a.y ≤ y := by grind
      have k2 : ¬ b.y ≤ y := by grind
      have k3 : y < c.y := by grind
      have k4 : a.y < b.y := by grind
      have k5 : ¬ c.y < b.y := by grind
      have k6 : ¬ c.y < a.y := by grind
      have k7 : ¬ c.y ≤ y := by grind
      simp only [inside_triangle, windingOf_eq, hits, y2, k1, k2, k3, k4, k5, k6, k7, h3, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, ite_self, decide_eq_true_eq]
      congr 1
      by_cases u : x < (Side.between a b 1).xAt y <;> by_cases v : x < (Side.between a c 1).xAt y <;> simp [u, v]
    have w : (Side.between a b 1).xAt y - (Side.between a c 1).xAt y =
        (y - a.y) / (b.y - a.y) * (c.y - a.y)⁻¹ * cross a b c := by
      simp only [Side.xAt, Side.between, cross]
      grind
    have k := (div_bounds (a := y - a.y) (b := b.y - a.y) (by grind) (by grind) pos2).1
    have s := abs_scale (x := cross a b c) (Rat.mul_nonneg k (Rat.le_of_lt pos3))
    have t : tent a.y b.y c.y y = (y - a.y) / (b.y - a.y) := by simp only [tent, y1, y2, ite_true, ite_false]
    rw [e, t]
    refine Rat.le_trans (mean_between hn l _ _ _ ?_ ?_) Rat.le_refl
    · rw [w, Rat.div_def (cross a b c).abs]; grind
    · have : (Side.between a c 1).xAt y - (Side.between a b 1).xAt y =
          -((y - a.y) / (b.y - a.y) * (c.y - a.y)⁻¹ * cross a b c) := by rw [← w]; grind
      rw [this, Rat.div_def (cross a b c).abs]; grind
  by_cases y3 : y < c.y
  · -- Between the sides b c and a c.
    have pos2 : 0 < c.y - b.y := by grind
    have ne2 : c.y - b.y ≠ 0 := by grind
    have e : (fun x => one (inside .nonzero (triangle a b c) ⟨x, y⟩)) = fun x =>
        one (decide (x < (Side.between b c 1).xAt y) != decide (x < (Side.between a c 1).xAt y)) := by
      funext x
      have k1 : a.y ≤ y := by grind
      have k2 : b.y ≤ y := by grind
      have k3 : b.y < c.y := by grind
      have k4 : ¬ b.y < a.y := by grind
      have k6 : ¬ c.y < a.y := by grind
      simp only [inside_triangle, windingOf_eq, hits, y2, y3, k1, k2, k3, k4, k6, h3, decide_true, decide_false,
        Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, ite_self, decide_eq_true_eq]
      congr 1
      by_cases u : x < (Side.between b c 1).xAt y <;> by_cases v : x < (Side.between a c 1).xAt y <;> simp [u, v]
    have w : (Side.between b c 1).xAt y - (Side.between a c 1).xAt y =
        (c.y - y) / (c.y - b.y) * (c.y - a.y)⁻¹ * cross a b c := by
      simp only [Side.xAt, Side.between, cross]
      grind
    have k := (div_bounds (a := c.y - y) (b := c.y - b.y) (by grind) (by grind) pos2).1
    have s := abs_scale (x := cross a b c) (Rat.mul_nonneg k (Rat.le_of_lt pos3))
    have t : tent a.y b.y c.y y = (c.y - y) / (c.y - b.y) := by simp only [tent, y1, y2, y3, ite_true, ite_false]
    rw [e, t]
    refine Rat.le_trans (mean_between hn l _ _ _ ?_ ?_) Rat.le_refl
    · rw [w, Rat.div_def (cross a b c).abs]; grind
    · have : (Side.between a c 1).xAt y - (Side.between b c 1).xAt y =
          -((c.y - y) / (c.y - b.y) * (c.y - a.y)⁻¹ * cross a b c) := by rw [← w]; grind
      rw [this, Rat.div_def (cross a b c).abs]; grind
  · -- Below the triangle.
    have e : (fun x => one (inside .nonzero (triangle a b c) ⟨x, y⟩)) = fun _ => 0 := by
      funext x
      have : inside .nonzero (triangle a b c) ⟨x, y⟩ = false := by
        simp only [inside_triangle, windingOf_eq, hits, y1, y2, y3, decide_false, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ite_false, ite_self]
        rfl
      rw [this]; rfl
    rw [e]
    simp only [mean, sum_const, tent, y1, y2, y3, ite_false]
    grind

theorem mean_mul (n : Nat) (s c : Rat) (f : Rat → Rat) : mean n s (fun y => c * f y) = c * mean n s f := by
  simp only [mean, sum_mul]; grind

theorem mean_add (n : Nat) (s : Rat) (f g : Rat → Rat) : mean n s (fun y => f y + g y) = mean n s f + mean n s g := by
  simp only [mean, sum_add]; grind

theorem mean_const {n : Nat} (hn : 0 < n) (s c : Rat) : mean n s (fun _ => c) = c := by
  have : (n : Rat) ≠ 0 := by have := Rat.natCast_pos.2 hn; grind
  simp only [mean, sum_const]; grind

/-- What is at most `y`, up to a constant over n for every n, is at most `y`. -/
theorem le_of_le_div {x y C : Rat} (h : ∀ n : Nat, 0 < n → x - y ≤ C * (1 / n)) : x ≤ y := by
  have := nonpos_of_le_div h; grind

/-- With the corners from top to bottom. -/
theorem triangle_coverage_le_of_order {a b c : Point} (h1 : a.y ≤ b.y) (h2 : b.y ≤ c.y) (i j : Int) :
    coverage .nonzero (triangle a b c) i j ≤ (cross a b c).abs / 2 := by
  have habs : 0 ≤ (cross a b c).abs := Rat.abs_nonneg
  by_cases h3 : a.y < c.y
  · have pos : 0 < c.y - a.y := by grind
    have ne : c.y - a.y ≠ 0 := by grind
    have hk : 0 ≤ (cross a b c).abs / (c.y - a.y) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg habs (Rat.le_of_lt (Rat.inv_pos.2 pos))
    generalize hh : (cross a b c).abs / (c.y - a.y) = h at hk
    have total : h * ((c.y - a.y) / 2) = (cross a b c).abs / 2 := by rw [← hh]; grind
    apply le_of_le_div (C := (triangle a b c).length * (triangle a b c).length + 5 * (triangle a b c).length + 2 + h * 3)
    intro n hn
    have hw := inv_nonneg_of_pos hn
    -- The coverage is close to the share of points inside, the share on each line is less than the width there, and
    -- the mean of the widths is close to their integral.
    have s1 := (mean_coverage .nonzero (triangle a b c) i j hn).2
    have s2 := mean_le hn (j : Rat) (e := 2 * (1 / (n : Rat)))
      (f := fun y => mean n i fun x => one (inside .nonzero (triangle a b c) ⟨x, y⟩)) (g := fun y => h * tent a.y b.y c.y y)
      fun y => by have := mean_triangle_row h1 h2 h3 hn i y; rw [hh] at this; grind
    have s3 := (riemann (n := n) (w := 1 / n) (s := j) hw (straight_tent a.y b.y c.y j _)
      (by
        simp only [Ascending, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          false_implies, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨h1, Rat.le_trans h1 h2⟩, h2⟩)
      fun y => tent_bounds y).1
    rw [cells hn] at s3
    have s4 := integral_tent_le h1 h2 (s := (j : Rat)) (t := j + 1) (by grind)
    have s5 : mean n j (tent a.y b.y c.y) ≤ (c.y - a.y) / 2 + 3 * (1 / n) := by
      simp only [List.length_cons, List.length_nil] at s3
      push_cast at s3
      unfold mean
      grind
    have s6 := Rat.mul_le_mul_of_nonneg_left s5 hk
    simp only [mean_mul] at s2
    simp only [mean₂] at s1
    grind
  · -- Without height it has no sides.
    have e : ∀ p, inside .nonzero (triangle a b c) p = inside .nonzero [] p := by
      intro p
      have k1 : ¬ a.y < b.y := by grind
      have k2 : ¬ b.y < a.y := by grind
      have k3 : ¬ b.y < c.y := by grind
      have k4 : ¬ c.y < b.y := by grind
      have k5 : ¬ c.y < a.y := by grind
      simp only [inside_triangle, windingOf_eq, k1, k2, k3, k4, k5, h3, ite_false]
      rfl
    rw [coverage_congr e]
    have : coverage .nonzero [] i j = 0 := by
      have h1 := coverage_between_0_and_1 .nonzero [] i j
      have h2 := (mean_coverage .nonzero [] i j (n := 1) (by decide)).2
      have h3 : (mean₂ 1 i j fun x y => one (inside .nonzero [] ⟨x, y⟩)) = 0 := by
        show mean 1 j (fun _ => mean 1 i fun _ => 0) = 0
        simp only [mean_const (n := 1) (by decide)]
      simp only [h3, List.length_nil] at h2
      push_cast at h2
      grind
    rw [this]
    grind

/-- spec 065 FR2: a triangle covers no more of a pixel than its area. -/
theorem triangle_coverage_le (a b c : Point) (i j : Int) :
    coverage .nonzero (triangle a b c) i j ≤ (cross a b c).abs / 2 := by
  -- Which corner comes first, and which way round, does not matter.
  have rotate : ∀ a b c : Point, coverage .nonzero (triangle b c a) i j ≤ (cross b c a).abs / 2 →
      coverage .nonzero (triangle a b c) i j ≤ (cross a b c).abs / 2 := by
    intro a b c h
    have e : cross b c a = cross a b c := by simp only [cross]; grind
    rwa [coverage_congr (inside_triangle_rotate a b c), e] at h
  have swap : ∀ a b c : Point, coverage .nonzero (triangle b a c) i j ≤ (cross b a c).abs / 2 →
      coverage .nonzero (triangle a b c) i j ≤ (cross a b c).abs / 2 := by
    intro a b c h
    have e : cross b a c = -cross a b c := by simp only [cross]; grind
    rwa [coverage_congr (inside_triangle_swap a b c), e, Rat.abs_neg] at h
  by_cases h1 : a.y ≤ b.y <;> by_cases h2 : b.y ≤ c.y <;> by_cases h3 : a.y ≤ c.y
  · exact triangle_coverage_le_of_order h1 h2 i j
  · exact triangle_coverage_le_of_order h1 h2 i j
  · exact swap _ _ _ (rotate _ _ _ (triangle_coverage_le_of_order h3 (by grind) i j))
  · exact rotate _ _ _ (rotate _ _ _ (triangle_coverage_le_of_order (by grind) h1 i j))
  · exact swap _ _ _ (triangle_coverage_le_of_order (by grind) h3 i j)
  · exact rotate _ _ _ (triangle_coverage_le_of_order h2 (by grind) i j)
  · exact swap _ _ _ (rotate _ _ _ (rotate _ _ _ (triangle_coverage_le_of_order (by grind) (by grind) i j)))
  · exact swap _ _ _ (rotate _ _ _ (rotate _ _ _ (triangle_coverage_le_of_order (by grind) (by grind) i j)))

end Raster
