import Raster.Curve
import Raster.Triangle

/-!
# What halving the curves of a path changes

A chord and the chords of the two halves of a curve bound a triangle. So a flattening differs from the next finer one by
triangles, and its coverage by no more than theirs. Their total area goes down by 4 with each halving, which bounds how far a
flattening is from every finer one. A triangle that is not in a pixel does not change its coverage at all.
-/

namespace Raster

/-! ## The triangles -/

/-- The triangles between the chord of each of the 2 ^ n parts and the chords of its halves. -/
def Cubic.gaps : Nat → Cubic → List (Point × Point × Point)
  | 0, c => [(c.p₀, c.middle, c.p₃)]
  | n + 1, c => c.left.gaps n ++ c.right.gaps n

def Piece.gaps (n : Nat) : Piece → List (Point × Point × Point)
  | line _ => []
  | curve c => c.gaps n

def gapsAll (n : Nat) (ps : List Piece) : List (Point × Point × Point) := ps.flatMap (·.gaps n)

/-- The winding number of a point in several triangles, each on its own, added up. -/
def windingIn (ts : List (Point × Point × Point)) (x y : Rat) : Int :=
  match ts with
  | [] => 0
  | t :: ts => winding (sidesOf (triangle t.1 t.2.1 t.2.2)) x y + windingIn ts x y

theorem windingIn_append (ts us : List (Point × Point × Point)) (x y : Rat) :
    windingIn (ts ++ us) x y = windingIn ts x y + windingIn us x y := by
  induction ts with
  | nil => simp [windingIn]
  | cons t ts ih => simp only [List.cons_append, windingIn, ih]; omega

theorem sidesOf_append (es fs : List Edge) : sidesOf (es ++ fs) = sidesOf es ++ sidesOf fs := List.filterMap_append

theorem Cubic.winding_halve (n : Nat) (c : Cubic) (x y : Rat) :
    winding (sidesOf ((c.parts (n + 1)).map (·.chord))) x y =
      winding (sidesOf ((c.parts n).map (·.chord))) x y + windingIn (c.gaps n) x y := by
  induction n generalizing c with
  | zero =>
    simp only [parts, chord, left, right, List.cons_append, List.nil_append, List.map_cons, List.map_nil, gaps, windingIn,
      winding_triangle, winding_cons_edge]
    have := windingOf_swap c.p₀ c.p₃ x y
    omega
  | succ n ih =>
    have e : ∀ m, winding (sidesOf ((c.parts (m + 1)).map (·.chord))) x y =
        winding (sidesOf ((c.left.parts m).map (·.chord))) x y +
          winding (sidesOf ((c.right.parts m).map (·.chord))) x y := by
      intro m; simp only [parts, List.map_append, sidesOf_append, winding_append]
    rw [e (n + 1), e n, ih, ih, gaps, windingIn_append]
    omega

theorem winding_halve (n : Nat) (ps : List Piece) (x y : Rat) :
    winding (sidesOf (flattenAll (n + 1) ps)) x y =
      winding (sidesOf (flattenAll n ps)) x y + windingIn (gapsAll n ps) x y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e1 : flattenAll (n + 1) (p :: ps) = p.flatten (n + 1) ++ flattenAll (n + 1) ps := rfl
    have e2 : flattenAll n (p :: ps) = p.flatten n ++ flattenAll n ps := rfl
    have e3 : gapsAll n (p :: ps) = p.gaps n ++ gapsAll n ps := rfl
    rw [e1, e2, e3, sidesOf_append, sidesOf_append, winding_append, winding_append, windingIn_append, ih]
    cases p with
    | line e => simp only [Piece.flatten, Piece.gaps, windingIn]; omega
    | curve c => simp only [Piece.flatten, Piece.gaps, Cubic.winding_halve]; omega

/-- In how many of the triangles a point is. -/
def insideCount (ts : List (Point × Point × Point)) (p : Point) : Rat :=
  match ts with
  | [] => 0
  | t :: ts => one (inside .nonzero (triangle t.1 t.2.1 t.2.2) p) + insideCount ts p

theorem insideCount_nonneg (ts : List (Point × Point × Point)) (p : Point) : 0 ≤ insideCount ts p := by
  induction ts with
  | nil => exact Rat.le_refl
  | cons t ts ih =>
    have := (one_bounds (inside .nonzero (triangle t.1 t.2.1 t.2.2) p)).1
    simp only [insideCount]; grind

theorem windingIn_or (ts : List (Point × Point × Point)) (p : Point) :
    windingIn ts p.x p.y = 0 ∨ 1 ≤ insideCount ts p := by
  induction ts with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    simp only [windingIn, insideCount]
    have h1 := (one_bounds (inside .nonzero (triangle t.1 t.2.1 t.2.2) p)).1
    have h2 := insideCount_nonneg ts p
    by_cases h : winding (sidesOf (triangle t.1 t.2.1 t.2.2)) p.x p.y = 0
    · rcases ih with ih | ih
      · left; omega
      · right; grind
    · right
      have : inside .nonzero (triangle t.1 t.2.1 t.2.2) p = true := by simp only [inside, FillRule.fills, bne_iff_ne]; exact h
      simp only [this, one, ite_true]
      grind

/-- Where a finer flattening differs, a point is in one of the triangles. -/
theorem inside_halve (rule : FillRule) (n : Nat) (ps : List Piece) (p : Point) :
    one (inside rule (flattenAll (n + 1) ps) p) - one (inside rule (flattenAll n ps) p) ≤ insideCount (gapsAll n ps) p ∧
    one (inside rule (flattenAll n ps) p) - one (inside rule (flattenAll (n + 1) ps) p) ≤ insideCount (gapsAll n ps) p := by
  have h1 := one_bounds (inside rule (flattenAll (n + 1) ps) p)
  have h2 := one_bounds (inside rule (flattenAll n ps) p)
  rcases windingIn_or (gapsAll n ps) p with h | h
  · have e : inside rule (flattenAll (n + 1) ps) p = inside rule (flattenAll n ps) p := by
      simp only [inside, winding_halve, h]; congr 1; omega
    have := insideCount_nonneg (gapsAll n ps) p
    rw [e]
    constructor <;> grind
  · constructor <;> grind

/-! ## Their coverage -/

/-- The coverages of several triangles, added up. -/
def coverageOf (ts : List (Point × Point × Point)) (i j : Int) : Rat :=
  match ts with
  | [] => 0
  | t :: ts => coverage .nonzero (triangle t.1 t.2.1 t.2.2) i j + coverageOf ts i j

theorem coverageOf_append (ts us : List (Point × Point × Point)) (i j : Int) :
    coverageOf (ts ++ us) i j = coverageOf ts i j + coverageOf us i j := by
  induction ts with
  | nil => simp only [List.nil_append, coverageOf]; grind
  | cons t ts ih => simp only [List.cons_append, coverageOf, ih]; grind

theorem mean₂_add (n : Nat) (i j : Rat) (f g : Rat → Rat → Rat) :
    mean₂ n i j (fun x y => f x y + g x y) = mean₂ n i j f + mean₂ n i j g := by simp only [mean₂, mean_add]

theorem mean₂_le {n : Nat} (hn : 0 < n) (i j : Rat) {f g : Rat → Rat → Rat} {e : Rat} (h : ∀ x y, f x y - g x y ≤ e) :
    mean₂ n i j f - mean₂ n i j g ≤ e := mean_le hn j fun y => mean_le hn i fun x => h x y

theorem mean_insideCount (ts : List (Point × Point × Point)) (i j : Int) : ∃ C : Rat, ∀ n : Nat, 0 < n →
    mean₂ n i j (fun x y => insideCount ts ⟨x, y⟩) - coverageOf ts i j ≤ C * (1 / n) := by
  induction ts with
  | nil =>
    refine ⟨0, fun n hn => ?_⟩
    simp only [insideCount, coverageOf, mean₂, mean_const hn]
    grind
  | cons t ts ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨3 * 3 + 5 * 3 + C, fun n hn => ?_⟩
    have h1 := h n hn
    have h2 := (mean_coverage .nonzero (triangle t.1 t.2.1 t.2.2) i j hn).1
    simp only [triangle, List.length_cons, List.length_nil] at h2
    push_cast at h2
    simp only [insideCount, coverageOf, mean₂_add]
    simp only [triangle]
    grind

/-- Flattenings that are one halving apart have almost the same coverage. -/
theorem coverage_halve (rule : FillRule) (n : Nat) (ps : List Piece) (i j : Int) :
    coverage rule (flattenAll (n + 1) ps) i j - coverage rule (flattenAll n ps) i j ≤ coverageOf (gapsAll n ps) i j ∧
    coverage rule (flattenAll n ps) i j - coverage rule (flattenAll (n + 1) ps) i j ≤ coverageOf (gapsAll n ps) i j := by
  obtain ⟨C, hC⟩ := mean_insideCount (gapsAll n ps) i j
  have h := inside_halve rule n ps
  generalize flattenAll (n + 1) ps = es at h ⊢
  generalize flattenAll n ps = fs at h ⊢
  constructor
  · apply le_of_le_div (C := (es.length * es.length + 5 * es.length) + (fs.length * fs.length + 5 * fs.length) + C)
    intro N hN
    have h1 := (mean_coverage rule es i j hN).2
    have h2 := (mean_coverage rule fs i j hN).1
    have h3 := hC N hN
    have h4 := mean₂_le hN i j (e := 0) (f := fun x y => one (inside rule es ⟨x, y⟩))
      (g := fun x y => one (inside rule fs ⟨x, y⟩) + insideCount (gapsAll n ps) ⟨x, y⟩)
      fun x y => by have := (h ⟨x, y⟩).1; grind
    rw [mean₂_add] at h4
    grind
  · apply le_of_le_div (C := (es.length * es.length + 5 * es.length) + (fs.length * fs.length + 5 * fs.length) + C)
    intro N hN
    have h1 := (mean_coverage rule es i j hN).1
    have h2 := (mean_coverage rule fs i j hN).2
    have h3 := hC N hN
    have h4 := mean₂_le hN i j (e := 0) (f := fun x y => one (inside rule fs ⟨x, y⟩))
      (g := fun x y => one (inside rule es ⟨x, y⟩) + insideCount (gapsAll n ps) ⟨x, y⟩)
      fun x y => by have := (h ⟨x, y⟩).2; grind
    rw [mean₂_add] at h4
    grind

/-! ## How large they are -/

/-- No more than `K` in size. -/
def Within (K x : Rat) : Prop := x ≤ K ∧ -x ≤ K

theorem Within.mono {K L x : Rat} (h : Within K x) (hl : K ≤ L) : Within L x :=
  ⟨Rat.le_trans h.1 hl, Rat.le_trans h.2 hl⟩

theorem within_abs (x : Rat) : Within x.abs x := by unfold Within Rat.abs; split <;> constructor <;> grind

theorem abs_le_of_within {K x : Rat} (h : Within K x) : x.abs ≤ K := by
  have := h.1; have := h.2; unfold Rat.abs; split <;> grind

/-- That a curve bends no more than `K`. -/
def Cubic.Bends (c : Cubic) (K : Rat) : Prop :=
  Within K c.α ∧ Within K c.γ ∧ Within K (c.γ - c.β) ∧ Within K (c.α - c.β)

theorem Cubic.bends_bend (c : Cubic) : c.Bends c.bend := by
  unfold bend
  refine ⟨(within_abs _).mono ?_, (within_abs _).mono ?_, (within_abs _).mono ?_, (within_abs _).mono ?_⟩ <;> grind

theorem Cubic.Bends.bend_le {c : Cubic} {K : Rat} (h : c.Bends K) : c.bend ≤ K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := abs_le_of_within h1
  have := abs_le_of_within h2
  have := abs_le_of_within h3
  have := abs_le_of_within h4
  unfold bend
  grind

theorem Cubic.bend_nonneg (c : Cubic) : 0 ≤ c.bend := by
  have h := c.bends_bend.1
  have h1 := h.1
  have h2 := h.2
  grind

/-- Half of a curve bends an eighth as much. -/
theorem Cubic.Bends.left {c : Cubic} {K : Rat} (h : c.Bends K) : c.left.Bends (K / 8) := by
  have e1 : c.left.α = c.α / 8 := by simp only [Cubic.left, Cubic.α, Cubic.middle, Point.middle]; grind
  have e2 : c.left.β = (2 * c.α + c.β) / 16 := by simp only [Cubic.left, Cubic.α, Cubic.β, Cubic.middle, Point.middle]; grind
  have e3 : c.left.γ = (c.α + c.β + c.γ) / 32 := by
    simp only [Cubic.left, Cubic.α, Cubic.β, Cubic.γ, Cubic.middle, Point.middle]; grind
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := h
  simp only [Cubic.Bends, Within, e1, e2, e3]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem Cubic.Bends.right {c : Cubic} {K : Rat} (h : c.Bends K) : c.right.Bends (K / 8) := by
  have e1 : c.right.α = (c.α + c.β + c.γ) / 32 := by
    simp only [Cubic.right, Cubic.α, Cubic.β, Cubic.γ, Cubic.middle, Point.middle]; grind
  have e2 : c.right.β = (c.β + 2 * c.γ) / 16 := by simp only [Cubic.right, Cubic.β, Cubic.γ, Cubic.middle, Point.middle]; grind
  have e3 : c.right.γ = c.γ / 8 := by simp only [Cubic.right, Cubic.γ, Cubic.middle, Point.middle]; grind
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := h
  simp only [Cubic.Bends, Within, e1, e2, e3]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- The triangles of a halving have a total area that goes down by 4 each time. -/
theorem Cubic.Bends.coverageOf_gaps_le {c : Cubic} {K : Rat} (h : c.Bends K) (n : Nat) (i j : Int) :
    coverageOf (c.gaps n) i j ≤ 9 / 8 * K * (1 / 4) ^ n := by
  induction n generalizing c K with
  | zero =>
    have t := triangle_coverage_le c.p₀ c.middle c.p₃ i j
    have e : cross c.p₀ c.middle c.p₃ = 3 / 8 * (c.α + 2 * c.β + c.γ) := by
      simp only [cross, Cubic.middle, Point.middle, Cubic.α, Cubic.β, Cubic.γ]; grind
    have w : Within (9 / 4 * K) (cross c.p₀ c.middle c.p₃) := by
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := h
      rw [e]; constructor <;> grind
    have a := abs_le_of_within w
    simp only [gaps, coverageOf, Rat.pow_zero]
    grind
  | succ n ih =>
    have l := ih h.left
    have r := ih h.right
    simp only [gaps, coverageOf_append, Rat.pow_succ]
    grind

/-! ## Away from a pixel they are nothing -/

/-- Whether a point is in a rectangle or on its edges. -/
def Box.Holds (b : Box) (p : Point) : Prop := b.left ≤ p.x ∧ p.x ≤ b.right ∧ b.top ≤ p.y ∧ p.y ≤ b.bottom

/-- Whether a point is in a rectangle, or on its left or upper edge. -/
def Box.has (b : Box) (p : Point) : Bool :=
  (decide (p.x < b.right) && !decide (p.x < b.left)) && (decide (p.y < b.bottom) && !decide (p.y < b.top))

/-- An edge is between its ends. -/
theorem xAt_between {p q : Point} {y lo hi : Rat} (h1 : p.y ≤ y) (h2 : y < q.y) (hp : lo ≤ p.x ∧ p.x ≤ hi)
    (hq : lo ≤ q.x ∧ q.x ≤ hi) : lo ≤ (Side.between p q 1).xAt y ∧ (Side.between p q 1).xAt y ≤ hi := by
  have hpos : 0 < q.y - p.y := by grind
  have t := div_bounds (a := y - p.y) (b := q.y - p.y) (by grind) (by grind) hpos
  have e : (Side.between p q 1).xAt y = p.x + (y - p.y) / (q.y - p.y) * (q.x - p.x) := by
    simp only [Side.xAt, Side.between, Rat.div_def]; grind
  rw [e]
  generalize (y - p.y) / (q.y - p.y) = k at t
  obtain ⟨k0, k1⟩ := t
  have a1 := Rat.mul_le_mul_of_nonneg_left hq.1 k0
  have a2 := Rat.mul_le_mul_of_nonneg_left hq.2 k0
  have b1 := Rat.mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ 1 - k by grind)
  have b2 := Rat.mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ 1 - k by grind)
  constructor <;> grind

/-- Outside of a rectangle, two edges in it count like the straight way. -/
theorem windingOf_detour {a b c q : Point} {box : Box} (ha : box.Holds a) (hb : box.Holds b) (hc : box.Holds c)
    (hq : box.has q = false) : windingOf a b q.x q.y + windingOf b c q.x q.y = windingOf a c q.x q.y := by
  by_cases left : q.x < box.left
  · -- Left of it: every edge that the line crosses is on the right, and only the ends count.
    have k : ∀ u v : Point, box.Holds u → box.Holds v →
        windingOf u v q.x q.y = (if u.y ≤ q.y then 1 else 0) - (if v.y ≤ q.y then 1 else 0) := by
      have hit : ∀ u v : Point, box.Holds u → box.Holds v → hits u v q.x q.y = (decide (u.y ≤ q.y) && decide (q.y < v.y)) := by
        intro u v ⟨u1, u2, _⟩ ⟨v1, v2, _⟩
        by_cases h1 : u.y ≤ q.y
        · by_cases h2 : q.y < v.y
          · have := (xAt_between h1 h2 ⟨u1, u2⟩ ⟨v1, v2⟩).1
            have : q.x < (Side.between u v 1).xAt q.y := by grind
            simp only [hits, h1, h2, this, decide_true, Bool.and_true]
          · simp only [hits, h2, decide_false, Bool.and_false, Bool.false_and]
        · simp only [hits, h1, decide_false, Bool.false_and]
      intro u v hu hv
      rw [windingOf_eq, hit u v hu hv, hit v u hv hu]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      grind
    rw [k a b ha hb, k b c hb hc, k a c ha hc]
    omega
  · -- Right of it, above it or below it: the half line meets no edge.
    have k : ∀ u v : Point, box.Holds u → box.Holds v → windingOf u v q.x q.y = 0 := by
      have none : ∀ u v : Point, box.Holds u → box.Holds v → hits u v q.x q.y = false := by
        intro u v ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
        by_cases h1 : u.y ≤ q.y
        · by_cases h2 : q.y < v.y
          · have := (xAt_between h1 h2 ⟨u1, u2⟩ ⟨v1, v2⟩).2
            have right : ¬ q.x < box.right := by
              intro h
              have b1 : q.y < box.bottom := by grind
              have b2 : ¬ q.y < box.top := by grind
              simp [Box.has, h, left, b1, b2] at hq
            have : ¬ q.x < (Side.between u v 1).xAt q.y := by grind
            simp only [hits, this, decide_false, Bool.and_false]
          · simp only [hits, h2, decide_false, Bool.and_false, Bool.false_and]
        · simp only [hits, h1, decide_false, Bool.false_and]
      intro u v hu hv
      rw [windingOf_eq, none u v hu hv, none v u hv hu]
      simp
    rw [k a b ha hb, k b c hb hc, k a c ha hc]
    omega

/-- All control points are in the rectangle. -/
def Cubic.In (c : Cubic) (b : Box) : Prop := b.Holds c.p₀ ∧ b.Holds c.p₁ ∧ b.Holds c.p₂ ∧ b.Holds c.p₃

theorem Cubic.in_box (c : Cubic) : c.In c.box := by
  simp only [Cubic.In, Box.Holds, Cubic.box]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

theorem Box.Holds.middle {b : Box} {p q : Point} (hp : b.Holds p) (hq : b.Holds q) : b.Holds (p.middle q) := by
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨_, _, _, _⟩ := hq
  simp only [Box.Holds, Point.middle]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem Cubic.In.middle {c : Cubic} {b : Box} (h : c.In b) : b.Holds c.middle := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ((h0.middle h1).middle (h1.middle h2)).middle ((h1.middle h2).middle (h2.middle h3))

theorem Cubic.In.left {c : Cubic} {b : Box} (h : c.In b) : c.left.In b := by
  have m := h.middle
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨h0, h0.middle h1, (h0.middle h1).middle (h1.middle h2), m⟩

theorem Cubic.In.right {c : Cubic} {b : Box} (h : c.In b) : c.right.In b := by
  have m := h.middle
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨m, (h1.middle h2).middle (h2.middle h3), h2.middle h3, h3⟩

/-- Edges without a point of a pixel inside do not cover any of it. -/
theorem coverage_eq_zero {rule : FillRule} {es : List Edge} {i j : Int}
    (h : ∀ p : Point, (i : Rat) < p.x → p.x < i + 1 → (j : Rat) < p.y → p.y < j + 1 → inside rule es p = false) :
    coverage rule es i j = 0 := by
  apply eq_of_le_div (C := es.length * es.length + 5 * es.length)
  intro n hn
  have m := mean_coverage rule es i j hn
  have e : (mean₂ n i j fun x y => one (inside rule es ⟨x, y⟩)) = 0 := by
    have : (mean₂ n i j fun x y => one (inside rule es ⟨x, y⟩)) = mean₂ n i j fun _ _ => 0 := by
      apply mean_congr
      intro b hb
      apply mean_congr
      intro a ha
      have ⟨x1, x2⟩ := centre_inside (i : Rat) ha
      have ⟨y1, y2⟩ := centre_inside (j : Rat) hb
      show one (inside rule es ⟨_, _⟩) = 0
      rw [h ⟨_, _⟩ x1 x2 y1 y2]
      rfl
    rw [this]
    simp only [mean₂, mean_const hn]
  simp only [e] at m
  constructor <;> grind

/-- A rectangle that misses a pixel has no point of it. -/
theorem Box.has_of_misses {b : Box} {i j : Int} (h : b.misses i j = true) {p : Point} (x1 : (i : Rat) < p.x)
    (x2 : p.x < i + 1) (y1 : (j : Rat) < p.y) (y2 : p.y < j + 1) : b.has p = false := by
  simp only [Box.misses, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Box.has]
  rcases h with ((h | h) | h) | h
  · have : ¬ p.x < b.right := by grind
    simp [this]
  · have : p.x < b.left := by grind
    simp [this]
  · have : ¬ p.y < b.bottom := by grind
    simp [this]
  · have : p.y < b.top := by grind
    simp [this]

theorem triangle_coverage_zero {a b c : Point} {box : Box} (ha : box.Holds a) (hb : box.Holds b) (hc : box.Holds c)
    {i j : Int} (h : box.misses i j = true) : coverage .nonzero (triangle a b c) i j = 0 := by
  apply coverage_eq_zero
  intro p x1 x2 y1 y2
  have hp := Box.has_of_misses h x1 x2 y1 y2
  have d := windingOf_detour ha hb hc hp
  have s := windingOf_swap a c p.x p.y
  rw [inside_triangle]
  have : windingOf a b p.x p.y + windingOf b c p.x p.y + windingOf c a p.x p.y = 0 := by omega
  rw [this]; rfl

theorem Cubic.In.coverageOf_gaps {c : Cubic} {b : Box} (h : c.In b) {i j : Int} (hb : b.misses i j = true) (n : Nat) :
    coverageOf (c.gaps n) i j = 0 := by
  induction n generalizing c with
  | zero =>
    have := triangle_coverage_zero h.1 h.middle h.2.2.2 hb
    simp only [Cubic.gaps, coverageOf, this]; grind
  | succ n ih => simp only [Cubic.gaps, coverageOf_append, ih h.left, ih h.right]; grind

/-- What the triangles of a halving can cover of a pixel. -/
theorem coverageOf_gapsAll_le (n : Nat) (ps : List Piece) (i j : Int) :
    coverageOf (gapsAll n ps) i j ≤ 3 / 4 * slackOf i j ps * (1 / 4) ^ n := by
  induction ps with
  | nil => simp only [gapsAll, List.flatMap_nil, coverageOf, slackOf]; grind
  | cons p ps ih =>
    have e : gapsAll n (p :: ps) = p.gaps n ++ gapsAll n ps := rfl
    rw [e, coverageOf_append, slackOf]
    cases p with
    | line l =>
      have e1 : coverageOf ((Piece.line l).gaps n) i j = 0 := rfl
      have e2 : (Piece.line l).slack i j = 0 := rfl
      rw [e1, e2]
      generalize (1 / 4 : Rat) ^ n = q at ih ⊢
      grind
    | curve c =>
      have e1 : (Piece.curve c).gaps n = c.gaps n := rfl
      rw [e1]
      simp only [Piece.slack]
      split
      · rename_i hb
        rw [c.in_box.coverageOf_gaps hb n]
        generalize (1 / 4 : Rat) ^ n = q at ih ⊢
        grind
      · have := c.bends_bend.coverageOf_gaps_le n i j
        generalize (1 / 4 : Rat) ^ n = q at ih this ⊢
        grind

/-! ## All finer flattenings together -/

theorem Cubic.parts_add (n m : Nat) (c : Cubic) : c.parts (n + m) = (c.parts n).flatMap (·.parts m) := by
  induction n generalizing c with
  | zero => simp [parts]
  | succ n ih => rw [Nat.add_right_comm]; simp only [parts, ih, List.flatMap_append]

/-- Halving the parts of curves again is halving the curves more often. -/
theorem flattenAll_split (n m : Nat) (ps : List Piece) :
    flattenAll m (ps.flatMap (·.split n)) = flattenAll (n + m) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e : flattenAll (n + m) (p :: ps) = p.flatten (n + m) ++ flattenAll (n + m) ps := rfl
    rw [List.flatMap_cons, e, ← ih]
    simp only [flattenAll, List.flatMap_append]
    congr 1
    cases p with
    | line e => simp [Piece.split, Piece.flatten]
    | curve c =>
      simp only [Piece.split, Piece.flatten, Cubic.parts_add]
      induction c.parts n with
      | nil => rfl
      | cons d ds ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]

/-- The parts of a path's curves, each halved `n` times, among its straight pieces. -/
def Path.piecesAt (path : Path) (n : Nat) : List Piece := path.pieces.flatMap (·.split n)

theorem slackOf_nonneg (i j : Int) (ps : List Piece) : 0 ≤ slackOf i j ps := by
  induction ps with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    simp only [slackOf]
    cases p with
    | line e => simp only [Piece.slack]; grind
    | curve c => have := c.bend_nonneg; simp only [Piece.slack]; split <;> grind

/-- Every finer flattening has its coverage within the slack of a coarser one. -/
theorem coverage_flatten_near (rule : FillRule) (path : Path) (i j : Int) (n k : Nat) :
    Within (slackOf i j (path.piecesAt n))
      (Raster.coverage rule (path.flatten (n + k)) i j - Raster.coverage rule (path.flatten n) i j) := by
  have e : ∀ k, path.flatten (n + k) = flattenAll k (path.piecesAt n) := fun k => (flattenAll_split n k _).symm
  have h0 := e 0
  rw [Nat.add_zero] at h0
  rw [e, h0]
  generalize path.piecesAt n = ps
  have s := slackOf_nonneg i j ps
  have near : Within (slackOf i j ps * (1 - (1 / 4) ^ k))
      (Raster.coverage rule (flattenAll k ps) i j - Raster.coverage rule (flattenAll 0 ps) i j) := by
    induction k with
    | zero => simp only [Rat.pow_zero]; constructor <;> grind
    | succ k ih =>
      have h := coverage_halve rule k ps i j
      have b := coverageOf_gapsAll_le k ps i j
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨h1, h2⟩ := h
      rw [Rat.pow_succ]
      generalize (1 / 4 : Rat) ^ k = q at *
      constructor <;> grind
  have q : (0 : Rat) ≤ (1 / 4) ^ k := Rat.pow_nonneg (by grind)
  have := Rat.mul_nonneg s q
  exact near.mono (by grind)

/-- A smaller rectangle misses what a larger one misses. -/
theorem Box.misses_mono {b c : Box} (h1 : b.left ≤ c.left) (h2 : c.right ≤ b.right) (h3 : b.top ≤ c.top)
    (h4 : c.bottom ≤ b.bottom) {i j : Int} (h : b.misses i j = true) : c.misses i j = true := by
  simp only [Box.misses, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  grind

theorem Cubic.In.misses {c : Cubic} {b : Box} (h : c.In b) {i j : Int} (hb : b.misses i j = true) :
    c.box.misses i j = true := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := h
  refine Box.misses_mono ?_ ?_ ?_ ?_ hb <;> simp only [Cubic.box] <;> grind

theorem slackOf_append (i j : Int) (ps qs : List Piece) : slackOf i j (ps ++ qs) = slackOf i j ps + slackOf i j qs := by
  induction ps with
  | nil => simp only [List.nil_append, slackOf]; grind
  | cons p ps ih => simp only [List.cons_append, slackOf, ih]; grind

/-- One more halving takes the slack down by 4, at least. -/
theorem slackOf_split_le (i j : Int) (ps : List Piece) : slackOf i j (ps.flatMap (·.split 1)) ≤ slackOf i j ps / 4 := by
  induction ps with
  | nil => simp only [List.flatMap_nil, slackOf]; grind
  | cons p ps ih =>
    simp only [List.flatMap_cons, slackOf_append, slackOf]
    have here : slackOf i j (p.split 1) ≤ p.slack i j / 4 := by
      cases p with
      | line e => simp only [Piece.split, slackOf, Piece.slack]; grind
      | curve c =>
        have l := c.bends_bend.left.bend_le
        have r := c.bends_bend.right.bend_le
        have l0 := c.left.bend_nonneg
        have r0 := c.right.bend_nonneg
        have e : (Piece.curve c).split 1 = [.curve c.left, .curve c.right] := rfl
        rw [e]
        simp only [slackOf, Piece.slack]
        by_cases hb : c.box.misses i j = true
        · have hl := c.in_box.left.misses hb
          have hr := c.in_box.right.misses hb
          simp only [hb, hl, hr, ite_true]; grind
        · simp only [hb, Bool.false_eq_true, ite_false]
          split <;> split <;> grind
    grind

end Raster
