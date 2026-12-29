import Raster.Halving

/-!
# The region of a path with curves

A point that is not on a curve is, from some halving on, outside of a rectangle around each of its parts, and there all finer
flattenings agree about it. That is what inside means for a path with curves (`Path.Inside`), and `curved_coverage_is_area`
says that `Path.coverage` bounds the area of that region: the share of points inside comes as close to the bounds as one likes
when more and more points are looked at, and `coverage_bounds_close` says that the bounds come as close to each other as one
likes (spec 065 FR2).
-/

namespace Raster

/-- Whether a point is inside of a path: from some halving on, every flattening has it inside. -/
def Path.Inside (rule : FillRule) (path : Path) (p : Point) : Prop :=
  ∃ n, ∀ m, n ≤ m → inside rule (path.flatten m) p = true

/-! ## Away from its curves, all flattenings of a path agree -/

/-- Outside of a rectangle around a curve, all of its flattenings count alike. -/
theorem Cubic.In.winding {c : Cubic} {b : Box} (h : c.In b) {q : Point} (hq : b.has q = false) (m : Nat) :
    winding (sidesOf ((c.parts m).map (·.chord))) q.x q.y = windingOf c.p₀ c.p₃ q.x q.y := by
  induction m generalizing c with
  | zero =>
    simp only [Cubic.parts, List.map_cons, List.map_nil, Cubic.chord, winding_cons_edge]
    have : Raster.winding (sidesOf []) q.x q.y = 0 := rfl
    omega
  | succ m ih =>
    simp only [Cubic.parts, List.map_append, sidesOf_append, winding_append]
    rw [ih h.left, ih h.right]
    exact windingOf_detour h.1 h.middle h.2.2.2 hq

/-- Whether a point is in the rectangle around one of the curves among some pieces. -/
def nearCurve : List Piece → Point → Bool
  | [], _ => false
  | .line _ :: ps, q => nearCurve ps q
  | .curve c :: ps, q => c.box.has q || nearCurve ps q

theorem winding_away {ps : List Piece} {q : Point} (hq : nearCurve ps q = false) (m : Nat) :
    winding (sidesOf (flattenAll m ps)) q.x q.y = winding (sidesOf (flattenAll 0 ps)) q.x q.y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e : ∀ m, flattenAll m (p :: ps) = p.flatten m ++ flattenAll m ps := fun _ => rfl
    rw [e, e, sidesOf_append, sidesOf_append, winding_append, winding_append]
    cases p with
    | line l => rw [ih hq]; rfl
    | curve c =>
      simp only [nearCurve, Bool.or_eq_false_iff] at hq
      rw [ih hq.2]
      simp only [Piece.flatten, c.in_box.winding hq.1]

theorem inside_away (rule : FillRule) (path : Path) {k : Nat} {q : Point} (hq : nearCurve (path.piecesAt k) q = false)
    (m : Nat) : inside rule (path.flatten (k + m)) q = inside rule (path.flatten k) q := by
  have e : ∀ m, path.flatten (k + m) = flattenAll m (path.piecesAt k) := fun m => (flattenAll_split k m _).symm
  have h0 := e 0
  rw [Nat.add_zero] at h0
  rw [e, h0]
  simp only [inside, winding_away hq]

/-- Outside of the rectangles around the parts of its curves, a flattening knows what is inside the path. -/
theorem Path.inside_iff_flatten {rule : FillRule} {path : Path} {q : Point}
    {k : Nat} (h : ∀ m, inside rule (path.flatten (k + m)) q = inside rule (path.flatten k) q) :
    path.Inside rule q ↔ inside rule (path.flatten k) q = true := by
  constructor
  · intro ⟨n, hn⟩
    have := hn (k + n) (by omega)
    rwa [h] at this
  · intro hi
    refine ⟨k, fun m hm => ?_⟩
    have e : m = k + (m - k) := by omega
    rw [e, h]
    exact hi

/-! ## The rectangles get small -/

/-- The share of points between two places. -/
theorem mean_strip {n : Nat} (hn : 0 < n) (l : Rat) {lo hi : Rat} (h : lo ≤ hi) :
    0 ≤ mean n l (fun x => one (decide (x < hi) && !decide (x < lo))) ∧
    mean n l (fun x => one (decide (x < hi) && !decide (x < lo))) ≤ (hi - lo) + 2 * (1 / n) := by
  refine ⟨(mean_bounds hn l fun x => one_bounds _).1, ?_⟩
  have e : (fun x => one (decide (x < hi) && !decide (x < lo))) = fun x => one (decide (x < hi) != decide (x < lo)) := by
    funext x
    by_cases a : x < lo
    · have b : x < hi := by grind
      simp [a, b]
    · simp [a]
  rw [e]
  exact mean_between hn l _ _ _ (by grind) (by grind)

/-- The share of points in a rectangle no larger than `d` in both directions. -/
theorem mean_box {n : Nat} (hn : 0 < n) (i j : Rat) {b : Box} {d : Rat} (h1 : b.left ≤ b.right) (h2 : b.right - b.left ≤ d)
    (h3 : b.top ≤ b.bottom) (h4 : b.bottom - b.top ≤ d) :
    mean₂ n i j (fun x y => one (b.has ⟨x, y⟩)) ≤ (d + 2 * (1 / n)) * (d + 2 * (1 / n)) := by
  have sx := mean_strip hn i h1
  have sy := mean_strip hn j h3
  have product : mean₂ n i j (fun x y => one (b.has ⟨x, y⟩)) =
      mean n j (fun y => one (decide (y < b.bottom) && !decide (y < b.top))) *
        mean n i (fun x => one (decide (x < b.right) && !decide (x < b.left))) := by
    have e : (fun x y => one (b.has ⟨x, y⟩)) = fun x y =>
        one (decide (y < b.bottom) && !decide (y < b.top)) * one (decide (x < b.right) && !decide (x < b.left)) := by
      funext x y
      simp only [Box.has]
      generalize (decide (x < b.right) && !decide (x < b.left)) = u
      generalize (decide (y < b.bottom) && !decide (y < b.top)) = v
      cases u <;> cases v <;> simp only [one] <;> grind
    have e2 : ∀ y, mean n i (fun x => one (decide (y < b.bottom) && !decide (y < b.top)) *
        one (decide (x < b.right) && !decide (x < b.left))) =
        mean n i (fun x => one (decide (x < b.right) && !decide (x < b.left))) *
          one (decide (y < b.bottom) && !decide (y < b.top)) := by
      intro y; rw [mean_mul, Rat.mul_comm]
    rw [e]
    simp only [mean₂, e2, mean_mul]
    rw [Rat.mul_comm]
  have hw := inv_nonneg_of_pos hn
  have p1 := Rat.mul_le_mul_of_nonneg_left (show mean n i (fun x => one (decide (x < b.right) && !decide (x < b.left))) ≤
    d + 2 * (1 / n) by grind) sy.1
  have p2 := Rat.mul_le_mul_of_nonneg_right (show mean n j (fun y => one (decide (y < b.bottom) && !decide (y < b.top))) ≤
    d + 2 * (1 / n) by grind) (show 0 ≤ d + 2 * (1 / (n : Rat)) by grind)
  rw [product]
  grind

/-- The curves among some pieces. -/
def curvesOf : List Piece → List Cubic
  | [] => []
  | .line _ :: ps => curvesOf ps
  | .curve c :: ps => c :: curvesOf ps

/-- The steps from one control point to the next are no more than `V` in each direction. -/
def Cubic.Steps (c : Cubic) (V : Rat) : Prop :=
  (Within V (c.p₁.x - c.p₀.x) ∧ Within V (c.p₁.y - c.p₀.y)) ∧ (Within V (c.p₂.x - c.p₁.x) ∧ Within V (c.p₂.y - c.p₁.y)) ∧
    (Within V (c.p₃.x - c.p₂.x) ∧ Within V (c.p₃.y - c.p₂.y))

theorem Cubic.Steps.left {c : Cubic} {V : Rat} (h : c.Steps V) : c.left.Steps (V / 2) := by
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ := h
  simp only [Cubic.Steps, Within, Cubic.left, Cubic.middle, Point.middle]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> grind

theorem Cubic.Steps.right {c : Cubic} {V : Rat} (h : c.Steps V) : c.right.Steps (V / 2) := by
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ := h
  simp only [Cubic.Steps, Within, Cubic.right, Cubic.middle, Point.middle]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> grind

theorem Cubic.Steps.mono {c : Cubic} {V W : Rat} (h : c.Steps V) (hw : V ≤ W) : c.Steps W :=
  ⟨⟨h.1.1.mono hw, h.1.2.mono hw⟩, ⟨h.2.1.1.mono hw, h.2.1.2.mono hw⟩, ⟨h.2.2.1.mono hw, h.2.2.2.mono hw⟩⟩

/-- The rectangle around a curve with small steps is small. -/
theorem Cubic.Steps.box {c : Cubic} {V : Rat} (h : c.Steps V) : c.box.left ≤ c.box.right ∧ c.box.right - c.box.left ≤ 3 * V ∧
    c.box.top ≤ c.box.bottom ∧ c.box.bottom - c.box.top ≤ 3 * V := by
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ := h
  simp only [Cubic.box]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Every list of pieces has a bound on the steps of its curves. -/
theorem steps_exists (ps : List Piece) : ∃ V, 0 ≤ V ∧ ∀ c ∈ curvesOf ps, c.Steps V := by
  have one_number : ∀ x : Rat, ∃ V, Within V x := fun x => ⟨x.abs, within_abs x⟩
  induction ps with
  | nil => exact ⟨0, Rat.le_refl, by simp [curvesOf]⟩
  | cons p ps ih =>
    obtain ⟨V, h0, h⟩ := ih
    cases p with
    | line l => exact ⟨V, h0, h⟩
    | curve c =>
      obtain ⟨a, ha⟩ := one_number (c.p₁.x - c.p₀.x)
      obtain ⟨b, hb⟩ := one_number (c.p₁.y - c.p₀.y)
      obtain ⟨d, hd⟩ := one_number (c.p₂.x - c.p₁.x)
      obtain ⟨e, he⟩ := one_number (c.p₂.y - c.p₁.y)
      obtain ⟨f, hf⟩ := one_number (c.p₃.x - c.p₂.x)
      obtain ⟨g, hg⟩ := one_number (c.p₃.y - c.p₂.y)
      have pos : ∀ {V x : Rat}, Within V x → 0 ≤ V := fun h => by have := h.1; have := h.2; grind
      have := pos ha; have := pos hb; have := pos hd; have := pos he; have := pos hf; have := pos hg
      refine ⟨V + a + b + d + e + f + g, by grind, ?_⟩
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ⟨⟨ha.mono (by grind), hb.mono (by grind)⟩, ⟨hd.mono (by grind), he.mono (by grind)⟩,
          ⟨hf.mono (by grind), hg.mono (by grind)⟩⟩
      · exact (h c' hc').mono (by grind)

theorem curvesOf_append (ps qs : List Piece) : curvesOf (ps ++ qs) = curvesOf ps ++ curvesOf qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [curvesOf, ih]

theorem curvesOf_map (cs : List Cubic) : curvesOf (cs.map .curve) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [curvesOf, ih]

theorem curvesOf_split (n : Nat) (ps : List Piece) : curvesOf (ps.flatMap (·.split n)) = (curvesOf ps).flatMap (·.parts n) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, curvesOf_append, ih]
    cases p with
    | line l => rfl
    | curve c => simp [Piece.split, curvesOf, curvesOf_map]

theorem Cubic.length_parts (n : Nat) (c : Cubic) : (c.parts n).length = 2 ^ n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [parts, List.length_append, ih]; omega

theorem Cubic.Steps.parts {c : Cubic} {V : Rat} (h : c.Steps V) (n : Nat) : ∀ d ∈ c.parts n, d.Steps (V * (1 / 2) ^ n) := by
  induction n generalizing c V with
  | zero => intro d hd; simp only [Cubic.parts, List.mem_singleton] at hd; subst hd; simpa using h
  | succ n ih =>
    intro d hd
    have e : V / 2 * (1 / 2) ^ n = V * (1 / 2) ^ (n + 1) := by rw [Rat.pow_succ]; grind
    simp only [Cubic.parts, List.mem_append] at hd
    rcases hd with hd | hd
    · rw [← e]; exact ih h.left d hd
    · rw [← e]; exact ih h.right d hd

/-- The share of points near curves with small steps. -/
theorem mean_nearCurve {n : Nat} (hn : 0 < n) (i j : Rat) {V : Rat} {ps : List Piece} (h : ∀ c ∈ curvesOf ps, c.Steps V) :
    mean₂ n i j (fun x y => one (nearCurve ps ⟨x, y⟩)) ≤
      (curvesOf ps).length * ((3 * V + 2 * (1 / n)) * (3 * V + 2 * (1 / n))) := by
  induction ps with
  | nil =>
    have : (fun x y => one (nearCurve [] ⟨x, y⟩)) = fun _ _ => 0 := by funext x y; rfl
    rw [this]
    simp only [mean₂, mean_const hn, curvesOf, List.length_nil]
    grind
  | cons p ps ih =>
    cases p with
    | line l => exact ih h
    | curve c =>
      simp only [curvesOf, List.mem_cons, forall_eq_or_imp] at h
      have ih := ih h.2
      have b := h.1.box
      have here := mean_box hn i j b.1 b.2.1 b.2.2.1 b.2.2.2
      have both := mean₂_le hn i j (e := 0) (f := fun x y => one (nearCurve (.curve c :: ps) ⟨x, y⟩))
        (g := fun x y => one (c.box.has ⟨x, y⟩) + one (nearCurve ps ⟨x, y⟩)) fun x y => by
          simp only [nearCurve]
          generalize c.box.has ⟨x, y⟩ = a
          generalize nearCurve ps ⟨x, y⟩ = b
          cases a <;> cases b <;> simp only [one] <;> grind
      rw [mean₂_add] at both
      simp only [curvesOf, List.length_cons]
      push_cast
      grind

/-- Powers of 1/2 get as small as one likes. -/
theorem exists_half_pow_le (A : Rat) {ε : Rat} (hε : 0 < ε) : ∃ k₀ : Nat, ∀ k, k₀ ≤ k → A * (1 / 2) ^ k ≤ ε := by
  -- (1/2)^k ≤ 1/(k + 1), and `k` can be chosen beyond A / ε.
  have small : ∀ k : Nat, ((k : Rat) + 1) * (1 / 2) ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp only [Rat.pow_zero]; grind
    | succ k ih =>
      have pos : (0 : Rat) ≤ (1 / 2) ^ k := Rat.pow_nonneg (by grind)
      have hk : (0 : Rat) ≤ (k : Rat) * (1 / 2) ^ k := Rat.mul_nonneg Rat.natCast_nonneg pos
      rw [Rat.pow_succ]
      push_cast
      grind
  have ⟨k₀, hk⟩ : ∃ k₀ : Nat, A ≤ ε * k₀ := by
    refine ⟨((A / ε).floor + 1).toNat, ?_⟩
    have h1 := Rat.lt_floor_add_one (A / ε)
    have h2 : (((A / ε).floor + 1 : Int) : Rat) ≤ (((A / ε).floor + 1).toNat : Nat) := by
      rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]; omega
    have h3 := (Rat.div_lt_iff hε).1 (show A / ε < _ from Std.lt_of_lt_of_le h1 h2)
    grind
  refine ⟨k₀, fun k hk' => ?_⟩
  have pos : (0 : Rat) ≤ (1 / 2) ^ k := Rat.pow_nonneg (by grind)
  have h1 := small k
  have h2 : (k₀ : Rat) ≤ k := Rat.natCast_le_natCast.2 hk'
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hε)
  have h4 : A ≤ ε * k := by grind
  have h5 := Rat.mul_le_mul_of_nonneg_right h4 pos
  have h6 : ((k : Rat)) * (1 / 2) ^ k ≤ 1 := by grind
  have h7 := Rat.mul_le_mul_of_nonneg_left h6 (Rat.le_of_lt hε)
  grind

/-- The rectangles around the parts of a path's curves hold as small a share of a pixel's points as one likes, when the curves
are halved often enough and enough points are looked at. -/
theorem Path.few_near (path : Path) {ε : Rat} (hε : 0 < ε) : ∃ k₀ : Nat, ∀ k, k₀ ≤ k → ∃ C, ∀ (i j : Rat) (n : Nat), 0 < n →
    mean₂ n i j (fun x y => one (nearCurve (path.piecesAt k) ⟨x, y⟩)) ≤ ε + C * (1 / n) := by
  obtain ⟨V, hV, steps⟩ := steps_exists path.pieces
  generalize hm : (curvesOf path.pieces).length = m
  obtain ⟨k₀, hk₀⟩ := exists_half_pow_le (9 * m * (V * V)) hε
  refine ⟨k₀, fun k hk => ⟨12 * m * V + 4 * m * 2 ^ k, fun i j n hn => ?_⟩⟩
  have small : ∀ c ∈ curvesOf (path.piecesAt k), c.Steps (V * (1 / 2) ^ k) := by
    intro d hd
    simp only [piecesAt, curvesOf_split, List.mem_flatMap] at hd
    obtain ⟨c, hc, hd⟩ := hd
    exact (steps c hc).parts k d hd
  have number : (curvesOf (path.piecesAt k)).length = m * 2 ^ k := by
    rw [← hm, piecesAt, curvesOf_split]
    induction curvesOf path.pieces with
    | nil => simp
    | cons c cs ih => simp only [List.flatMap_cons, List.length_append, Cubic.length_parts, List.length_cons, ih]; grind
  have h1 := mean_nearCurve hn i j small
  rw [number] at h1
  push_cast at h1
  have h2 := hk₀ k hk
  have hw := inv_nonneg_of_pos hn
  have hw1 : (1 : Rat) / n ≤ 1 := by
    have : (1 : Rat) ≤ n := by have := Rat.natCast_le_natCast.2 (show 1 ≤ n from hn); simpa using this
    exact (div_bounds (by grind) this (by grind)).2
  -- 2^k (1/2)^k = 1
  have unit : (2 : Rat) ^ k * (1 / 2) ^ k = 1 := by
    clear h1 h2 hk hk₀ small number
    induction k with
    | zero => simp
    | succ k ih => rw [Rat.pow_succ, Rat.pow_succ]; grind
  have hP : (0 : Rat) ≤ 2 ^ k := Rat.pow_nonneg (by grind)
  have hM : (0 : Rat) ≤ m := Rat.natCast_nonneg
  generalize (1 / 2 : Rat) ^ k = q at *
  generalize (2 : Rat) ^ k = P at *
  generalize (1 : Rat) / n = w at *
  generalize (m : Rat) = M at *
  have hMP := Rat.mul_nonneg hM hP
  have ww : w * w ≤ w := by have := Rat.mul_le_mul_of_nonneg_left hw1 hw; grind
  have t1 := Rat.mul_le_mul_of_nonneg_left ww hMP
  have expand : M * P * ((3 * (V * q) + 2 * w) * (3 * (V * q) + 2 * w)) =
      9 * M * (V * V) * q * (P * q) + 12 * M * V * w * (P * q) + 4 * (M * P * (w * w)) := by grind
  rw [expand, unit] at h1
  grind

/-! ## The theorems -/

open Classical in
/-- The share of the centres of N × N equal cells of the pixel (i, j) that are inside the path. -/
noncomputable def Path.share (rule : FillRule) (path : Path) (i j : Int) (N : Nat) : Rat :=
  (((centres i j N).countP fun p => decide (path.Inside rule p) : Nat) : Rat) / (N * N)

open Classical in
theorem Path.share_eq (rule : FillRule) (path : Path) (i j : Int) {N : Nat} (hN : 0 < N) :
    path.share rule i j N = mean₂ N i j fun x y => one (decide (path.Inside rule ⟨x, y⟩)) :=
  countP_centres i j hN _

/-- What is over n gets as small as one likes. -/
theorem exists_div_le (C : Rat) {ε : Rat} (hε : 0 < ε) : ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → 0 < N → C * (1 / N) ≤ ε := by
  refine ⟨((C / ε).floor + 1).toNat, fun N h1 hN => ?_⟩
  have h2 := Rat.lt_floor_add_one (C / ε)
  have h3 : (((C / ε).floor + 1 : Int) : Rat) ≤ (N : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]; omega
  have h4 := (Rat.div_lt_iff hε).1 (show C / ε < _ from Std.lt_of_lt_of_le h2 h3)
  have hN' : (0 : Rat) < N := Rat.natCast_pos.2 hN
  have h5 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h4) (inv_nonneg_of_pos hN)
  have : (N : Rat) ≠ 0 := by grind
  have : (N : Rat) * ε * (1 / N) = ε := by grind
  grind

open Classical in
/-- The share of points inside a path is close to the coverage of its flattenings. -/
theorem Path.share_near (rule : FillRule) (path : Path) {ε : Rat} (hε : 0 < ε) : ∃ k₀ : Nat, ∀ k, k₀ ≤ k → ∃ C,
    ∀ (i j : Int) (N : Nat), 0 < N →
      Within (ε + C * (1 / N)) (path.share rule i j N - Raster.coverage rule (path.flatten k) i j) := by
  obtain ⟨k₀, h⟩ := path.few_near hε
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h k hk
  generalize he : path.flatten k = es
  refine ⟨C + (es.length * es.length + 5 * es.length), fun i j N hN => ?_⟩
  have s := hC i j N hN
  have m := mean_coverage rule es i j hN
  have point : ∀ q, one (decide (path.Inside rule q)) - one (inside rule es q) ≤ one (nearCurve (path.piecesAt k) q) ∧
      one (inside rule es q) - one (decide (path.Inside rule q)) ≤ one (nearCurve (path.piecesAt k) q) := by
    intro q
    by_cases hq : nearCurve (path.piecesAt k) q = true
    · have b1 := one_bounds (decide (path.Inside rule q))
      have b2 := one_bounds (inside rule es q)
      simp only [hq, one, ite_true] at b1 b2 ⊢
      constructor <;> grind
    · have hq : nearCurve (path.piecesAt k) q = false := by simpa using hq
      have e : decide (path.Inside rule q) = inside rule es q := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, Path.inside_iff_flatten (inside_away rule path hq), he]
      rw [e, hq]
      simp only [one, Bool.false_eq_true, ite_false]
      constructor <;> grind
  have h1 := mean₂_le hN i j (e := 0) (f := fun x y => one (decide (path.Inside rule ⟨x, y⟩)))
    (g := fun x y => one (inside rule es ⟨x, y⟩) + one (nearCurve (path.piecesAt k) ⟨x, y⟩))
    fun x y => by have := (point ⟨x, y⟩).1; grind
  have h2 := mean₂_le hN i j (e := 0) (f := fun x y => one (inside rule es ⟨x, y⟩))
    (g := fun x y => one (decide (path.Inside rule ⟨x, y⟩)) + one (nearCurve (path.piecesAt k) ⟨x, y⟩))
    fun x y => by have := (point ⟨x, y⟩).2; grind
  rw [mean₂_add] at h1 h2
  rw [path.share_eq rule i j hN]
  simp only at m
  constructor <;> grind

/-- A lower and an upper bound for what a path covers of a pixel, by its curves halved some number of times. -/
abbrev Bounds := FillRule → Path → Int → Int → Nat → Rat × Rat

/-- What it means that the area of what is inside is between two bounds: the share of the points of a pixel that are inside the path
comes as close as one likes to the numbers from one to the other, when enough points are looked at. -/
def BoundsArea (f : Bounds) : Prop :=
  ∀ rule path i j n {ε : Rat}, 0 < ε → ∃ N₀ : Nat, ∀ N, N₀ ≤ N → 0 < N →
    (f rule path i j n).1 - ε ≤ path.share rule i j N ∧ path.share rule i j N ≤ (f rule path i j n).2 + ε

/-- spec 065 FR2: exact coverage is area, for paths with curves. -/
theorem curved_coverage_is_area : BoundsArea fun rule path i j n => path.coverage rule i j n := by
  intro rule path i j n ε hε
  dsimp only
  obtain ⟨k₀, h⟩ := path.share_near rule (ε := ε / 2) (by grind)
  obtain ⟨C, hC⟩ := h (n + k₀) (by omega)
  obtain ⟨N₀, hN₀⟩ := exists_div_le C (ε := ε / 2) (by grind)
  refine ⟨N₀, fun N h1 hN => ?_⟩
  have a := hC i j N hN
  have b := hN₀ N h1 hN
  have c := coverage_flatten_near rule path i j n k₀
  have t : 0 ≤ path.share rule i j N ∧ path.share rule i j N ≤ 1 := by
    rw [path.share_eq rule i j hN]
    exact mean_bounds hN _ fun y => mean_bounds hN _ fun x => one_bounds _
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  unfold Path.coverage
  unfold Path.piecesAt at c1 c2
  constructor <;> grind

/-- What it means that bounds close on a number: they are no further apart than twice the slack, which goes down by 4 with each
halving, at least. -/
def BoundsClose (f : Bounds) : Prop :=
  ∀ rule path i j n, (f rule path i j n).2 - (f rule path i j n).1 ≤ 2 * slackOf i j (path.piecesAt n) ∧
    slackOf i j (path.piecesAt (n + 1)) ≤ slackOf i j (path.piecesAt n) / 4

/-- spec 065 FR2: the bounds close on the coverage. -/
theorem coverage_bounds_close : BoundsClose fun rule path i j n => path.coverage rule i j n := by
  intro rule path i j n
  dsimp only
  have h := coverage_between_0_and_1 rule (path.flatten n) i j
  have s := slackOf_nonneg i j (path.piecesAt n)
  constructor
  · unfold Path.piecesAt at s ⊢
    simp only [Path.coverage]; grind
  · have e : path.piecesAt (n + 1) = (path.piecesAt n).flatMap (·.split 1) := by
      unfold Path.piecesAt
      induction path.pieces with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
        congr 1
        cases p with
        | line l => rfl
        | curve c =>
          simp only [Piece.split, Cubic.parts_add]
          induction c.parts n with
          | nil => rfl
          | cons d ds ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
    rw [e]
    exact slackOf_split_le i j _

/-- What it means that bounds are parts of a pixel, the lower one first. -/
def BoundsShare (f : Bounds) : Prop :=
  ∀ rule path i j n, 0 ≤ (f rule path i j n).1 ∧ (f rule path i j n).1 ≤ (f rule path i j n).2 ∧ (f rule path i j n).2 ≤ 1

/-- spec 065 FR2: the coverage of a path with curves is between 0 and 1, and so are its bounds. -/
theorem curved_coverage_between_0_and_1 : BoundsShare fun rule path i j n => path.coverage rule i j n := by
  intro rule path i j n
  dsimp only
  have h := coverage_between_0_and_1 rule (path.flatten n) i j
  have s := slackOf_nonneg i j (path.piecesAt n)
  unfold Path.piecesAt at s
  simp only [Path.coverage]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- For a path of straight edges, both bounds are the exact coverage. -/
theorem coverage_of_straight (rule : FillRule) (path : Path) (h : curvesOf path.pieces = []) (i j : Int) (n : Nat) :
    path.coverage rule i j n = (Raster.coverage rule (path.flatten 0) i j, Raster.coverage rule (path.flatten 0) i j) := by
  have b : slackOf i j (path.pieces.flatMap (·.split n)) = 0 ∧ path.flatten n = path.flatten 0 := by
    unfold Path.flatten flattenAll
    generalize path.pieces = ps at h ⊢
    induction ps with
    | nil => exact ⟨rfl, rfl⟩
    | cons p ps ih =>
      cases p with
      | line e =>
        have ⟨h1, h2⟩ := ih h
        refine ⟨?_, ?_⟩
        · rw [List.flatMap_cons, slackOf_append, h1]
          simp only [Piece.split, slackOf, Piece.slack]; grind
        · rw [List.flatMap_cons, List.flatMap_cons, h2]; rfl
      | curve c => simp [curvesOf] at h
  have c := coverage_between_0_and_1 rule (path.flatten 0) i j
  simp only [Path.coverage, b.1, b.2, Prod.mk.injEq]
  constructor <;> grind

/-- What it means that bounds add up when no point is inside both of two paths: the sum of their bounds and the bounds of both together
have a number in common, for every number of halvings. -/
def BoundsAddUp (f : Bounds) : Prop :=
  ∀ rule (p q : Path), (∀ x, ¬ (p.Inside rule x ∧ q.Inside rule x)) → ∀ i j n,
    (f rule p i j n).1 + (f rule q i j n).1 ≤ (f rule (p ++ q) i j n).2 ∧
      (f rule (p ++ q) i j n).1 ≤ (f rule p i j n).2 + (f rule q i j n).2

open Classical in
/-- spec 065 FR2: the coverages of two paths add up when no point is inside both, curves or not. -/
theorem curved_coverage_adds : BoundsAddUp fun rule path i j n => path.coverage rule i j n := by
  intro rule p q h i j n
  dsimp only
  suffices ∀ ε : Rat, 0 < ε →
      (p.coverage rule i j n).1 + (q.coverage rule i j n).1 ≤ ((p ++ q).coverage rule i j n).2 + ε ∧
      ((p ++ q).coverage rule i j n).1 ≤ (p.coverage rule i j n).2 + (q.coverage rule i j n).2 + ε by
    have lim : ∀ x y : Rat, (∀ ε : Rat, 0 < ε → x ≤ y + ε) → x ≤ y := by
      intro x y hxy
      apply Classical.byContradiction
      intro hn
      have := hxy ((x - y) / 2) (by grind)
      grind
    exact ⟨lim _ _ fun ε hε => (this ε hε).1, lim _ _ fun ε hε => (this ε hε).2⟩
  intro ε hε
  have hε' : 0 < ε / 8 := by grind
  -- Away from the curves of both paths, the shares add up point by point.
  obtain ⟨k₁, s₁⟩ := p.few_near hε'
  obtain ⟨k₂, s₂⟩ := q.few_near hε'
  obtain ⟨C₁, hC₁⟩ := s₁ (k₁ + k₂) (by omega)
  obtain ⟨C₂, hC₂⟩ := s₂ (k₁ + k₂) (by omega)
  generalize k₁ + k₂ = k at hC₁ hC₂
  have point : ∀ x, Within (2 * (one (nearCurve (p.piecesAt k) x) + one (nearCurve (q.piecesAt k) x)))
      (one (decide ((p ++ q).Inside rule x)) - (one (decide (p.Inside rule x)) + one (decide (q.Inside rule x)))) := by
    intro x
    have b1 := one_bounds (decide ((p ++ q).Inside rule x))
    have b2 := one_bounds (decide (p.Inside rule x))
    have b3 := one_bounds (decide (q.Inside rule x))
    have b4 := one_bounds (nearCurve (p.piecesAt k) x)
    have b5 := one_bounds (nearCurve (q.piecesAt k) x)
    by_cases h1 : nearCurve (p.piecesAt k) x = true
    · simp only [h1, one, ite_true] at b1 b2 b3 b4 b5 ⊢; constructor <;> grind
    by_cases h2 : nearCurve (q.piecesAt k) x = true
    · simp only [h2, one, ite_true] at b1 b2 b3 b4 b5 ⊢; constructor <;> grind
    have h1 : nearCurve (p.piecesAt k) x = false := by simpa using h1
    have h2 : nearCurve (q.piecesAt k) x = false := by simpa using h2
    have flat : ∀ m, (p ++ q).flatten m = p.flatten m ++ q.flatten m := by
      intro m; simp only [Path.flatten, flattenAll, Path.pieces, List.flatMap_append]
    have h3 : nearCurve ((p ++ q).piecesAt k) x = false := by
      have split : ∀ ps qs : List Piece, nearCurve (ps ++ qs) x = (nearCurve ps x || nearCurve qs x) := by
        intro ps qs
        induction ps with
        | nil => rfl
        | cons p ps ih => cases p <;> simp [nearCurve, ih, Bool.or_assoc]
      have e : (p ++ q).piecesAt k = p.piecesAt k ++ q.piecesAt k := by
        simp only [Path.piecesAt, Path.pieces, List.flatMap_append]
      rw [e, split, h1, h2]; rfl
    have e1 := Path.inside_iff_flatten (inside_away rule p h1)
    have e2 := Path.inside_iff_flatten (inside_away rule q h2)
    have e3 := Path.inside_iff_flatten (inside_away rule (p ++ q) h3)
    have both : ¬ (inside rule (p.flatten k) x = true ∧ inside rule (q.flatten k) x = true) := by rw [← e1, ← e2]; exact h x
    have add := inside_append rule both
    rw [← flat] at add
    have d1 : decide (p.Inside rule x) = inside rule (p.flatten k) x := by rw [Bool.eq_iff_iff, decide_eq_true_iff, e1]
    have d2 : decide (q.Inside rule x) = inside rule (q.flatten k) x := by rw [Bool.eq_iff_iff, decide_eq_true_iff, e2]
    have d3 : decide ((p ++ q).Inside rule x) = inside rule ((p ++ q).flatten k) x := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, e3]
    rw [d1, d2, d3, add]
    constructor <;> grind
  obtain ⟨N₁, a₁⟩ := curved_coverage_is_area rule p i j n hε'
  obtain ⟨N₂, a₂⟩ := curved_coverage_is_area rule q i j n hε'
  obtain ⟨N₃, a₃⟩ := curved_coverage_is_area rule (p ++ q) i j n hε'
  obtain ⟨N₄, a₄⟩ := exists_div_le (2 * (C₁ + C₂)) hε'
  generalize hN : N₁ + N₂ + N₃ + N₄ + 1 = N
  have pos : 0 < N := by omega
  have a₁ := a₁ N (by omega) pos
  have a₂ := a₂ N (by omega) pos
  have a₃ := a₃ N (by omega) pos
  have a₄ := a₄ N (by omega) pos
  have c₁ := hC₁ i j N pos
  have c₂ := hC₂ i j N pos
  rw [Path.share_eq rule _ i j pos] at a₁ a₂ a₃
  have t1 := mean₂_le pos i j (e := 0) (f := fun x y => one (decide ((p ++ q).Inside rule ⟨x, y⟩)))
    (g := fun x y => (one (decide (p.Inside rule ⟨x, y⟩)) + one (decide (q.Inside rule ⟨x, y⟩))) +
      ((one (nearCurve (p.piecesAt k) ⟨x, y⟩) + one (nearCurve (p.piecesAt k) ⟨x, y⟩)) +
      (one (nearCurve (q.piecesAt k) ⟨x, y⟩) + one (nearCurve (q.piecesAt k) ⟨x, y⟩))))
    fun x y => by have := (point ⟨x, y⟩).1; grind
  have t2 := mean₂_le pos i j (e := 0)
    (f := fun x y => one (decide (p.Inside rule ⟨x, y⟩)) + one (decide (q.Inside rule ⟨x, y⟩)))
    (g := fun x y => one (decide ((p ++ q).Inside rule ⟨x, y⟩)) +
      ((one (nearCurve (p.piecesAt k) ⟨x, y⟩) + one (nearCurve (p.piecesAt k) ⟨x, y⟩)) +
      (one (nearCurve (q.piecesAt k) ⟨x, y⟩) + one (nearCurve (q.piecesAt k) ⟨x, y⟩))))
    fun x y => by have := (point ⟨x, y⟩).2; grind
  simp only [mean₂_add] at t1 t2
  constructor <;> grind

end Raster
