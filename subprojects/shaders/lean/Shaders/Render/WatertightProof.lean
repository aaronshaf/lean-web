import Shaders.Render.Rasterize

/-!
# Watertight triangle rasterization

Proof that `Shaders.Render.triangle` with the top-left tie-breaking rule in `Plane.isInside`
is watertight across a shared edge: for two triangles sharing a directed edge with opposite
winding along that edge, no sample point is covered by both triangles, and every sample point
strictly inside the shared edge as it is rasterized, between the places that its two ends have on
the grid, is covered by exactly one of the two triangles, if it is in the viewport and the clip
volume. Which way round a triangle is seen is asked on the grid, too, so a thin one that turns
over there is one that is seen from behind.
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-! ## Exact rational value lemmas for `Number`, `Plane`, and `Decision` -/

private theorem dyadic_toRat_zero : (0 : Dyadic).toRat = 0 := rfl
private theorem dyadic_toRat_one : (1 : Dyadic).toRat = 1 := rfl

private theorem dyadic_zero_lt_iff_toRat {a : Dyadic} : (0 < a) ↔ (0 < a.toRat) := by
  rw [← dyadic_toRat_zero, Dyadic.toRat_lt_toRat_iff]

private theorem dyadic_lt_zero_iff_toRat {a : Dyadic} : (a < 0) ↔ (a.toRat < 0) := by
  rw [← dyadic_toRat_zero, Dyadic.toRat_lt_toRat_iff]

private theorem dyadic_eq_zero_iff_toRat {a : Dyadic} : (a = 0) ↔ (a.toRat = 0) :=
  Dyadic.toRat_eq_zero_iff.symm

private theorem number_sum_value_toRat (xs : List Number) :
    (Number.sum xs).value.toRat = xs.foldl (fun acc x => acc + x.value.toRat) 0 := by
  have aux (init : Number) (ys : List Number) :
      (ys.foldl Number.add init).value.toRat = ys.foldl (fun acc x => acc + x.value.toRat) init.value.toRat := by
    induction ys generalizing init with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons]
      rw [ih]
      have : (init.add y).value.toRat = init.value.toRat + y.value.toRat := Dyadic.toRat_add init.value y.value
      rw [this]
  exact aux (Number.exact 0) xs

private theorem number_sum3_toRat (a b c : Number) :
    (Number.sum [a, b, c]).value.toRat = a.value.toRat + b.value.toRat + c.value.toRat := by
  rw [number_sum_value_toRat]
  simp only [List.foldl_cons, List.foldl_nil, Rat.zero_add]

private theorem plane_at_toRat (p : Plane) (x y : Dyadic) :
    (p.at_ x y).value.toRat =
      p.a.value.toRat * x.toRat + p.b.value.toRat * y.toRat + p.c.value.toRat := by
  simp only [Plane.at_, Number.add, Number.times, Number.mul, Number.exact,
    Dyadic.toRat_add, Dyadic.toRat_mul]
  grind

private theorem plane_scale_toRat (p : Plane) (k : Number) :
    (p.scale k).a.value.toRat = p.a.value.toRat * k.value.toRat ∧
    (p.scale k).b.value.toRat = p.b.value.toRat * k.value.toRat ∧
    (p.scale k).c.value.toRat = p.c.value.toRat * k.value.toRat := by
  simp only [Plane.scale, Number.mul, Dyadic.toRat_mul, and_self]

private theorem plane_blend3_at_toRat (p1 p2 p3 : Plane) (k1 k2 k3 : Number) (x y : Dyadic) :
    ((Plane.blend [p1, p2, p3] [k1, k2, k3]).at_ x y).value.toRat =
      k1.value.toRat * (p1.at_ x y).value.toRat +
      k2.value.toRat * (p2.at_ x y).value.toRat +
      k3.value.toRat * (p3.at_ x y).value.toRat := by
  rw [plane_at_toRat]
  simp only [Plane.blend, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
  rw [number_sum3_toRat, number_sum3_toRat, number_sum3_toRat]
  have s1 := plane_scale_toRat p1 k1
  have s2 := plane_scale_toRat p2 k2
  have s3 := plane_scale_toRat p3 k3
  rw [s1.1, s1.2.1, s1.2.2, s2.1, s2.2.1, s2.2.2, s3.1, s3.2.1, s3.2.2]
  rw [plane_at_toRat p1, plane_at_toRat p2, plane_at_toRat p3]
  grind

private theorem decision_and_holds (a b : Decision) :
    (a.and b).holds = (a.holds && b.holds) := rfl

private theorem decision_all_holds (ds : List Decision) :
    (Decision.all ds).holds = ds.all (·.holds) := by
  have aux (init : Decision) (xs : List Decision) :
      (xs.foldl Decision.and init).holds = (init.holds && xs.all (·.holds)) := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.all_cons, ih, decision_and_holds, Bool.and_assoc]
  unfold Decision.all
  simpa using aux { holds := true } ds

/-! ## Top-left edge rule properties -/

/-- No point can satisfy `Plane.isInside` for both a plane and its negation. -/
theorem plane_isInside_disjoint {p1 p2 : Plane} (l1 l2 : Latitude) (x y : Dyadic)
    (ha : p2.a.value.toRat = -p1.a.value.toRat)
    (hb : p2.b.value.toRat = -p1.b.value.toRat)
    (hc : p2.c.value.toRat = -p1.c.value.toRat) :
    ¬((p1.isInside l1 x y).holds = true ∧ (p2.isInside l2 x y).holds = true) := by
  have hv : (p2.at_ x y).value.toRat = -(p1.at_ x y).value.toRat := by
    rw [plane_at_toRat, plane_at_toRat, ha, hb, hc]; grind
  simp only [Plane.isInside, decide_eq_true_eq,
    dyadic_zero_lt_iff_toRat, dyadic_eq_zero_iff_toRat]
  rw [ha, hb, hv]
  grind

/-- For any non-degenerate edge plane, `Plane.isInside` partitions the entire plane:
at every sample point, exactly one of a plane and its negation holds. -/
theorem plane_isInside_exclusive {p1 p2 : Plane} (l1 l2 : Latitude) (x y : Dyadic)
    (ha : p2.a.value.toRat = -p1.a.value.toRat)
    (hb : p2.b.value.toRat = -p1.b.value.toRat)
    (hc : p2.c.value.toRat = -p1.c.value.toRat)
    (hnd : p1.a.value.toRat ≠ 0 ∨ p1.b.value.toRat ≠ 0) :
    (p2.isInside l2 x y).holds = !(p1.isInside l1 x y).holds := by
  have hv : (p2.at_ x y).value.toRat = -(p1.at_ x y).value.toRat := by
    rw [plane_at_toRat, plane_at_toRat, ha, hb, hc]; grind
  have h1 : (p1.isInside l1 x y).holds = true ↔
      0 < (p1.at_ x y).value.toRat ∨
      ((p1.at_ x y).value.toRat = 0 ∧ (0 < p1.a.value.toRat ∨ (p1.a.value.toRat = 0 ∧ 0 < p1.b.value.toRat))) := by
    simp only [Plane.isInside, decide_eq_true_eq, dyadic_zero_lt_iff_toRat, dyadic_eq_zero_iff_toRat]
  have h2 : (p2.isInside l2 x y).holds = true ↔
      0 < -(p1.at_ x y).value.toRat ∨
      (-(p1.at_ x y).value.toRat = 0 ∧ (0 < -p1.a.value.toRat ∨ (-p1.a.value.toRat = 0 ∧ 0 < -p1.b.value.toRat))) := by
    simp only [Plane.isInside, decide_eq_true_eq, dyadic_zero_lt_iff_toRat, dyadic_eq_zero_iff_toRat]
    rw [ha, hb, hv]
  cases hb1 : (p1.isInside l1 x y).holds <;> cases hb2 : (p2.isInside l2 x y).holds
  · exfalso
    have hn1 : ¬(0 < (p1.at_ x y).value.toRat ∨
      ((p1.at_ x y).value.toRat = 0 ∧ (0 < p1.a.value.toRat ∨ (p1.a.value.toRat = 0 ∧ 0 < p1.b.value.toRat)))) := by
      rw [← h1, hb1]; decide
    have hn2 : ¬(0 < -(p1.at_ x y).value.toRat ∨
      (-(p1.at_ x y).value.toRat = 0 ∧ (0 < -p1.a.value.toRat ∨ (-p1.a.value.toRat = 0 ∧ 0 < -p1.b.value.toRat)))) := by
      rw [← h2, hb2]; decide
    grind
  · rfl
  · rfl
  · exfalso
    exact plane_isInside_disjoint l1 l2 x y ha hb hc ⟨hb1, hb2⟩

/-! ## Sides and clip-space determinants -/

/-- Clip-space orientation determinant of three corners. -/
def clipDet (p q r : Corner) : Rat :=
  p.w.value.toRat * (q.x.value.toRat * r.y.value.toRat - r.x.value.toRat * q.y.value.toRat) +
  q.w.value.toRat * (r.x.value.toRat * p.y.value.toRat - p.x.value.toRat * r.y.value.toRat) +
  r.w.value.toRat * (p.x.value.toRat * q.y.value.toRat - q.x.value.toRat * p.y.value.toRat)

/-- Exact rational value of the `determinant` computed by `Shaders.Render.triangle`. -/
def triDetVal (vp : Viewport) (p q r : Corner) : Rat :=
  vp.width.toRat * vp.height.toRat * clipDet p q r

private theorem clipDet_cyclic (p q r : Corner) : clipDet q r p = clipDet p q r := by
  simp only [clipDet]; grind

private theorem edgeOf_toRat (vp : Viewport) (j k : Corner) :
    let a := j.y.value.toRat * k.w.value.toRat - k.y.value.toRat * j.w.value.toRat
    let b := k.x.value.toRat * j.w.value.toRat - j.x.value.toRat * k.w.value.toRat
    let c := j.x.value.toRat * k.y.value.toRat - k.x.value.toRat * j.y.value.toRat
    (edgeOf vp j k).a.value.toRat = 2 * vp.height.toRat * a ∧
    (edgeOf vp j k).b.value.toRat = -2 * vp.width.toRat * b ∧
    (edgeOf vp j k).c.value.toRat =
      -(vp.height.toRat * (2 * vp.x.toRat + vp.width.toRat)) * a +
      vp.width.toRat * (vp.height.toRat + 2 * vp.y.toRat) * b +
      vp.width.toRat * vp.height.toRat * c := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [edgeOf, Number.times, Number.mul, Number.sub, Number.add, Number.neg, Number.exact,
      Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg]
    have h2 : (2 : Dyadic).toRat = 2 := rfl
    rw [h2]; grind
  · simp only [edgeOf, Number.times, Number.mul, Number.sub, Number.add, Number.neg, Number.exact,
      Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg]
    have h2 : (2 : Dyadic).toRat = 2 := rfl
    rw [h2]; grind
  · dsimp only [edgeOf]
    rw [number_sum3_toRat]
    simp only [Number.times, Number.mul, Number.sub, Number.add, Number.neg, Number.exact,
      Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg]
    have h2 : (2 : Dyadic).toRat = 2 := rfl
    rw [h2]; grind

private theorem edgeOf_swap_toRat (vp : Viewport) (j k : Corner) :
    (edgeOf vp k j).a.value.toRat = -(edgeOf vp j k).a.value.toRat ∧
    (edgeOf vp k j).b.value.toRat = -(edgeOf vp j k).b.value.toRat ∧
    (edgeOf vp k j).c.value.toRat = -(edgeOf vp j k).c.value.toRat := by
  have h1 := edgeOf_toRat vp j k
  have h2 := edgeOf_toRat vp k j
  dsimp only at h1 h2
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  grind

/-- The side of two corners that are given the other way round is the same line with the other inner side. -/
theorem sideOf_swap_toRat (vp : Viewport) (j k : Corner) :
    (sideOf vp k j).a.value.toRat = -(sideOf vp j k).a.value.toRat ∧
    (sideOf vp k j).b.value.toRat = -(sideOf vp j k).b.value.toRat ∧
    (sideOf vp k j).c.value.toRat = -(sideOf vp j k).c.value.toRat := by
  unfold sideOf
  cases j.onTheGrid? vp <;> cases k.onTheGrid? vp
  · exact edgeOf_swap_toRat vp j k
  · exact edgeOf_swap_toRat vp j k
  · exact edgeOf_swap_toRat vp j k
  · simp only [Number.sub, Number.add, Number.neg, Number.mul, Dyadic.toRat_add, Dyadic.toRat_neg, Dyadic.toRat_mul]
    grind

/-- A side through two places at a point: twice the area of the triangle that it makes with them, above 0 where they are seen counter-clockwise. -/
private theorem sideOf_at_toRat {vp : Viewport} {j k : Corner} {pj pk : Number × Number}
    (hj : j.onTheGrid? vp = some pj) (hk : k.onTheGrid? vp = some pk) (x y : Dyadic) :
    ((sideOf vp j k).at_ x y).value.toRat =
      (pk.2.value.toRat - pj.2.value.toRat) * x.toRat + (pj.1.value.toRat - pk.1.value.toRat) * y.toRat +
        (pk.1.value.toRat * pj.2.value.toRat - pj.1.value.toRat * pk.2.value.toRat) := by
  rw [plane_at_toRat]
  simp only [sideOf, hj, hk, Number.sub, Number.add, Number.neg, Number.mul, Dyadic.toRat_add, Dyadic.toRat_neg, Dyadic.toRat_mul]
  grind

/-- Twice the area of a triangle whose corners are at these places, above 0 where they are seen counter-clockwise. -/
def areaOf (p q r : Number × Number) : Rat :=
  (r.2.value.toRat - q.2.value.toRat) * p.1.value.toRat + (q.1.value.toRat - r.1.value.toRat) * p.2.value.toRat +
    (r.1.value.toRat * q.2.value.toRat - q.1.value.toRat * r.2.value.toRat)

private theorem areaOf_cyclic (p q r : Number × Number) : areaOf q r p = areaOf p q r := by simp only [areaOf]; grind

/-- Which way round a triangle is seen: twice its area with the places of its corners on the grid, and the determinant of its corners if one of them is behind the eye. -/
def orientationVal (vp : Viewport) (p q r : Corner) : Rat := match p.onTheGrid? vp, q.onTheGrid? vp, r.onTheGrid? vp with
  | some a, some b, some c => areaOf a b c
  | _, _, _ => triDetVal vp p q r

private theorem orientationVal_cyclic (vp : Viewport) (p q r : Corner) : orientationVal vp q r p = orientationVal vp p q r := by
  have : triDetVal vp q r p = triDetVal vp p q r := by simp only [triDetVal, clipDet_cyclic]
  unfold orientationVal
  cases p.onTheGrid? vp <;> cases q.onTheGrid? vp <;> cases r.onTheGrid? vp <;> first | exact this | exact areaOf_cyclic _ _ _

private theorem orientationOf_toRat {vp : Viewport} {p q r : Corner} {determinant : Number} (h : determinant.value.toRat = triDetVal vp p q r) :
    (orientationOf vp p q r determinant).value.toRat = orientationVal vp p q r := by
  unfold orientationOf orientationVal
  cases p.onTheGrid? vp <;> cases q.onTheGrid? vp <;> cases r.onTheGrid? vp <;> first
    | exact h
    | (simp only [areaOf, Number.sub, Number.add, Number.neg, Number.mul, Dyadic.toRat_add, Dyadic.toRat_neg, Dyadic.toRat_mul]; grind)

/-! ## Unfolding `Shaders.Render.triangle` -/

/-- The orientation of a triangle in clip space, as the factor that makes its inner side the one above 0. -/
def signOf (vp : Viewport) (p q r : Corner) : Number := .exact (if triDetVal vp p q r < 0 then -1 else 1)

/-- The same factor for its sides as they are rasterized. -/
def sideSignOf (vp : Viewport) (p q r : Corner) : Number := .exact (if orientationVal vp p q r < 0 then -1 else 1)

/-- The planes that clip a triangle (§23.2.4): “0 ≤ p.z ≤ p.w”, and one for each clip distance. -/
def clipPlanes (vp : Viewport) (unclippedDepth : Bool) (p q r : Corner) : List Plane :=
  let edges := [(edgeOf vp q r).scale (signOf vp p q r), (edgeOf vp r p).scale (signOf vp p q r), (edgeOf vp p q).scale (signOf vp p q r)]
  (if unclippedDepth then [] else [Plane.blend edges [p.z, q.z, r.z], Plane.blend edges [p.w.sub p.z, q.w.sub q.z, r.w.sub r.z]]) ++
    (List.range p.distances.length).map fun i => Plane.blend edges ([p, q, r].map fun c => c.distances.getD i (.exact 0))

private theorem triangle_det_toRat (p q r : Corner) (vp : Viewport) :
    ((Number.sum [p.w.mul ((q.x.mul r.y).sub (r.x.mul q.y)),
                  q.w.mul ((r.x.mul p.y).sub (p.x.mul r.y)),
                  r.w.mul ((p.x.mul q.y).sub (q.x.mul p.y))]).times (vp.width * vp.height)).value.toRat =
      triDetVal vp p q r := by
  simp only [Number.times, Number.mul, Number.exact, Dyadic.toRat_mul]
  rw [number_sum3_toRat]
  simp only [Number.sub, Number.add, Number.neg,
    Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg, triDetVal, clipDet]
  grind

private def myInViewport (vp : Viewport) (l : Latitude) (x y : Dyadic) : Decision :=
  let isBeyond (n : Dyadic) : Decision := { holds := 0 ≤ n, isSure := l.subpixel < n ∨ n < -l.subpixel }
  .all [isBeyond (x - vp.x), isBeyond (vp.x + vp.width - x), isBeyond (y - vp.y), isBeyond (vp.y + vp.height - y)]

private theorem myInViewport_holds (vp : Viewport) (l : Latitude) (x y : Dyadic) :
    (myInViewport vp l x y).holds =
    (vp.x ≤ x && x ≤ vp.x + vp.width && vp.y ≤ y && y ≤ vp.y + vp.height) := by
  have b1 : decide (0 ≤ x - vp.x) = decide (vp.x ≤ x) := by
    apply decide_eq_decide.mpr
    rw [← Dyadic.toRat_le_toRat_iff, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_sub]
    grind
  have b2 : decide (0 ≤ vp.x + vp.width - x) = decide (x ≤ vp.x + vp.width) := by
    apply decide_eq_decide.mpr
    rw [← Dyadic.toRat_le_toRat_iff, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_sub, Dyadic.toRat_add]
    grind
  have b3 : decide (0 ≤ y - vp.y) = decide (vp.y ≤ y) := by
    apply decide_eq_decide.mpr
    rw [← Dyadic.toRat_le_toRat_iff, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_sub]
    grind
  have b4 : decide (0 ≤ vp.y + vp.height - y) = decide (y ≤ vp.y + vp.height) := by
    apply decide_eq_decide.mpr
    rw [← Dyadic.toRat_le_toRat_iff, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, Dyadic.toRat_sub, Dyadic.toRat_add]
    grind
  unfold myInViewport
  rw [decision_all_holds]
  simp only [List.all_cons, List.all_nil, Bool.and_true, b1, b2, b3, b4, Bool.and_assoc]

/-- The sides of a triangle as they are rasterized, each above 0 on the inner side. -/
def sidesOf (vp : Viewport) (p q r : Corner) : List Plane :=
  [(sideOf vp q r).scale (sideSignOf vp p q r), (sideOf vp r p).scale (sideSignOf vp p q r), (sideOf vp p q).scale (sideSignOf vp p q r)]

/-- What a triangle covers: what is in the viewport, on the inner side of its three sides, and not clipped. -/
theorem triangle_covers_eq (p q r : Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool)
    (pixel : Int × Int) (x y : Dyadic) :
    ∃ s, triangle [p, q, r] vp l unclippedDepth = some s ∧
      (s.covers pixel x y).holds =
        ((vp.x ≤ x && x ≤ vp.x + vp.width && vp.y ≤ y && y ≤ vp.y + vp.height) &&
          (sidesOf vp p q r).all (fun e => (e.isInside l x y).holds) &&
          (clipPlanes vp unclippedDepth p q r).all (fun pl => (pl.isPositive l x y).holds)) := by
  have hdet := triangle_det_toRat p q r vp
  have hsign' :
      (if ((Number.sum [p.w.mul ((q.x.mul r.y).sub (r.x.mul q.y)),
                        q.w.mul ((r.x.mul p.y).sub (p.x.mul r.y)),
                        r.w.mul ((p.x.mul q.y).sub (q.x.mul p.y))]).times (vp.width * vp.height)).value < 0
       then (-1 : Dyadic) else 1) =
      (if triDetVal vp p q r < 0 then (-1 : Dyadic) else 1) := by
    by_cases h : triDetVal vp p q r < 0
    · have h' : ((Number.sum [p.w.mul ((q.x.mul r.y).sub (r.x.mul q.y)),
                              q.w.mul ((r.x.mul p.y).sub (p.x.mul r.y)),
                              r.w.mul ((p.x.mul q.y).sub (q.x.mul p.y))]).times (vp.width * vp.height)).value < 0 :=
        dyadic_lt_zero_iff_toRat.mpr (by rw [hdet]; exact h)
      simp [h, h']
    · have h' : ¬(((Number.sum [p.w.mul ((q.x.mul r.y).sub (r.x.mul q.y)),
                                q.w.mul ((r.x.mul p.y).sub (p.x.mul r.y)),
                                r.w.mul ((p.x.mul q.y).sub (q.x.mul p.y))]).times (vp.width * vp.height)).value < 0) := by
        rw [dyadic_lt_zero_iff_toRat, hdet]; exact h
      simp [h, h']
  have hside := orientationOf_toRat hdet
  have hside' :
      (if (orientationOf vp p q r ((Number.sum [p.w.mul ((q.x.mul r.y).sub (r.x.mul q.y)),
                        q.w.mul ((r.x.mul p.y).sub (p.x.mul r.y)),
                        r.w.mul ((p.x.mul q.y).sub (q.x.mul p.y))]).times (vp.width * vp.height))).value < 0
       then (-1 : Dyadic) else 1) =
      (if orientationVal vp p q r < 0 then (-1 : Dyadic) else 1) := by
    congr 1
    rw [dyadic_lt_zero_iff_toRat, hside]
  have hraw : ∃ s, triangle [p, q, r] vp l unclippedDepth = some s := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hraw
  refine ⟨s, hs, ?_⟩
  have hs' := hs
  dsimp only [triangle] at hs'
  have hcover := congrArg (fun (sh : Shape) => (sh.covers pixel x y).holds) (Option.some.inj hs')
  rw [← hcover, decision_all_holds, List.cons_append, List.all_cons]
  rw [hsign', hside']
  have hrhs : ∀ (a b c : Bool), a = b → (a && c) = (b && c) := by
    intro a b c hab; rw [hab]
  refine (hrhs _ (myInViewport vp l x y).holds _ (by rfl)).trans ?_
  rw [myInViewport_holds]
  simp only [List.all_append, List.all_map, Function.comp_def, Bool.and_assoc, sidesOf, clipPlanes, signOf, sideSignOf, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]

/-- The order in which a triangle's corners are named, from the first on, changes nothing of what it covers (when their lists of clip distances are equally long). -/
theorem triangle_covers_cyclic (p q r : Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool)
    (hd1 : q.distances.length = p.distances.length)
    (s₁ s₂ : Shape)
    (hs₁ : triangle [p, q, r] vp l unclippedDepth = some s₁)
    (hs₂ : triangle [q, r, p] vp l unclippedDepth = some s₂)
    (pixel : Int × Int) (x y : Dyadic) :
    (s₁.covers pixel x y).holds = (s₂.covers pixel x y).holds := by
  obtain ⟨t₁, ht₁, heq₁⟩ := triangle_covers_eq p q r vp l unclippedDepth pixel x y
  obtain ⟨t₂, ht₂, heq₂⟩ := triangle_covers_eq q r p vp l unclippedDepth pixel x y
  have h1 : t₁ = s₁ := Option.some.inj (ht₁.symm.trans hs₁)
  have h2 : t₂ = s₂ := Option.some.inj (ht₂.symm.trans hs₂)
  subst h1; subst h2
  rw [heq₁, heq₂]
  have hdet : triDetVal vp q r p = triDetVal vp p q r := by simp only [triDetVal, clipDet_cyclic]
  have hsign : signOf vp q r p = signOf vp p q r := by simp only [signOf, hdet]
  have hside : sideSignOf vp q r p = sideSignOf vp p q r := by simp only [sideSignOf, orientationVal_cyclic]
  have hsides : (sidesOf vp p q r).all (fun e => (e.isInside l x y).holds) = (sidesOf vp q r p).all (fun e => (e.isInside l x y).holds) := by
    simp only [sidesOf, hside, List.all_cons, List.all_nil, Bool.and_true]
    cases (((sideOf vp q r).scale (sideSignOf vp p q r)).isInside l x y).holds <;> cases (((sideOf vp r p).scale (sideSignOf vp p q r)).isInside l x y).holds <;>
      cases (((sideOf vp p q).scale (sideSignOf vp p q r)).isInside l x y).holds <;> rfl
  have hblend (e0 e1 e2 : Plane) (k0 k1 k2 : Number) :
      ((Plane.blend [e0, e1, e2] [k0, k1, k2]).isPositive l x y).holds =
      ((Plane.blend [e1, e2, e0] [k1, k2, k0]).isPositive l x y).holds := by
    simp only [Plane.isPositive]
    apply decide_eq_decide.mpr
    rw [← Dyadic.toRat_le_toRat_iff, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero,
      plane_blend3_at_toRat, plane_blend3_at_toRat]
    grind
  have hclips : (clipPlanes vp unclippedDepth p q r).all (fun pl => (pl.isPositive l x y).holds) =
      (clipPlanes vp unclippedDepth q r p).all (fun pl => (pl.isPositive l x y).holds) := by
    simp only [clipPlanes, hsign, hd1, List.all_append, List.all_map, Function.comp_def, List.map_cons, List.map_nil]
    congr 1
    · cases unclippedDepth
      · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
        rw [hblend _ _ _ p.z q.z r.z, hblend _ _ _ (p.w.sub p.z) (q.w.sub q.z) (r.w.sub r.z)]
      · rfl
    · congr 1
      funext i
      exact hblend _ _ _ _ _ _
  rw [hsides, hclips]

private theorem sign_val_toRat (d : Rat) :
    (Number.exact (if d < 0 then (-1 : Dyadic) else 1)).value.toRat = if d < 0 then -1 else 1 := by
  by_cases h : d < 0
  · simp [h, Number.exact, Dyadic.toRat_neg, dyadic_toRat_one]
  · simp [h, Number.exact, dyadic_toRat_one]

private theorem scaled_side_at_toRat {vp : Viewport} {j k : Corner} {pj pk : Number × Number}
    (hj : j.onTheGrid? vp = some pj) (hk : k.onTheGrid? vp = some pk) (sign : Number) (x y : Dyadic) :
    (((sideOf vp j k).scale sign).at_ x y).value.toRat = sign.value.toRat *
      ((pk.2.value.toRat - pj.2.value.toRat) * x.toRat + (pj.1.value.toRat - pk.1.value.toRat) * y.toRat +
        (pk.1.value.toRat * pj.2.value.toRat - pj.1.value.toRat * pk.2.value.toRat)) := by
  rw [← sideOf_at_toRat hj hk x y, plane_at_toRat, plane_at_toRat]
  have sc := plane_scale_toRat (sideOf vp j k) sign
  rw [sc.1, sc.2.1, sc.2.2]
  grind

private theorem isInside_of_pos {p : Plane} {l : Latitude} {x y : Dyadic} (h : 0 < (p.at_ x y).value.toRat) :
    (p.isInside l x y).holds = true := by
  simp only [Plane.isInside, decide_eq_true_eq, dyadic_zero_lt_iff_toRat]
  exact .inl h

/-- The factor of the sides makes the area of a triangle that has one a number above 0. -/
private theorem sideSign_area_pos {vp : Viewport} {u v a : Corner} {pu pv pa : Number × Number}
    (hu : u.onTheGrid? vp = some pu) (hv : v.onTheGrid? vp = some pv) (ha : a.onTheGrid? vp = some pa) (harea : areaOf pu pv pa ≠ 0) :
    0 < (sideSignOf vp u v a).value.toRat * areaOf pu pv pa := by
  have h : orientationVal vp u v a = areaOf pu pv pa := by simp only [orientationVal, hu, hv, ha]
  rw [sideSignOf, sign_val_toRat, h]
  split <;> grind

/-- A sample between the ends of one side, in the viewport and not clipped, is covered exactly if that side has it. -/
private theorem covers_on_side (u v a : Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool)
    (pixel : Int × Int) (x y : Dyadic) {pu pv pa : Number × Number}
    (hu : u.onTheGrid? vp = some pu) (hv : v.onTheGrid? vp = some pv) (ha : a.onTheGrid? vp = some pa)
    (harea : 0 < (sideSignOf vp u v a).value.toRat * areaOf pu pv pa)
    (hin_vp : vp.x ≤ x ∧ x ≤ vp.x + vp.width ∧ vp.y ≤ y ∧ y ≤ vp.y + vp.height)
    (α β : Rat) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    (hx : x.toRat = α * pu.1.value.toRat + β * pv.1.value.toRat)
    (hy : y.toRat = α * pu.2.value.toRat + β * pv.2.value.toRat)
    (hclip : ∀ pl ∈ clipPlanes vp unclippedDepth u v a, (pl.isPositive l x y).holds = true)
    (s : Shape) (hs : triangle [u, v, a] vp l unclippedDepth = some s) :
    (s.covers pixel x y).holds = (((sideOf vp u v).scale (sideSignOf vp u v a)).isInside l x y).holds := by
  obtain ⟨t, ht, heq⟩ := triangle_covers_eq u v a vp l unclippedDepth pixel x y
  have hts : t = s := Option.some.inj (ht.symm.trans hs)
  subst hts
  rw [heq]
  have hβ' : β = 1 - α := by grind
  have h0 : (((sideOf vp v a).scale (sideSignOf vp u v a)).isInside l x y).holds = true := by
    apply isInside_of_pos
    rw [scaled_side_at_toRat hv ha, hx, hy, hβ']
    have : (sideSignOf vp u v a).value.toRat *
        ((pa.2.value.toRat - pv.2.value.toRat) * (α * pu.1.value.toRat + (1 - α) * pv.1.value.toRat) +
          (pv.1.value.toRat - pa.1.value.toRat) * (α * pu.2.value.toRat + (1 - α) * pv.2.value.toRat) +
          (pa.1.value.toRat * pv.2.value.toRat - pv.1.value.toRat * pa.2.value.toRat)) =
        α * ((sideSignOf vp u v a).value.toRat * areaOf pu pv pa) := by simp only [areaOf]; grind
    rw [this]
    exact Rat.mul_pos hα harea
  have h1 : (((sideOf vp a u).scale (sideSignOf vp u v a)).isInside l x y).holds = true := by
    apply isInside_of_pos
    rw [scaled_side_at_toRat ha hu, hx, hy]
    have hα' : α = 1 - β := by grind
    rw [hα']
    have : (sideSignOf vp u v a).value.toRat *
        ((pu.2.value.toRat - pa.2.value.toRat) * ((1 - β) * pu.1.value.toRat + β * pv.1.value.toRat) +
          (pa.1.value.toRat - pu.1.value.toRat) * ((1 - β) * pu.2.value.toRat + β * pv.2.value.toRat) +
          (pu.1.value.toRat * pa.2.value.toRat - pa.1.value.toRat * pu.2.value.toRat)) =
        β * ((sideSignOf vp u v a).value.toRat * areaOf pu pv pa) := by simp only [areaOf]; grind
    rw [this]
    exact Rat.mul_pos hβ harea
  have hvp : (vp.x ≤ x && x ≤ vp.x + vp.width && vp.y ≤ y && y ≤ vp.y + vp.height) = true := by
    simp [hin_vp.1, hin_vp.2.1, hin_vp.2.2.1, hin_vp.2.2.2]
  have hc : (clipPlanes vp unclippedDepth u v a).all (fun pl => (pl.isPositive l x y).holds) = true := List.all_eq_true.mpr hclip
  rw [hvp, hc]
  simp only [sidesOf, List.all_cons, List.all_nil, h0, h1, Bool.true_and, Bool.and_true]

end Shaders.Render

namespace Shaders

open Raster.Real Shaders.Render

/-- spec 067 FR6, FR16: Watertightness of `Shaders.Render.triangle` under the top-left
edge tie-breaking rule (`Plane.isInside`). For two triangles `[u, v, a]` and `[v, u, b]`
sharing a directed edge with opposite winding along that edge, which are seen the same way
round, so that they lie on different sides of the edge as it is rasterized:
1. No sample point `(x, y)` is covered by both triangles (exclusion).
2. Every sample point `(x, y)` strictly between the places that `u` and `v` have on the grid,
   in the viewport and not clipped of either triangle, is covered by **exactly one** of the two
   triangles, if all corners are in front of the eye and both triangles have an area on the grid. -/
theorem watertight (u v a b : Corner) (vp : Viewport) (l1 l2 : Latitude)
    (unclippedDepth1 unclippedDepth2 : Bool)
    (s1 s2 : Shape)
    (hs1 : triangle [u, v, a] vp l1 unclippedDepth1 = some s1)
    (hs2 : triangle [v, u, b] vp l2 unclippedDepth2 = some s2)
    (hwind : (orientationVal vp u v a < 0) = (orientationVal vp v u b < 0)) :
    (∀ (pixel : Int × Int) (x y : Dyadic),
      ¬((s1.covers pixel x y).holds = true ∧ (s2.covers pixel x y).holds = true)) ∧
    (∀ (pixel : Int × Int) (x y : Dyadic) (pu pv pa pb : Number × Number),
      u.onTheGrid? vp = some pu → v.onTheGrid? vp = some pv → a.onTheGrid? vp = some pa → b.onTheGrid? vp = some pb →
      areaOf pu pv pa ≠ 0 → areaOf pv pu pb ≠ 0 →
      vp.x ≤ x → x ≤ vp.x + vp.width → vp.y ≤ y → y ≤ vp.y + vp.height →
      (∃ α β : Rat, 0 < α ∧ 0 < β ∧ α + β = 1 ∧
        x.toRat = α * pu.1.value.toRat + β * pv.1.value.toRat ∧ y.toRat = α * pu.2.value.toRat + β * pv.2.value.toRat) →
      (∀ pl ∈ clipPlanes vp unclippedDepth1 u v a, (pl.isPositive l1 x y).holds = true) →
      (∀ pl ∈ clipPlanes vp unclippedDepth2 v u b, (pl.isPositive l2 x y).holds = true) →
      ((s1.covers pixel x y).holds = true ∧ (s2.covers pixel x y).holds = false) ∨
      ((s1.covers pixel x y).holds = false ∧ (s2.covers pixel x y).holds = true)) := by
  have hswap := sideOf_swap_toRat vp u v
  have hs_eq : sideSignOf vp v u b = sideSignOf vp u v a := by simp only [sideSignOf, hwind]
  have hneg : ((sideOf vp v u).scale (sideSignOf vp v u b)).a.value.toRat = -((sideOf vp u v).scale (sideSignOf vp u v a)).a.value.toRat ∧
      ((sideOf vp v u).scale (sideSignOf vp v u b)).b.value.toRat = -((sideOf vp u v).scale (sideSignOf vp u v a)).b.value.toRat ∧
      ((sideOf vp v u).scale (sideSignOf vp v u b)).c.value.toRat = -((sideOf vp u v).scale (sideSignOf vp u v a)).c.value.toRat := by
    rw [hs_eq]
    have c1 := plane_scale_toRat (sideOf vp u v) (sideSignOf vp u v a)
    have c2 := plane_scale_toRat (sideOf vp v u) (sideSignOf vp u v a)
    rw [c1.1, c1.2.1, c1.2.2, c2.1, c2.2.1, c2.2.2, hswap.1, hswap.2.1, hswap.2.2]
    grind
  constructor
  · intro pixel x y ⟨hc1, hc2⟩
    obtain ⟨t1, ht1, heq1⟩ := triangle_covers_eq u v a vp l1 unclippedDepth1 pixel x y
    obtain ⟨t2, ht2, heq2⟩ := triangle_covers_eq v u b vp l2 unclippedDepth2 pixel x y
    have : t1 = s1 := Option.some.inj (ht1.symm.trans hs1)
    have : t2 = s2 := Option.some.inj (ht2.symm.trans hs2)
    subst t1; subst t2
    rw [heq1] at hc1
    rw [heq2] at hc2
    simp only [sidesOf, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hc1 hc2
    exact plane_isInside_disjoint l1 l2 x y hneg.1 hneg.2.1 hneg.2.2 ⟨hc1.1.2.2.2, hc2.1.2.2.2⟩
  · intro pixel x y pu pv pa pb hu hv ha hb hne1 hne2 hx1 hx2 hy1 hy2 ⟨α, β, hα, hβ, hsum, hx, hy⟩ hclip1 hclip2
    have harea1 := sideSign_area_pos hu hv ha hne1
    have harea2 := sideSign_area_pos hv hu hb hne2
    have he1 := covers_on_side u v a vp l1 unclippedDepth1 pixel x y hu hv ha harea1 ⟨hx1, hx2, hy1, hy2⟩ α β hα hβ hsum hx hy hclip1 s1 hs1
    have he2 := covers_on_side v u b vp l2 unclippedDepth2 pixel x y hv hu hb harea2 ⟨hx1, hx2, hy1, hy2⟩ β α hβ hα
      (by grind) (by grind) (by grind) hclip2 s2 hs2
    have hnd : ((sideOf vp u v).scale (sideSignOf vp u v a)).a.value.toRat ≠ 0 ∨ ((sideOf vp u v).scale (sideSignOf vp u v a)).b.value.toRat ≠ 0 := by
      have c1 := plane_scale_toRat (sideOf vp u v) (sideSignOf vp u v a)
      have hsign_ne : (sideSignOf vp u v a).value.toRat ≠ 0 := fun h0 => by rw [h0, Rat.zero_mul] at harea1; exact Rat.lt_irrefl harea1
      rw [c1.1, c1.2.1]
      simp only [sideOf, hu, hv, Number.sub, Number.add, Number.neg, Dyadic.toRat_add, Dyadic.toRat_neg]
      if hya : pv.2.value.toRat + -pu.2.value.toRat = 0 then
        if hxb : pu.1.value.toRat + -pv.1.value.toRat = 0 then
          exfalso
          have e1 : pv.2.value.toRat = pu.2.value.toRat := by grind
          have e2 : pu.1.value.toRat = pv.1.value.toRat := by grind
          have : areaOf pu pv pa = 0 := by simp only [areaOf, e1, e2]; grind
          rw [this, Rat.mul_zero] at harea1
          exact Rat.lt_irrefl harea1
        else exact .inr fun h => (Rat.mul_eq_zero.mp h).elim hxb hsign_ne
      else exact .inl fun h => (Rat.mul_eq_zero.mp h).elim hya hsign_ne
    have hexcl := plane_isInside_exclusive l1 l2 x y hneg.1 hneg.2.1 hneg.2.2 hnd
    rw [he1, he2, hexcl]
    cases (((sideOf vp u v).scale (sideSignOf vp u v a)).isInside l1 x y).holds <;> simp

end Shaders
