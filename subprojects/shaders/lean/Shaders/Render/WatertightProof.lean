import Shaders.Render.Rasterize

/-!
# Watertight triangle rasterization

Proof that `Shaders.Render.triangle` with the top-left tie-breaking rule in `Plane.isInside`
is watertight across a shared edge: for two triangles sharing a directed edge with opposite
winding along that edge, no sample point is covered by both triangles, and every sample point
strictly inside the shared edge (inside the viewport and clip volume, for non-degenerate
triangles with matching orientation) is covered by exactly one of the two triangles.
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

/-! ## Edge planes and clip-space determinants -/

private def triEdge (vp : Viewport) (j k : Corner) : Plane :=
  let a := (j.y.mul k.w).sub (k.y.mul j.w)
  let b := (k.x.mul j.w).sub (j.x.mul k.w)
  let c := (j.x.mul k.y).sub (k.x.mul j.y)
  { a := a.times (2 * vp.height),
    b := b.times (-2 * vp.width),
    c := .sum [a.times (-(vp.height * (2 * vp.x + vp.width))),
               b.times (vp.width * (vp.height + 2 * vp.y)),
               c.times (vp.width * vp.height)] }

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

private theorem clipDet_self_left (j k : Corner) : clipDet j j k = 0 := by
  simp only [clipDet]; grind

private theorem clipDet_self_mid (j k : Corner) : clipDet j k j = 0 := by
  simp only [clipDet]; grind

private theorem clipDet_self_right (j k : Corner) : clipDet k j j = 0 := by
  simp only [clipDet]; grind

private theorem triEdge_toRat (vp : Viewport) (j k : Corner) :
    let a := j.y.value.toRat * k.w.value.toRat - k.y.value.toRat * j.w.value.toRat
    let b := k.x.value.toRat * j.w.value.toRat - j.x.value.toRat * k.w.value.toRat
    let c := j.x.value.toRat * k.y.value.toRat - k.x.value.toRat * j.y.value.toRat
    (triEdge vp j k).a.value.toRat = 2 * vp.height.toRat * a ∧
    (triEdge vp j k).b.value.toRat = -2 * vp.width.toRat * b ∧
    (triEdge vp j k).c.value.toRat =
      -(vp.height.toRat * (2 * vp.x.toRat + vp.width.toRat)) * a +
      vp.width.toRat * (vp.height.toRat + 2 * vp.y.toRat) * b +
      vp.width.toRat * vp.height.toRat * c := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [triEdge, Number.times, Number.mul, Number.sub, Number.add, Number.neg, Number.exact,
      Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg]
    have h2 : (2 : Dyadic).toRat = 2 := rfl
    rw [h2]; grind
  · simp only [triEdge, Number.times, Number.mul, Number.sub, Number.add, Number.neg, Number.exact,
      Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg]
    have h2 : (2 : Dyadic).toRat = 2 := rfl
    rw [h2]; grind
  · dsimp only [triEdge]
    rw [number_sum3_toRat]
    simp only [Number.times, Number.mul, Number.sub, Number.add, Number.neg, Number.exact,
      Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_neg]
    have h2 : (2 : Dyadic).toRat = 2 := rfl
    rw [h2]; grind

private theorem triEdge_swap_toRat (vp : Viewport) (j k : Corner) :
    (triEdge vp k j).a.value.toRat = -(triEdge vp j k).a.value.toRat ∧
    (triEdge vp k j).b.value.toRat = -(triEdge vp j k).b.value.toRat ∧
    (triEdge vp k j).c.value.toRat = -(triEdge vp j k).c.value.toRat := by
  have h1 := triEdge_toRat vp j k
  have h2 := triEdge_toRat vp k j
  dsimp only at h1 h2
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  grind

private theorem triEdge_at_eq_clipDet (vp : Viewport) (j k u v : Corner) (x y : Dyadic)
    (hw : vp.width.toRat ≠ 0) (hh : vp.height.toRat ≠ 0)
    (α β : Rat)
    (hx : α * u.x.value.toRat + β * v.x.value.toRat = (2 * (x.toRat - vp.x.toRat) - vp.width.toRat) / vp.width.toRat)
    (hy : α * u.y.value.toRat + β * v.y.value.toRat = (vp.height.toRat - 2 * (y.toRat - vp.y.toRat)) / vp.height.toRat)
    (hz : α * u.w.value.toRat + β * v.w.value.toRat = 1) :
    ((triEdge vp j k).at_ x y).value.toRat =
      vp.width.toRat * vp.height.toRat * (α * clipDet u j k + β * clipDet v j k) := by
  have h := triEdge_toRat vp j k
  dsimp only at h
  rw [plane_at_toRat, h.1, h.2.1, h.2.2]
  have hx' : vp.width.toRat * (α * u.x.value.toRat + β * v.x.value.toRat) =
      2 * (x.toRat - vp.x.toRat) - vp.width.toRat := by
    rw [hx, Rat.mul_comm, Rat.div_mul_cancel hw]
  have hy' : vp.height.toRat * (α * u.y.value.toRat + β * v.y.value.toRat) =
      vp.height.toRat - 2 * (y.toRat - vp.y.toRat) := by
    rw [hy, Rat.mul_comm, Rat.div_mul_cancel hh]
  simp only [clipDet]
  have hx_eq : 2 * x.toRat - (2 * vp.x.toRat + vp.width.toRat) =
      vp.width.toRat * (α * u.x.value.toRat + β * v.x.value.toRat) := by
    rw [hx']; grind
  have hy_eq : vp.height.toRat + 2 * vp.y.toRat - 2 * y.toRat =
      vp.height.toRat * (α * u.y.value.toRat + β * v.y.value.toRat) := by
    rw [hy']; grind
  have hstep :
      2 * vp.height.toRat * (j.y.value.toRat * k.w.value.toRat - k.y.value.toRat * j.w.value.toRat) * x.toRat +
      -2 * vp.width.toRat * (k.x.value.toRat * j.w.value.toRat - j.x.value.toRat * k.w.value.toRat) * y.toRat +
      (-(vp.height.toRat * (2 * vp.x.toRat + vp.width.toRat)) * (j.y.value.toRat * k.w.value.toRat - k.y.value.toRat * j.w.value.toRat) +
        vp.width.toRat * (vp.height.toRat + 2 * vp.y.toRat) * (k.x.value.toRat * j.w.value.toRat - j.x.value.toRat * k.w.value.toRat) +
        vp.width.toRat * vp.height.toRat * (j.x.value.toRat * k.y.value.toRat - k.x.value.toRat * j.y.value.toRat)) =
      vp.height.toRat * (j.y.value.toRat * k.w.value.toRat - k.y.value.toRat * j.w.value.toRat) *
        (2 * x.toRat - (2 * vp.x.toRat + vp.width.toRat)) +
      vp.width.toRat * (k.x.value.toRat * j.w.value.toRat - j.x.value.toRat * k.w.value.toRat) *
        (vp.height.toRat + 2 * vp.y.toRat - 2 * y.toRat) +
      vp.width.toRat * vp.height.toRat * (j.x.value.toRat * k.y.value.toRat - k.x.value.toRat * j.y.value.toRat) * 1 := by
    grind
  rw [hstep, hx_eq, hy_eq, ← hz]
  grind

private theorem triEdge_nondeg_of_det_ne {vp : Viewport} {u v a : Corner}
    (hdet : triDetVal vp u v a ≠ 0)
    {x y : Dyadic}
    (h0 : ((triEdge vp u v).at_ x y).value.toRat = 0) :
    (triEdge vp u v).a.value.toRat ≠ 0 ∨ (triEdge vp u v).b.value.toRat ≠ 0 := by
  if ha : (triEdge vp u v).a.value.toRat = 0 then
    if hb : (triEdge vp u v).b.value.toRat = 0 then
      exfalso
      have hc : (triEdge vp u v).c.value.toRat = 0 := by
        rw [plane_at_toRat, ha, hb] at h0; grind
      have he := triEdge_toRat vp u v
      dsimp only at he
      rw [he.1] at ha
      rw [he.2.1] at hb
      rw [he.2.2] at hc
      have hwh : vp.width.toRat ≠ 0 ∧ vp.height.toRat ≠ 0 := by
        constructor <;> intro hz <;> apply hdet <;> simp [triDetVal, hz]
      have ha' : u.y.value.toRat * v.w.value.toRat - v.y.value.toRat * u.w.value.toRat = 0 := by
        have : 2 * vp.height.toRat ≠ 0 := by grind
        exact (Rat.mul_eq_zero.mp ha).resolve_left this
      have hb' : v.x.value.toRat * u.w.value.toRat - u.x.value.toRat * v.w.value.toRat = 0 := by
        have : -2 * vp.width.toRat ≠ 0 := by grind
        exact (Rat.mul_eq_zero.mp hb).resolve_left this
      have hc' : u.x.value.toRat * v.y.value.toRat - v.x.value.toRat * u.y.value.toRat = 0 := by
        rw [ha', hb'] at hc
        have hmul : vp.width.toRat * vp.height.toRat ≠ 0 := fun hz =>
          (Rat.mul_eq_zero.mp hz).elim hwh.1 hwh.2
        have hc0 : vp.width.toRat * vp.height.toRat * (u.x.value.toRat * v.y.value.toRat - v.x.value.toRat * u.y.value.toRat) = 0 := by
          grind
        exact (Rat.mul_eq_zero.mp hc0).resolve_left hmul
      apply hdet
      simp only [triDetVal, clipDet]
      have hclip :
          u.w.value.toRat * (v.x.value.toRat * a.y.value.toRat - a.x.value.toRat * v.y.value.toRat) +
          v.w.value.toRat * (a.x.value.toRat * u.y.value.toRat - u.x.value.toRat * a.y.value.toRat) +
          a.w.value.toRat * (u.x.value.toRat * v.y.value.toRat - v.x.value.toRat * u.y.value.toRat) =
          a.x.value.toRat * (u.y.value.toRat * v.w.value.toRat - v.y.value.toRat * u.w.value.toRat) +
          a.y.value.toRat * (v.x.value.toRat * u.w.value.toRat - u.x.value.toRat * v.w.value.toRat) +
          a.w.value.toRat * (u.x.value.toRat * v.y.value.toRat - v.x.value.toRat * u.y.value.toRat) := by
        grind
      rw [hclip, ha', hb', hc']
      grind
    else
      exact .inr hb
  else
    exact .inl ha

/-! ## Unfolding `Shaders.Render.triangle` -/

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

private theorem triangle_covers_eq (p q r : Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool)
    (pixel : Int × Int) (x y : Dyadic) :
    ∃ s, triangle [p, q, r] vp l unclippedDepth = some s ∧
      let sign : Number := .exact (if triDetVal vp p q r < 0 then -1 else 1)
      let e0 := (triEdge vp q r).scale sign
      let e1 := (triEdge vp r p).scale sign
      let e2 := (triEdge vp p q).scale sign
      let edges := [e0, e1, e2]
      let depths := Plane.blend edges [p.z, q.z, r.z]
      let bounds := if unclippedDepth then [] else [depths, Plane.blend edges [p.w.sub p.z, q.w.sub q.z, r.w.sub r.z]]
      let distances := (List.range p.distances.length).map fun i =>
        Plane.blend edges ([p, q, r].map fun c => c.distances.getD i (.exact 0))
      (s.covers pixel x y).holds =
        ((vp.x ≤ x && x ≤ vp.x + vp.width && vp.y ≤ y && y ≤ vp.y + vp.height) &&
          edges.all (fun e => (e.isInside l x y).holds) &&
          (bounds ++ distances).all (fun pl => (pl.isPositive l x y).holds)) := by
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
  have hraw : ∃ s, triangle [p, q, r] vp l unclippedDepth = some s := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hraw
  refine ⟨s, hs, ?_⟩
  have hs' := hs
  dsimp only [triangle] at hs'
  have hcover := congrArg (fun (sh : Shape) => (sh.covers pixel x y).holds) (Option.some.inj hs')
  rw [← hcover, decision_all_holds, List.cons_append, List.all_cons]
  rw [hsign']
  have hrhs : ∀ (a b c : Bool), a = b → (a && c) = (b && c) := by
    intro a b c hab; rw [hab]
  refine (hrhs _ (myInViewport vp l x y).holds _ (by rfl)).trans ?_
  rw [myInViewport_holds]
  simp only [List.all_append, List.all_map, Function.comp_def, Bool.and_assoc]
  rfl

/-- Cyclic permutation of a triangle's vertices preserves coverage (when clip distance
arrays have the same length). -/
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
  have hdet_eq : triDetVal vp q r p = triDetVal vp p q r := by
    simp only [triDetVal, clipDet_cyclic]
  have hpos_blend (e0 e1 e2 : Plane) (k0 k1 k2 : Number) :
      ((Plane.blend [e0, e1, e2] [k0, k1, k2]).isPositive l x y).holds =
      ((Plane.blend [e1, e2, e0] [k1, k2, k0]).isPositive l x y).holds := by
    simp only [Plane.isPositive]
    apply decide_eq_decide.mpr
    rw [← Dyadic.toRat_le_toRat_iff, ← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero,
      plane_blend3_at_toRat, plane_blend3_at_toRat]
    grind
  simp only [hdet_eq, hd1, List.all_cons, List.all_nil, List.all_append, Bool.and_true]
  cases unclippedDepth
  · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, List.all_map, Function.comp_def]
    rw [hpos_blend _ _ _ p.z q.z r.z, hpos_blend _ _ _ (p.w.sub p.z) (q.w.sub q.z) (r.w.sub r.z)]
    have hmap : ((List.range p.distances.length).all fun i =>
        ((Plane.blend [(triEdge vp q r).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp r p).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp p q).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1))]
          ([p, q, r].map fun c => c.distances.getD i (.exact 0))).isPositive l x y).holds) =
      ((List.range p.distances.length).all fun i =>
        ((Plane.blend [(triEdge vp r p).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp p q).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp q r).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1))]
          ([q, r, p].map fun c => c.distances.getD i (.exact 0))).isPositive l x y).holds) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.map_cons, List.map_nil]
      exact ⟨fun h i hi => by rw [← hpos_blend _ _ _ (p.distances.getD i (.exact 0)) (q.distances.getD i (.exact 0)) (r.distances.getD i (.exact 0))]; exact h i hi,
             fun h i hi => by rw [hpos_blend _ _ _ (p.distances.getD i (.exact 0)) (q.distances.getD i (.exact 0)) (r.distances.getD i (.exact 0))]; exact h i hi⟩
    rw [hmap]
    grind
  · simp only [↓reduceIte, List.all_nil, Bool.true_and, List.all_map, Function.comp_def]
    have hmap : ((List.range p.distances.length).all fun i =>
        ((Plane.blend [(triEdge vp q r).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp r p).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp p q).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1))]
          ([p, q, r].map fun c => c.distances.getD i (.exact 0))).isPositive l x y).holds) =
      ((List.range p.distances.length).all fun i =>
        ((Plane.blend [(triEdge vp r p).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp p q).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1)),
                       (triEdge vp q r).scale (Number.exact (if triDetVal vp p q r < 0 then -1 else 1))]
          ([q, r, p].map fun c => c.distances.getD i (.exact 0))).isPositive l x y).holds) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.map_cons, List.map_nil]
      exact ⟨fun h i hi => by rw [← hpos_blend _ _ _ (p.distances.getD i (.exact 0)) (q.distances.getD i (.exact 0)) (r.distances.getD i (.exact 0))]; exact h i hi,
             fun h i hi => by rw [hpos_blend _ _ _ (p.distances.getD i (.exact 0)) (q.distances.getD i (.exact 0)) (r.distances.getD i (.exact 0))]; exact h i hi⟩
    rw [hmap]
    grind

private theorem sign_val_toRat (d : Rat) :
    (Number.exact (if d < 0 then (-1 : Dyadic) else 1)).value.toRat = if d < 0 then -1 else 1 := by
  by_cases h : d < 0
  · simp [h, Number.exact, Dyadic.toRat_neg, dyadic_toRat_one]
  · simp [h, Number.exact, dyadic_toRat_one]

private theorem signed_det_pos {d : Rat} (hd : d ≠ 0) :
    0 < (if d < 0 then (-1 : Rat) else 1) * d := by
  by_cases h : d < 0
  · simp only [h, ↓reduceIte]; grind
  · simp only [h, ↓reduceIte]; grind

private theorem tri_isPositive_iff {k : Rat} (hk : 0 < k) {p : Plane} {l : Latitude} {x y : Dyadic} {r : Rat}
    (hv : (p.at_ x y).value.toRat = k * r) :
    (p.isPositive l x y).holds = true ↔ 0 ≤ r := by
  simp only [Plane.isPositive, decide_eq_true_eq]
  rw [← Dyadic.toRat_le_toRat_iff, dyadic_toRat_zero, hv]
  constructor
  · intro h
    if hr : r < 0 then
      exfalso
      have hneg : k * r < 0 := by
        have : 0 < k * (-r) := Rat.mul_pos hk (by grind)
        rw [Rat.mul_neg] at this
        grind
      grind
    else
      grind
  · intro h
    exact Rat.mul_nonneg (Rat.le_of_lt hk) h

private theorem tri_isInside_pos_true {k : Rat} (hk : 0 < k) {p : Plane} {l : Latitude} {x y : Dyadic}
    (hv : (p.at_ x y).value.toRat = k) :
    (p.isInside l x y).holds = true := by
  simp only [Plane.isInside, decide_eq_true_eq, dyadic_zero_lt_iff_toRat]
  exact .inl (by rw [hv]; exact hk)

private theorem tri_covers_on_edge (u v a : Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool)
    (pixel : Int × Int) (x y : Dyadic)
    (hvp_w : 0 < vp.width.toRat) (hvp_h : 0 < vp.height.toRat)
    (hin_vp : vp.x ≤ x ∧ x ≤ vp.x + vp.width ∧ vp.y ≤ y ∧ y ≤ vp.y + vp.height)
    (hdet : triDetVal vp u v a ≠ 0)
    (α β : Rat) (hα : 0 < α) (hβ : 0 < β)
    (hx : α * u.x.value.toRat + β * v.x.value.toRat = (2 * (x.toRat - vp.x.toRat) - vp.width.toRat) / vp.width.toRat)
    (hy : α * u.y.value.toRat + β * v.y.value.toRat = (vp.height.toRat - 2 * (y.toRat - vp.y.toRat)) / vp.height.toRat)
    (hz : α * u.w.value.toRat + β * v.w.value.toRat = 1)
    (hdepth : unclippedDepth = false → 0 ≤ α * u.z.value.toRat + β * v.z.value.toRat ∧ α * u.z.value.toRat + β * v.z.value.toRat ≤ 1)
    (hdist : ∀ i < u.distances.length, 0 ≤ α * (u.distances.getD i (.exact 0)).value.toRat + β * (v.distances.getD i (.exact 0)).value.toRat)
    (s : Shape) (hs : triangle [u, v, a] vp l unclippedDepth = some s) :
    let sign : Number := .exact (if triDetVal vp u v a < 0 then -1 else 1)
    (s.covers pixel x y).holds = (((triEdge vp u v).scale sign).isInside l x y).holds := by
  obtain ⟨t, ht, heq⟩ := triangle_covers_eq u v a vp l unclippedDepth pixel x y
  have hts : t = s := Option.some.inj (ht.symm.trans hs)
  subst hts
  rw [heq]
  let sign : Number := .exact (if triDetVal vp u v a < 0 then -1 else 1)
  let sv : Rat := if triDetVal vp u v a < 0 then -1 else 1
  have hsv : sign.value.toRat = sv := sign_val_toRat (triDetVal vp u v a)
  let K : Rat := sv * triDetVal vp u v a
  have hK : 0 < K := signed_det_pos hdet
  have hw0 : vp.width.toRat ≠ 0 := Rat.ne_of_gt hvp_w
  have hh0 : vp.height.toRat ≠ 0 := Rat.ne_of_gt hvp_h
  have he0_val : (((triEdge vp v a).scale sign).at_ x y).value.toRat = K * α := by
    rw [plane_at_toRat]
    have sc := plane_scale_toRat (triEdge vp v a) sign
    rw [sc.1, sc.2.1, sc.2.2, hsv]
    have : sv * ((triEdge vp v a).at_ x y).value.toRat =
        ((triEdge vp v a).a.value.toRat * sv) * x.toRat +
        ((triEdge vp v a).b.value.toRat * sv) * y.toRat +
        (triEdge vp v a).c.value.toRat * sv := by rw [plane_at_toRat]; grind
    rw [← this, triEdge_at_eq_clipDet vp v a u v x y hw0 hh0 α β hx hy hz, clipDet_self_left]
    simp only [K, triDetVal]; grind
  have he1_val : (((triEdge vp a u).scale sign).at_ x y).value.toRat = K * β := by
    rw [plane_at_toRat]
    have sc := plane_scale_toRat (triEdge vp a u) sign
    rw [sc.1, sc.2.1, sc.2.2, hsv]
    have : sv * ((triEdge vp a u).at_ x y).value.toRat =
        ((triEdge vp a u).a.value.toRat * sv) * x.toRat +
        ((triEdge vp a u).b.value.toRat * sv) * y.toRat +
        (triEdge vp a u).c.value.toRat * sv := by rw [plane_at_toRat]; grind
    rw [← this, triEdge_at_eq_clipDet vp a u u v x y hw0 hh0 α β hx hy hz, clipDet_self_mid, clipDet_cyclic u v a]
    simp only [K, triDetVal]; grind
  have he2_val : (((triEdge vp u v).scale sign).at_ x y).value.toRat = 0 := by
    rw [plane_at_toRat]
    have sc := plane_scale_toRat (triEdge vp u v) sign
    rw [sc.1, sc.2.1, sc.2.2, hsv]
    have : sv * ((triEdge vp u v).at_ x y).value.toRat =
        ((triEdge vp u v).a.value.toRat * sv) * x.toRat +
        ((triEdge vp u v).b.value.toRat * sv) * y.toRat +
        (triEdge vp u v).c.value.toRat * sv := by rw [plane_at_toRat]; grind
    rw [← this, triEdge_at_eq_clipDet vp u v u v x y hw0 hh0 α β hx hy hz, clipDet_self_left, clipDet_self_mid]
    grind
  have hblend (k0 k1 k2 : Number) :
      ((Plane.blend [(triEdge vp v a).scale sign, (triEdge vp a u).scale sign, (triEdge vp u v).scale sign] [k0, k1, k2]).at_ x y).value.toRat =
      K * (α * k0.value.toRat + β * k1.value.toRat) := by
    rw [plane_blend3_at_toRat, he0_val, he1_val, he2_val]; grind
  have hvp_b : (vp.x ≤ x && x ≤ vp.x + vp.width && vp.y ≤ y && y ≤ vp.y + vp.height) = true := by
    simp [hin_vp.1, hin_vp.2.1, hin_vp.2.2.1, hin_vp.2.2.2]
  have he0_b : (((triEdge vp v a).scale sign).isInside l x y).holds = true :=
    tri_isInside_pos_true (Rat.mul_pos hK hα) he0_val
  have he1_b : (((triEdge vp a u).scale sign).isInside l x y).holds = true :=
    tri_isInside_pos_true (Rat.mul_pos hK hβ) he1_val
  have hdist_b : ((List.range u.distances.length).map fun i =>
      Plane.blend [(triEdge vp v a).scale sign, (triEdge vp a u).scale sign, (triEdge vp u v).scale sign]
        ([u, v, a].map fun c => c.distances.getD i (.exact 0))).all (fun pl => (pl.isPositive l x y).holds) = true := by
    rw [List.all_map, List.all_eq_true]
    intro i hi
    simp only [List.mem_range] at hi
    dsimp only [Function.comp_def, List.map_cons, List.map_nil]
    exact (tri_isPositive_iff hK (hblend _ _ _)).mpr (hdist i hi)
  have hbounds_b : (if unclippedDepth then [] else
      [Plane.blend [(triEdge vp v a).scale sign, (triEdge vp a u).scale sign, (triEdge vp u v).scale sign] [u.z, v.z, a.z],
       Plane.blend [(triEdge vp v a).scale sign, (triEdge vp a u).scale sign, (triEdge vp u v).scale sign] [u.w.sub u.z, v.w.sub v.z, a.w.sub a.z]]).all
      (fun pl => (pl.isPositive l x y).holds) = true := by
    cases hun : unclippedDepth
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
      have hd := hdepth hun
      have h1 : ((Plane.blend [(triEdge vp v a).scale sign, (triEdge vp a u).scale sign, (triEdge vp u v).scale sign] [u.z, v.z, a.z]).isPositive l x y).holds = true :=
        (tri_isPositive_iff hK (hblend _ _ _)).mpr hd.1
      have h2 : ((Plane.blend [(triEdge vp v a).scale sign, (triEdge vp a u).scale sign, (triEdge vp u v).scale sign] [u.w.sub u.z, v.w.sub v.z, a.w.sub a.z]).isPositive l x y).holds = true := by
        apply (tri_isPositive_iff hK (hblend _ _ _)).mpr
        simp only [Number.sub, Number.add, Number.neg, Dyadic.toRat_add, Dyadic.toRat_neg]
        grind
      rw [h1, h2]; rfl
    · rfl
  simp only [List.all_cons, List.all_nil, List.all_append, Bool.and_true]
  rw [hvp_b, he0_b, he1_b, hbounds_b, hdist_b]
  simp only [Bool.true_and, Bool.and_true]

end Shaders.Render

namespace Shaders

open Raster.Real Shaders.Render

/-- spec 067 FR6, FR16: Watertightness of `Shaders.Render.triangle` under the top-left
edge tie-breaking rule (`Plane.isInside`). For two triangles `[u, v, a]` and `[v, u, b]`
sharing a directed edge with opposite winding along that edge:
1. No sample point `(x, y)` is covered by both triangles (exclusion).
2. Every sample point `(x, y)` strictly inside the shared edge (within the viewport and
   clip volume, for non-degenerate triangles with matching orientation) is covered by
   **exactly one** of the two triangles. -/
theorem watertight (u v a b : Corner) (vp : Viewport) (l1 l2 : Latitude)
    (unclippedDepth1 unclippedDepth2 : Bool)
    (s1 s2 : Shape)
    (hs1 : triangle [u, v, a] vp l1 unclippedDepth1 = some s1)
    (hs2 : triangle [v, u, b] vp l2 unclippedDepth2 = some s2)
    (hwind : (triDetVal vp u v a < 0) = (triDetVal vp v u b < 0)) :
    (∀ (pixel : Int × Int) (x y : Dyadic),
      ¬((s1.covers pixel x y).holds = true ∧ (s2.covers pixel x y).holds = true)) ∧
    (∀ (pixel : Int × Int) (x y : Dyadic),
      0 < vp.width.toRat → 0 < vp.height.toRat →
      vp.x ≤ x → x ≤ vp.x + vp.width → vp.y ≤ y → y ≤ vp.y + vp.height →
      0 < triDetVal vp u v a * triDetVal vp v u b →
      v.distances.length = u.distances.length →
      unclippedDepth1 = unclippedDepth2 →
      (∃ α β : Rat, 0 < α ∧ 0 < β ∧
        α * u.x.value.toRat + β * v.x.value.toRat = (2 * (x.toRat - vp.x.toRat) - vp.width.toRat) / vp.width.toRat ∧
        α * u.y.value.toRat + β * v.y.value.toRat = (vp.height.toRat - 2 * (y.toRat - vp.y.toRat)) / vp.height.toRat ∧
        α * u.w.value.toRat + β * v.w.value.toRat = 1 ∧
        (unclippedDepth1 = false → 0 ≤ α * u.z.value.toRat + β * v.z.value.toRat ∧ α * u.z.value.toRat + β * v.z.value.toRat ≤ 1) ∧
        (∀ i < u.distances.length, 0 ≤ α * (u.distances.getD i (.exact 0)).value.toRat + β * (v.distances.getD i (.exact 0)).value.toRat)) →
      ((s1.covers pixel x y).holds = true ∧ (s2.covers pixel x y).holds = false) ∨
      ((s1.covers pixel x y).holds = false ∧ (s2.covers pixel x y).holds = true)) := by
  have hswap := triEdge_swap_toRat vp u v
  let sign1 : Number := .exact (if triDetVal vp u v a < 0 then -1 else 1)
  let sign2 : Number := .exact (if triDetVal vp v u b < 0 then -1 else 1)
  have hs_eq : sign2 = sign1 := by simp only [sign1, sign2, hwind]
  have hneg_a : ((triEdge vp v u).scale sign2).a.value.toRat = -((triEdge vp u v).scale sign1).a.value.toRat := by
    rw [hs_eq]
    have c1 := plane_scale_toRat (triEdge vp u v) sign1
    have c2 := plane_scale_toRat (triEdge vp v u) sign1
    rw [c1.1, c2.1, hswap.1]; grind
  have hneg_b : ((triEdge vp v u).scale sign2).b.value.toRat = -((triEdge vp u v).scale sign1).b.value.toRat := by
    rw [hs_eq]
    have c1 := plane_scale_toRat (triEdge vp u v) sign1
    have c2 := plane_scale_toRat (triEdge vp v u) sign1
    rw [c1.2.1, c2.2.1, hswap.2.1]; grind
  have hneg_c : ((triEdge vp v u).scale sign2).c.value.toRat = -((triEdge vp u v).scale sign1).c.value.toRat := by
    rw [hs_eq]
    have c1 := plane_scale_toRat (triEdge vp u v) sign1
    have c2 := plane_scale_toRat (triEdge vp v u) sign1
    rw [c1.2.2, c2.2.2, hswap.2.2]; grind
  constructor
  · intro pixel x y ⟨hc1, hc2⟩
    obtain ⟨t1, ht1, heq1⟩ := triangle_covers_eq u v a vp l1 unclippedDepth1 pixel x y
    obtain ⟨t2, ht2, heq2⟩ := triangle_covers_eq v u b vp l2 unclippedDepth2 pixel x y
    have : t1 = s1 := Option.some.inj (ht1.symm.trans hs1)
    have : t2 = s2 := Option.some.inj (ht2.symm.trans hs2)
    subst t1; subst t2
    rw [heq1] at hc1
    rw [heq2] at hc2
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hc1 hc2
    exact plane_isInside_disjoint l1 l2 x y hneg_a hneg_b hneg_c ⟨hc1.1.2.2.2, hc2.1.2.2.2⟩
  · intro pixel x y hvp_w hvp_h hx1 hx2 hy1 hy2 hprod hdv hud ⟨α, β, hα, hβ, hx, hy, hz, hdepth, hdist⟩
    subst hud
    have hdet1 : triDetVal vp u v a ≠ 0 := fun h0 => by rw [h0, Rat.zero_mul] at hprod; exact Rat.lt_irrefl hprod
    have hdet2 : triDetVal vp v u b ≠ 0 := fun h0 => by rw [h0, Rat.mul_zero] at hprod; exact Rat.lt_irrefl hprod
    have he1 := tri_covers_on_edge u v a vp l1 unclippedDepth1 pixel x y hvp_w hvp_h ⟨hx1, hx2, hy1, hy2⟩
      hdet1 α β hα hβ hx hy hz hdepth hdist s1 hs1
    have hdepth2 : unclippedDepth1 = false → 0 ≤ β * v.z.value.toRat + α * u.z.value.toRat ∧ β * v.z.value.toRat + α * u.z.value.toRat ≤ 1 := by
      intro hun; have := hdepth hun; grind
    have hdist2 : ∀ i < v.distances.length, 0 ≤ β * (v.distances.getD i (.exact 0)).value.toRat + α * (u.distances.getD i (.exact 0)).value.toRat := by
      intro i hi; rw [hdv] at hi; have := hdist i hi; grind
    have he2 := tri_covers_on_edge v u b vp l2 unclippedDepth1 pixel x y hvp_w hvp_h ⟨hx1, hx2, hy1, hy2⟩
      hdet2 β α hβ hα
      (by rw [Rat.add_comm]; exact hx) (by rw [Rat.add_comm]; exact hy) (by rw [Rat.add_comm]; exact hz)
      hdepth2 hdist2 s2 hs2
    have he0 : ((triEdge vp u v).at_ x y).value.toRat = 0 := by
      rw [triEdge_at_eq_clipDet vp u v u v x y (Rat.ne_of_gt hvp_w) (Rat.ne_of_gt hvp_h) α β hx hy hz,
        clipDet_self_left, clipDet_self_mid]
      grind
    have hnd_raw := triEdge_nondeg_of_det_ne hdet1 he0
    have hnd : ((triEdge vp u v).scale sign1).a.value.toRat ≠ 0 ∨ ((triEdge vp u v).scale sign1).b.value.toRat ≠ 0 := by
      have c1 := plane_scale_toRat (triEdge vp u v) sign1
      have hsign_ne : sign1.value.toRat ≠ 0 := by
        rw [sign_val_toRat (triDetVal vp u v a)]
        by_cases h : triDetVal vp u v a < 0 <;> simp [h] <;> decide
      rcases hnd_raw with ha | hb
      · exact .inl (by rw [c1.1]; exact fun hz => (Rat.mul_eq_zero.mp hz).elim ha hsign_ne)
      · exact .inr (by rw [c1.2.1]; exact fun hz => (Rat.mul_eq_zero.mp hz).elim hb hsign_ne)
    have hexcl := plane_isInside_exclusive l1 l2 x y hneg_a hneg_b hneg_c hnd
    rw [he1, he2, hexcl]
    cases (((triEdge vp u v).scale sign1).isInside l1 x y).holds <;> simp

end Shaders
