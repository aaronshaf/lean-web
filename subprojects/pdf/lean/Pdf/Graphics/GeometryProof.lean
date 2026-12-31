import Pdf.Graphics.Geometry

/-!
# Proofs for PDF Coordinates and Geometry (ISO 32000-2, Clause 8.3; spec 070 FR12, FR22)

Machine-checked algebraic and geometric invariants over `Pdf.Graphics.Geometry`:
- `Pdf.Matrix`: monoid laws for `concatenated`, elementary transform actions and
  composition formulas, determinant multiplicativity, full invertibility
  characterization for `inverse?` (two-sided inverse, uniqueness, involution,
  anti-homomorphism on composition), and `Place.matrix?` characterization.
- `Pdf.Rectangle`: ordering of `Place.rectangle?`, `width`/`height` non-negativity,
  point containment (`has`), distributive lattice laws for `intersection` and `join`,
  and exact bounding-box properties for `around` (ordering, containment, leastness,
  round-trip with `corners`, `append`/`join` homomorphism, and transformed-point bounds).
- `Pdf.quarterTurn` and `Pdf.Rectangle.quarterTurn`: cyclic group action of order 4,
  connection to `Matrix.rotation`, isometry, ordering preservation, width/height swap
  on odd quarter turns, containment equivariance, exact agreement with turning corners,
  and homomorphisms over `intersection` and `join`.
-/

namespace Pdf

open Raster (Point Transform)

/-! ## `Matrix`: Affine Transform Algebra (ISO 32000-2 Clause 8.3.3–8.3.4; spec 070 FR12, FR22) -/

namespace Matrix

/-- The linear-part determinant `ad - bc` used by `inverse?`. -/
def determinant (t : Transform) : Rat := t.a * t.d - t.b * t.c

/-- spec 070 FR12: zero translation is the identity transform. -/
theorem translation_zero : translation 0 0 = ({} : Transform) := rfl

/-- spec 070 FR12: unit scaling is the identity transform. -/
theorem scaling_one : scaling 1 1 = ({} : Transform) := rfl

/-- spec 070 FR12: zero-angle rotation `(cos = 1, sin = 0)` is the identity transform. -/
theorem rotation_zero : rotation 1 0 = ({} : Transform) := by
  simp [rotation]

/-- spec 070 FR12: zero skew is the identity transform. -/
theorem skew_zero : skew 0 0 = ({} : Transform) := rfl

/-- spec 070 FR12: the identity transform fixes every point. -/
theorem apply_identity (p : Point) : ({} : Transform).apply p = p := by
  cases p
  simp only [Transform.apply, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR12: translation shifts a point by `(tx, ty)`. -/
theorem apply_translation (tx ty : Rat) (p : Point) :
    (translation tx ty).apply p = ⟨p.x + tx, p.y + ty⟩ := by
  cases p
  simp only [translation, Transform.apply, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR12: scaling multiplies each coordinate independently. -/
theorem apply_scaling (sx sy : Rat) (p : Point) :
    (scaling sx sy).apply p = ⟨sx * p.x, sy * p.y⟩ := by
  cases p
  simp only [scaling, Transform.apply, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR12: rotation acts as the 2D counterclockwise rotation formula. -/
theorem apply_rotation (cosine sine : Rat) (p : Point) :
    (rotation cosine sine).apply p =
      ⟨cosine * p.x - sine * p.y, sine * p.x + cosine * p.y⟩ := by
  cases p
  simp only [rotation, Transform.apply, Point.mk.injEq]
  constructor <;> grind

/-- spec 070 FR12: skew shears the x and y axes by the given tangents. -/
theorem apply_skew (t₁ t₂ : Rat) (p : Point) :
    (skew t₁ t₂).apply p = ⟨p.x + t₂ * p.y, t₁ * p.x + p.y⟩ := by
  cases p
  simp only [skew, Transform.apply, Point.mk.injEq]
  constructor <;> grind

private theorem transform_ext {t u : Transform}
    (ha : t.a = u.a) (hb : t.b = u.b) (hc : t.c = u.c)
    (hd : t.d = u.d) (he : t.e = u.e) (hf : t.f = u.f) : t = u := by
  cases t; cases u; simp_all

/-- spec 070 FR12: the identity transform is a left unit for `concatenated`. -/
theorem concatenated_identity_left (t : Transform) : concatenated {} t = t := by
  apply transform_ext <;> simp only [concatenated, Transform.after] <;> grind

/-- spec 070 FR12: the identity transform is a right unit for `concatenated`. -/
theorem concatenated_identity_right (t : Transform) : concatenated t {} = t := by
  apply transform_ext <;> simp only [concatenated, Transform.after] <;> grind

/-- spec 070 FR12: matrix concatenation is associative. -/
theorem concatenated_assoc (a b c : Transform) :
    concatenated (concatenated a b) c = concatenated a (concatenated b c) := by
  apply transform_ext <;> simp only [concatenated, Transform.after] <;> grind

/-- spec 070 FR12: consecutive translations add their offsets. -/
theorem translation_concatenated (tx₁ ty₁ tx₂ ty₂ : Rat) :
    concatenated (translation tx₁ ty₁) (translation tx₂ ty₂) =
      translation (tx₁ + tx₂) (ty₁ + ty₂) := by
  apply transform_ext <;> simp [concatenated, Transform.after, translation] <;> grind

/-- spec 070 FR12: consecutive scalings multiply their factors. -/
theorem scaling_concatenated (sx₁ sy₁ sx₂ sy₂ : Rat) :
    concatenated (scaling sx₁ sy₁) (scaling sx₂ sy₂) =
      scaling (sx₁ * sx₂) (sy₁ * sy₂) := by
  apply transform_ext <;> simp [concatenated, Transform.after, scaling] <;> grind

/-- spec 070 FR12: consecutive rotations follow the angle-addition formulas. -/
theorem rotation_concatenated (c₁ s₁ c₂ s₂ : Rat) :
    concatenated (rotation c₁ s₁) (rotation c₂ s₂) =
      rotation (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) := by
  apply transform_ext <;> simp [concatenated, Transform.after, rotation] <;> grind

/-- spec 070 FR12: rotation scales squared Euclidean norm by `c² + s²`. -/
theorem rotation_norm_sq (cosine sine : Rat) (p : Point) :
    let q := (rotation cosine sine).apply p
    q.x * q.x + q.y * q.y = (cosine * cosine + sine * sine) * (p.x * p.x + p.y * p.y) := by
  dsimp only
  rw [apply_rotation]
  grind

/-- spec 070 FR12: a unit-circle rotation preserves squared Euclidean norm. -/
theorem rotation_isometry {cosine sine : Rat} (h : cosine * cosine + sine * sine = 1) (p : Point) :
    let q := (rotation cosine sine).apply p
    q.x * q.x + q.y * q.y = p.x * p.x + p.y * p.y := by
  dsimp only
  rw [rotation_norm_sq, h]
  grind

/-- spec 070 FR12: the identity transform has determinant `1`. -/
theorem determinant_identity : determinant {} = 1 := by
  simp only [determinant]; grind

/-- spec 070 FR12: every translation has determinant `1`. -/
theorem determinant_translation (tx ty : Rat) : determinant (translation tx ty) = 1 := by
  simp only [determinant, translation]; grind

/-- spec 070 FR12: scaling determinant is the product of the scale factors. -/
theorem determinant_scaling (sx sy : Rat) : determinant (scaling sx sy) = sx * sy := by
  simp only [determinant, scaling]; grind

/-- spec 070 FR12: rotation determinant is `c² + s²`. -/
theorem determinant_rotation (cosine sine : Rat) :
    determinant (rotation cosine sine) = cosine * cosine + sine * sine := by
  simp only [determinant, rotation]; grind

/-- spec 070 FR12: skew determinant is `1 - t₁ * t₂`. -/
theorem determinant_skew (t₁ t₂ : Rat) :
    determinant (skew t₁ t₂) = 1 - t₁ * t₂ := by
  simp only [determinant, skew]; grind

/-- spec 070 FR12: determinant is multiplicative over `concatenated`. -/
theorem determinant_concatenated (added before : Transform) :
    determinant (concatenated added before) = determinant added * determinant before := by
  simp only [determinant, concatenated, Transform.after]
  grind

/-- spec 070 FR12: `inverse?` returns `none` iff the determinant is zero. -/
theorem inverse?_eq_none_iff (t : Transform) : inverse? t = none ↔ determinant t = 0 := by
  unfold inverse? determinant
  by_cases h : t.a * t.d - t.b * t.c = 0 <;> simp [h]

/-- spec 070 FR12: `inverse?` succeeds iff the determinant is nonzero. -/
theorem inverse?_isSome_iff (t : Transform) : (inverse? t).isSome ↔ determinant t ≠ 0 := by
  unfold inverse? determinant
  by_cases h : t.a * t.d - t.b * t.c = 0 <;> simp [h]

/-- spec 070 FR12: the inverse transform has reciprocal determinant (`det(back) * det(t) = 1`). -/
theorem determinant_inverse_mul {t back : Transform} (h : inverse? t = some back) :
    determinant back * determinant t = 1 := by
  unfold inverse? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hd
    cases h
    simp only [determinant]
    grind

/-- spec 070 FR12: `inverse?` produces a left inverse in the transform monoid. -/
theorem concatenated_inverse_left {t back : Transform} (h : inverse? t = some back) :
    concatenated t back = {} := by
  unfold inverse? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hd
    cases h
    apply transform_ext <;> simp only [concatenated, Transform.after] <;> grind

/-- spec 070 FR12: `inverse?` produces a right inverse in the transform monoid. -/
theorem concatenated_inverse_right {t back : Transform} (h : inverse? t = some back) :
    concatenated back t = {} := by
  unfold inverse? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hd
    cases h
    apply transform_ext <;> simp only [concatenated, Transform.after] <;> grind

/-- spec 070 FR12: applying `t` after its inverse recovers the original point. -/
theorem apply_inverse_right {t back : Transform} (h : inverse? t = some back) (p : Point) :
    t.apply (back.apply p) = p := by
  rw [← apply_concatenated, concatenated_inverse_right h, apply_identity]

/-- spec 070 FR12: any transform `u` satisfying `concatenated u t = {}` equals `back`. -/
theorem inverse?_unique_left {t back u : Transform}
    (h : inverse? t = some back) (hu : concatenated u t = {}) : u = back := by
  calc
    u = concatenated u {} := (concatenated_identity_right u).symm
    _ = concatenated u (concatenated t back) := by rw [concatenated_inverse_left h]
    _ = concatenated (concatenated u t) back := (concatenated_assoc u t back).symm
    _ = concatenated {} back := by rw [hu]
    _ = back := concatenated_identity_left back

/-- spec 070 FR12: any transform `u` satisfying `concatenated t u = {}` equals `back`. -/
theorem inverse?_unique_right {t back u : Transform}
    (h : inverse? t = some back) (hu : concatenated t u = {}) : u = back := by
  calc
    u = concatenated {} u := (concatenated_identity_left u).symm
    _ = concatenated (concatenated back t) u := by rw [concatenated_inverse_right h]
    _ = concatenated back (concatenated t u) := concatenated_assoc back t u
    _ = concatenated back {} := by rw [hu]
    _ = back := concatenated_identity_right back

/-- spec 070 FR12: `inverse?` is an involution on invertible transforms. -/
theorem inverse?_involution {t back : Transform} (h : inverse? t = some back) :
    inverse? back = some t := by
  have hdet : determinant back ≠ 0 := by
    intro hzero
    have hmul := determinant_inverse_mul h
    rw [hzero] at hmul
    grind
  have ⟨t', ht'⟩ := Option.isSome_iff_exists.mp ((inverse?_isSome_iff back).mpr hdet)
  have heq : t = t' := inverse?_unique_right ht' (concatenated_inverse_right h)
  rw [← heq] at ht'
  exact ht'

/-- spec 070 FR12: the identity transform is its own inverse. -/
theorem inverse?_identity : inverse? {} = some {} := by
  unfold inverse?
  dsimp only
  split
  · grind
  · exact congrArg some (by apply transform_ext <;> grind)

/-- spec 070 FR12: the inverse of a translation negates both offsets. -/
theorem inverse?_translation (tx ty : Rat) :
    inverse? (translation tx ty) = some (translation (-tx) (-ty)) := by
  unfold inverse?
  dsimp only [translation]
  split
  · grind
  · exact congrArg some (by apply transform_ext <;> grind)

/-- spec 070 FR12: the inverse of a nondegenerate scaling reciprocates both factors. -/
theorem inverse?_scaling {sx sy : Rat} (hsx : sx ≠ 0) (hsy : sy ≠ 0) :
    inverse? (scaling sx sy) = some (scaling sx⁻¹ sy⁻¹) := by
  unfold inverse?
  dsimp only [scaling]
  split
  · grind
  · exact congrArg some (by apply transform_ext <;> grind)

/-- spec 070 FR12: the inverse of a unit-circle rotation negates its sine. -/
theorem inverse?_rotation {cosine sine : Rat} (h : cosine * cosine + sine * sine = 1) :
    inverse? (rotation cosine sine) = some (rotation cosine (-sine)) := by
  unfold inverse?
  dsimp only [rotation]
  split
  · grind
  · exact congrArg some (by apply transform_ext <;> grind)

/-- spec 070 FR12: the inverse of a concatenation reverses the order of inverses. -/
theorem inverse?_concatenated {a b ia ib : Transform}
    (ha : inverse? a = some ia) (hb : inverse? b = some ib) :
    inverse? (concatenated a b) = some (concatenated ib ia) := by
  have hda : determinant a ≠ 0 := (inverse?_isSome_iff a).mp (by simp [ha])
  have hdb : determinant b ≠ 0 := (inverse?_isSome_iff b).mp (by simp [hb])
  have hdet : determinant (concatenated a b) ≠ 0 := by
    rw [determinant_concatenated]
    intro hzero
    exact hda (by
      have := congrArg (· * (determinant b)⁻¹) hzero
      grind)
  have ⟨inv, hinv⟩ := Option.isSome_iff_exists.mp ((inverse?_isSome_iff _).mpr hdet)
  have hprod : concatenated (concatenated a b) (concatenated ib ia) = {} := by
    calc
      concatenated (concatenated a b) (concatenated ib ia)
          = concatenated a (concatenated b (concatenated ib ia)) := concatenated_assoc a b _
      _ = concatenated a (concatenated (concatenated b ib) ia) := by
          rw [concatenated_assoc b ib ia]
      _ = concatenated a (concatenated {} ia) := by rw [concatenated_inverse_left hb]
      _ = concatenated a ia := by rw [concatenated_identity_left]
      _ = {} := concatenated_inverse_left ha
  have heq : concatenated ib ia = inv := inverse?_unique_right hinv hprod
  rw [← heq] at hinv
  exact hinv

end Matrix

/-- spec 070 FR12, FR22: `Place.matrix?` succeeds iff `Function.numbers?` yields six rationals. -/
theorem Place.matrix?_some_iff (place : Place) (object : Object) (t : Transform) :
    Place.matrix? place object = some t ↔
      Function.numbers? place object = some [t.a, t.b, t.c, t.d, t.e, t.f] := by
  unfold Place.matrix?
  cases Function.numbers? place object with
  | none => simp
  | some xs =>
    cases xs with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs =>
        cases xs with
        | nil => simp
        | cons c xs =>
          cases xs with
          | nil => simp
          | cons d xs =>
            cases xs with
            | nil => simp
            | cons e xs =>
              cases xs with
              | nil => simp
              | cons f xs =>
                cases xs with
                | nil =>
                  cases t
                  simp
                | cons g xs => simp

/-! ## `Rectangle`: Ordering, Containment, Lattice, and Bounding Box (ISO 32000-2 §7.9.5, §8.3; spec 070 FR22) -/

/-- spec 070 FR22: `Place.rectangle?` always normalizes its corners so `left ≤ right ∧ bottom ≤ top`. -/
theorem Place.rectangle?_ordered {place : Place} {object : Object} {r : Rectangle}
    (h : place.rectangle? object = some r) : r.left ≤ r.right ∧ r.bottom ≤ r.top := by
  unfold Place.rectangle? at h
  cases hobj : place.follow object with
  | array items =>
    rw [hobj] at h
    dsimp only at h
    cases hmap : items.mapM (fun item => (place.follow item).number?) with
    | none => simp [hmap] at h
    | some nums =>
      rw [hmap] at h
      cases nums with
      | nil => simp at h
      | cons a nums =>
        cases nums with
        | nil => simp at h
        | cons b nums =>
          cases nums with
          | nil => simp at h
          | cons c nums =>
            cases nums with
            | nil => simp at h
            | cons d nums =>
              cases nums with
              | nil =>
                simp only [bind, Option.bind, Option.some.injEq] at h
                subst h
                constructor <;> grind
              | cons e nums => simp at h
  | _ => simp [hobj] at h

namespace Rectangle

private theorem rect_ext {r s : Rectangle}
    (hl : r.left = s.left) (hb : r.bottom = s.bottom)
    (hr : r.right = s.right) (ht : r.top = s.top) : r = s := by
  cases r; cases s; simp_all

/-- spec 070 FR22: an ordered rectangle has non-negative width. -/
theorem width_nonneg {r : Rectangle} (h : r.left ≤ r.right) : 0 ≤ r.width := by
  unfold width; grind

/-- spec 070 FR22: an ordered rectangle has non-negative height. -/
theorem height_nonneg {r : Rectangle} (h : r.bottom ≤ r.top) : 0 ≤ r.height := by
  unfold height; grind

/-- spec 070 FR22: zero width characterizes equal left and right edges. -/
theorem width_eq_zero_iff (r : Rectangle) : r.width = 0 ↔ r.left = r.right := by
  unfold width; grind

/-- spec 070 FR22: zero height characterizes equal bottom and top edges. -/
theorem height_eq_zero_iff (r : Rectangle) : r.height = 0 ↔ r.bottom = r.top := by
  unfold height; grind

/-- spec 070 FR22: propositional characterization of `Rectangle.has`. -/
theorem has_iff (r : Rectangle) (p : Point) :
    r.has p = true ↔ r.left ≤ p.x ∧ p.x ≤ r.right ∧ r.bottom ≤ p.y ∧ p.y ≤ r.top := by
  simp only [has, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- spec 070 FR22: any rectangle containing a point is ordered. -/
theorem has_implies_ordered {r : Rectangle} {p : Point} (h : r.has p = true) :
    r.left ≤ r.right ∧ r.bottom ≤ r.top := by
  rw [has_iff] at h
  constructor <;> grind

/-- spec 070 FR22: `Rectangle.has` is monotone with respect to rectangle inclusion. -/
theorem has_mono {r s : Rectangle}
    (hl : s.left ≤ r.left) (hb : s.bottom ≤ r.bottom)
    (hr : r.right ≤ s.right) (ht : r.top ≤ s.top)
    {p : Point} (hp : r.has p = true) : s.has p = true := by
  rw [has_iff] at hp ⊢
  grind

/-- spec 070 FR22: an ordered rectangle contains all four of its corners. -/
theorem has_corners {r : Rectangle} (h : r.left ≤ r.right ∧ r.bottom ≤ r.top) :
    ∀ p ∈ r.corners, r.has p = true := by
  intro p hp
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rw [has_iff] <;> grind

/-- spec 070 FR22: every rectangle has exactly four corners. -/
theorem corners_length (r : Rectangle) : r.corners.length = 4 := rfl

/-- spec 070 FR22: `Rectangle.path` emits a single contour with three line segments. -/
theorem path_structure (r : Rectangle) (t : Transform) :
    (r.path t).length = 1 ∧ (r.path t).map (fun c => c.segments.length) = [3] := by
  simp [path, corners]

/-- spec 070 FR22: `intersection` is commutative. -/
theorem intersection_comm (r s : Rectangle) : r.intersection s = s.intersection r := by
  apply rect_ext <;> simp only [intersection] <;> grind

/-- spec 070 FR22: `intersection` is associative. -/
theorem intersection_assoc (r s t : Rectangle) :
    (r.intersection s).intersection t = r.intersection (s.intersection t) := by
  apply rect_ext <;> simp only [intersection] <;> grind

/-- spec 070 FR22: `intersection` is idempotent. -/
theorem intersection_idem (r : Rectangle) : r.intersection r = r := by
  apply rect_ext <;> simp only [intersection] <;> grind

/-- spec 070 FR22: a point lies in `r.intersection s` iff it lies in both `r` and `s`. -/
theorem has_intersection (r s : Rectangle) (p : Point) :
    (r.intersection s).has p = (r.has p && s.has p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, has_iff, intersection]
  grind

/-- spec 070 FR22: intersection cannot widen a rectangle beyond its left operand. -/
theorem intersection_width_le_left (r s : Rectangle) : (r.intersection s).width ≤ r.width := by
  simp only [width, intersection]; grind

/-- spec 070 FR22: intersection cannot widen a rectangle beyond its right operand. -/
theorem intersection_width_le_right (r s : Rectangle) : (r.intersection s).width ≤ s.width := by
  rw [intersection_comm]; exact intersection_width_le_left s r

/-- spec 070 FR22: intersection cannot heighten a rectangle beyond its left operand. -/
theorem intersection_height_le_left (r s : Rectangle) : (r.intersection s).height ≤ r.height := by
  simp only [height, intersection]; grind

/-- spec 070 FR22: intersection cannot heighten a rectangle beyond its right operand. -/
theorem intersection_height_le_right (r s : Rectangle) : (r.intersection s).height ≤ s.height := by
  rw [intersection_comm]; exact intersection_height_le_left s r

/-- spec 070 FR22: `join` is commutative. -/
theorem join_comm (r s : Rectangle) : r.join s = s.join r := by
  apply rect_ext <;> simp only [join] <;> grind

/-- spec 070 FR22: `join` is associative. -/
theorem join_assoc (r s t : Rectangle) : (r.join s).join t = r.join (s.join t) := by
  apply rect_ext <;> simp only [join] <;> grind

/-- spec 070 FR22: `join` is idempotent. -/
theorem join_idem (r : Rectangle) : r.join r = r := by
  apply rect_ext <;> simp only [join] <;> grind

/-- spec 070 FR22: joining with an ordered left rectangle yields an ordered rectangle. -/
theorem join_ordered_left {r s : Rectangle} (h : r.left ≤ r.right ∧ r.bottom ≤ r.top) :
    (r.join s).left ≤ (r.join s).right ∧ (r.join s).bottom ≤ (r.join s).top := by
  simp only [join]; constructor <;> grind

/-- spec 070 FR22: joining with an ordered right rectangle yields an ordered rectangle. -/
theorem join_ordered_right {r s : Rectangle} (h : s.left ≤ s.right ∧ s.bottom ≤ s.top) :
    (r.join s).left ≤ (r.join s).right ∧ (r.join s).bottom ≤ (r.join s).top := by
  rw [join_comm]; exact join_ordered_left h

/-- spec 070 FR22: every point of `r` lies in `r.join s`. -/
theorem has_join_left {r s : Rectangle} {p : Point} (h : r.has p = true) :
    (r.join s).has p = true := by
  apply has_mono (r := r) (s := r.join s) _ _ _ _ h <;>
    simp only [join] <;> grind

/-- spec 070 FR22: every point of `s` lies in `r.join s`. -/
theorem has_join_right {r s : Rectangle} {p : Point} (h : s.has p = true) :
    (r.join s).has p = true := by
  rw [join_comm]; exact has_join_left h

/-- spec 070 FR22: `r.join s` is the least axis-aligned rectangle containing both `r` and `s`. -/
theorem join_is_least (r s u : Rectangle) :
    (u.left ≤ (r.join s).left ∧ (r.join s).right ≤ u.right ∧
     u.bottom ≤ (r.join s).bottom ∧ (r.join s).top ≤ u.top) ↔
    ((u.left ≤ r.left ∧ r.right ≤ u.right ∧ u.bottom ≤ r.bottom ∧ r.top ≤ u.top) ∧
     (u.left ≤ s.left ∧ s.right ≤ u.right ∧ u.bottom ≤ s.bottom ∧ s.top ≤ u.top)) := by
  simp only [join]
  grind

/-- spec 070 FR22: lattice absorption (`r ∩ (r ∪ s) = r`). -/
theorem intersection_join_self (r s : Rectangle) : r.intersection (r.join s) = r := by
  apply rect_ext <;> simp only [intersection, join] <;> grind

/-- spec 070 FR22: lattice absorption (`r ∪ (r ∩ s) = r`). -/
theorem join_intersection_self (r s : Rectangle) : r.join (r.intersection s) = r := by
  apply rect_ext <;> simp only [intersection, join] <;> grind

/-- spec 070 FR22: `intersection` distributes over `join`. -/
theorem intersection_join_distrib (r s t : Rectangle) :
    r.intersection (s.join t) = (r.intersection s).join (r.intersection t) := by
  apply rect_ext <;> simp only [intersection, join] <;> grind

/-- spec 070 FR22: `join` distributes over `intersection`. -/
theorem join_intersection_distrib (r s t : Rectangle) :
    r.join (s.intersection t) = (r.join s).intersection (r.join t) := by
  apply rect_ext <;> simp only [intersection, join] <;> grind

/-- spec 070 FR22: `join` cannot shrink width relative to either operand. -/
theorem width_le_join_left (r s : Rectangle) : r.width ≤ (r.join s).width := by
  simp only [width, join]; grind

/-- spec 070 FR22: `join` cannot shrink width relative to its right operand. -/
theorem width_le_join_right (r s : Rectangle) : s.width ≤ (r.join s).width := by
  rw [join_comm]; exact width_le_join_left s r

/-- spec 070 FR22: `join` cannot shrink height relative to either operand. -/
theorem height_le_join_left (r s : Rectangle) : r.height ≤ (r.join s).height := by
  simp only [height, join]; grind

/-- spec 070 FR22: `join` cannot shrink height relative to its right operand. -/
theorem height_le_join_right (r s : Rectangle) : s.height ≤ (r.join s).height := by
  rw [join_comm]; exact height_le_join_left s r

private def foldStep (r : Rectangle) (q : Point) : Rectangle :=
  ⟨min r.left q.x, min r.bottom q.y, max r.right q.x, max r.top q.y⟩

private theorem foldStep_eq_join (r : Rectangle) (q : Point) :
    foldStep r q = r.join ⟨q.x, q.y, q.x, q.y⟩ := rfl

private theorem foldl_foldStep_join (ps : List Point) (r : Rectangle) :
    ps.foldl foldStep r =
      match ps with
      | [] => r
      | p :: rest => r.join (rest.foldl foldStep ⟨p.x, p.y, p.x, p.y⟩) := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    induction rest generalizing r p with
    | nil =>
      simp only [List.foldl, foldStep_eq_join]
    | cons q rest ih =>
      simp only [List.foldl]
      have h1 := ih (foldStep r p) q
      have h2 := ih ⟨p.x, p.y, p.x, p.y⟩ q
      simp only [List.foldl] at h1 h2
      rw [h1, h2, foldStep_eq_join, join_assoc]

/-- spec 070 FR22: no points have no bounding rectangle. -/
theorem around_nil : around [] = none := rfl

/-- spec 070 FR22: the bounding rectangle of a single point is that degenerate rectangle. -/
theorem around_singleton (p : Point) : around [p] = some ⟨p.x, p.y, p.x, p.y⟩ := rfl

/-- spec 070 FR22: `around` returns `some` iff the point list is non-empty. -/
theorem around_isSome_iff (ps : List Point) : (around ps).isSome ↔ ps ≠ [] := by
  cases ps <;> simp [around]

private theorem foldl_ordered (ps : List Point) {r : Rectangle}
    (h : r.left ≤ r.right ∧ r.bottom ≤ r.top) :
    (ps.foldl foldStep r).left ≤ (ps.foldl foldStep r).right ∧
    (ps.foldl foldStep r).bottom ≤ (ps.foldl foldStep r).top := by
  induction ps generalizing r with
  | nil => exact h
  | cons q rest ih =>
    apply ih
    rw [foldStep_eq_join]
    exact join_ordered_left h

/-- spec 070 FR22: any rectangle produced by `around` is ordered. -/
theorem around_ordered {ps : List Point} {r : Rectangle} (h : around ps = some r) :
    r.left ≤ r.right ∧ r.bottom ≤ r.top := by
  cases ps with
  | nil => simp [around] at h
  | cons p rest =>
    simp only [around, Option.some.injEq] at h
    subst h
    exact foldl_ordered rest ⟨by grind, by grind⟩

/-- spec 070 FR22: any bounding rectangle from `around` has non-negative width. -/
theorem around_width_nonneg {ps : List Point} {r : Rectangle} (h : around ps = some r) :
    0 ≤ r.width :=
  width_nonneg (around_ordered h).1

/-- spec 070 FR22: any bounding rectangle from `around` has non-negative height. -/
theorem around_height_nonneg {ps : List Point} {r : Rectangle} (h : around ps = some r) :
    0 ≤ r.height :=
  height_nonneg (around_ordered h).2

private theorem foldl_monotone (ps : List Point) (r : Rectangle) :
    (ps.foldl foldStep r).left ≤ r.left ∧ r.right ≤ (ps.foldl foldStep r).right ∧
    (ps.foldl foldStep r).bottom ≤ r.bottom ∧ r.top ≤ (ps.foldl foldStep r).top := by
  induction ps generalizing r with
  | nil => grind
  | cons q rest ih =>
    have hrest := ih (foldStep r q)
    simp only [List.foldl]
    have hstep : (foldStep r q).left ≤ r.left ∧ r.right ≤ (foldStep r q).right ∧
        (foldStep r q).bottom ≤ r.bottom ∧ r.top ≤ (foldStep r q).top := by
      simp only [foldStep]; grind
    grind

private theorem foldl_has (ps : List Point) (r : Rectangle) :
    ∀ p ∈ ps, (ps.foldl foldStep r).has p = true := by
  induction ps generalizing r with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    intro p hp
    simp only [List.foldl]
    rcases List.mem_cons.mp hp with hp_eq | hp'
    · subst p
      have hq : (foldStep r q).has q = true := by
        rw [has_iff]; simp only [foldStep]; grind
      have hm := foldl_monotone rest (foldStep r q)
      exact has_mono hm.1 hm.2.2.1 hm.2.1 hm.2.2.2 hq
    · exact ih (foldStep r q) p hp'

/-- spec 070 FR22: every point in the input lies inside its `around` bounding box. -/
theorem around_has {ps : List Point} {r : Rectangle} (h : around ps = some r) :
    ∀ p ∈ ps, r.has p = true := by
  cases ps with
  | nil => simp [around] at h
  | cons p₀ rest =>
    simp only [around, Option.some.injEq] at h
    subst h
    intro p hp
    rcases List.mem_cons.mp hp with hp_eq | hp'
    · subst p
      have hp0 : (⟨p₀.x, p₀.y, p₀.x, p₀.y⟩ : Rectangle).has p₀ = true := by
        rw [has_iff]; grind
      have hm := foldl_monotone rest ⟨p₀.x, p₀.y, p₀.x, p₀.y⟩
      exact has_mono hm.1 hm.2.2.1 hm.2.1 hm.2.2.2 hp0
    · exact foldl_has rest ⟨p₀.x, p₀.y, p₀.x, p₀.y⟩ p hp'

private theorem foldl_least (ps : List Point) (r u : Rectangle)
    (hr : u.left ≤ r.left ∧ r.right ≤ u.right ∧ u.bottom ≤ r.bottom ∧ r.top ≤ u.top)
    (hps : ∀ p ∈ ps, u.has p = true) :
    u.left ≤ (ps.foldl foldStep r).left ∧ (ps.foldl foldStep r).right ≤ u.right ∧
    u.bottom ≤ (ps.foldl foldStep r).bottom ∧ (ps.foldl foldStep r).top ≤ u.top := by
  induction ps generalizing r with
  | nil => exact hr
  | cons q rest ih =>
    apply ih
    · have hq := (has_iff u q).mp (hps q List.mem_cons_self)
      simp only [foldStep]; grind
    · intro p hp; exact hps p (List.mem_cons_of_mem q hp)

/-- spec 070 FR14, FR22: the rectangle around some points lies in every rectangle that has them all. -/
theorem around_least {ps : List Point} {r u : Rectangle}
    (h : around ps = some r) (hu : ∀ p ∈ ps, u.has p = true) :
    u.left ≤ r.left ∧ r.right ≤ u.right ∧ u.bottom ≤ r.bottom ∧ r.top ≤ u.top := by
  cases ps with
  | nil => simp [around] at h
  | cons p₀ rest =>
    simp only [around, Option.some.injEq] at h
    subst h
    have hp0 := (has_iff u p₀).mp (hu p₀ List.mem_cons_self)
    exact foldl_least rest ⟨p₀.x, p₀.y, p₀.x, p₀.y⟩ u (by grind)
      (fun p hp => hu p (List.mem_cons_of_mem p₀ hp))

/-- spec 070 FR22: `around` recovers any ordered rectangle from its four corners. -/
theorem around_corners {r : Rectangle} (h : r.left ≤ r.right ∧ r.bottom ≤ r.top) :
    around r.corners = some r := by
  apply congrArg some
  apply rect_ext <;> simp only [List.foldl] <;> grind

/-- spec 070 FR22: `around` maps list concatenation to rectangle `join`. -/
theorem around_append_join {ps qs : List Point} {r s : Rectangle}
    (hp : around ps = some r) (hq : around qs = some s) :
    around (ps ++ qs) = some (r.join s) := by
  cases ps with
  | nil => simp [around] at hp
  | cons p₀ rest₁ =>
    cases qs with
    | nil => simp [around] at hq
    | cons q₀ rest₂ =>
      simp only [around, Option.some.injEq] at hp hq
      subst hp hq
      simp only [List.cons_append, around, Option.some.injEq]
      change (rest₁ ++ (q₀ :: rest₂)).foldl foldStep ⟨p₀.x, p₀.y, p₀.x, p₀.y⟩ = _
      rw [List.foldl_append, foldl_foldStep_join]
      rfl

/-- spec 070 FR12, FR22: the bounding box of transformed points contains every transformed point. -/
theorem around_transformed_has {ps : List Point} {r : Rectangle} (t : Transform)
    (h : around (ps.map t.apply) = some r) :
    ∀ p ∈ ps, r.has (t.apply p) = true := by
  intro p hp
  exact around_has h (t.apply p) (List.mem_map_of_mem hp)

end Rectangle

/-! ## `quarterTurn`: Cyclic Group Action of Order 4 (ISO 32000-2 §7.7.3.3, §8.3; spec 070 FR14, FR22) -/

/-- spec 070 FR14, FR22: zero quarter turns fix every point. -/
theorem quarterTurn_zero (p : Point) : quarterTurn 0 p = p := rfl

/-- spec 070 FR14, FR22: `quarterTurn` depends only on the turn count modulo 4. -/
theorem quarterTurn_mod (n : Nat) (p : Point) : quarterTurn (n % 4) p = quarterTurn n p := by
  simp only [quarterTurn, Nat.mod_mod]

/-- spec 070 FR14, FR22: four quarter turns fix every point. -/
theorem quarterTurn_four (p : Point) : quarterTurn 4 p = p := rfl

/-- spec 070 FR14, FR22: `quarterTurn` is periodic with period 4. -/
theorem quarterTurn_add_four (n : Nat) (p : Point) :
    quarterTurn (n + 4) p = quarterTurn n p := by
  simp only [quarterTurn, Nat.add_mod_right]

/-- spec 070 FR14, FR22: `quarterTurn` defines an additive group action on `Point`. -/
theorem quarterTurn_add (a b : Nat) (p : Point) :
    quarterTurn (a + b) p = quarterTurn a (quarterTurn b p) := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [← quarterTurn_mod (a + b), ← quarterTurn_mod a, ← quarterTurn_mod b]
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega
  rw [hab]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [ha, hb, quarterTurn]

/-- spec 070 FR14, FR22: quarter turns commute. -/
theorem quarterTurn_comm (a b : Nat) (p : Point) :
    quarterTurn a (quarterTurn b p) = quarterTurn b (quarterTurn a p) := by
  rw [← quarterTurn_add, Nat.add_comm, quarterTurn_add]

/-- spec 070 FR14, FR22: `4 - q % 4` undoes any quarter-turn count `q` on a point. -/
theorem quarterTurn_inverse (q : Nat) (p : Point) :
    quarterTurn (4 - q % 4) (quarterTurn q p) = p := by
  rw [← quarterTurn_add]
  have h : (4 - q % 4 + q) % 4 = 0 := by omega
  rw [← quarterTurn_mod, h]
  rfl

/-- spec 070 FR12, FR14: clockwise quarter turns agree with `Matrix.rotation` at `0, -90°, 180°, 90°`. -/
theorem quarterTurn_eq_rotation (q : Nat) (p : Point) :
    quarterTurn q p =
      match q % 4 with
      | 0 => (Matrix.rotation 1 0).apply p
      | 1 => (Matrix.rotation 0 (-1)).apply p
      | 2 => (Matrix.rotation (-1) 0).apply p
      | _ => (Matrix.rotation 0 1).apply p := by
  cases p
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    simp only [quarterTurn, h, Matrix.apply_rotation, Point.mk.injEq] <;>
    constructor <;> grind

/-- spec 070 FR14, FR22: every quarter turn preserves squared Euclidean norm. -/
theorem quarterTurn_norm_sq (q : Nat) (p : Point) :
    (quarterTurn q p).x * (quarterTurn q p).x + (quarterTurn q p).y * (quarterTurn q p).y =
      p.x * p.x + p.y * p.y := by
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp only [quarterTurn, h] <;> grind

namespace Rectangle

/-- spec 070 FR14, FR22: zero quarter turns fix every rectangle. -/
theorem quarterTurn_zero (r : Rectangle) : r.quarterTurn 0 = r := rfl

/-- spec 070 FR14, FR22: `Rectangle.quarterTurn` depends only on the turn count modulo 4. -/
theorem quarterTurn_mod (n : Nat) (r : Rectangle) :
    r.quarterTurn (n % 4) = r.quarterTurn n := by
  simp only [quarterTurn, Nat.mod_mod]

/-- spec 070 FR14, FR22: four quarter turns fix every rectangle. -/
theorem quarterTurn_four (r : Rectangle) : r.quarterTurn 4 = r := rfl

/-- spec 070 FR14, FR22: `Rectangle.quarterTurn` is periodic with period 4. -/
theorem quarterTurn_add_four (n : Nat) (r : Rectangle) :
    r.quarterTurn (n + 4) = r.quarterTurn n := by
  simp only [quarterTurn, Nat.add_mod_right]

/-- spec 070 FR14, FR22: `Rectangle.quarterTurn` defines an additive group action on `Rectangle`. -/
theorem quarterTurn_add (a b : Nat) (r : Rectangle) :
    r.quarterTurn (a + b) = (r.quarterTurn b).quarterTurn a := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [← quarterTurn_mod (a + b), ← quarterTurn_mod a, ← quarterTurn_mod b]
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega
  rw [hab]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [ha, hb, quarterTurn]

/-- spec 070 FR14, FR22: `4 - q % 4` undoes any quarter-turn count `q` on a rectangle. -/
theorem quarterTurn_inverse (q : Nat) (r : Rectangle) :
    (r.quarterTurn q).quarterTurn (4 - q % 4) = r := by
  rw [← quarterTurn_add]
  have h : (4 - q % 4 + q) % 4 = 0 := by omega
  rw [← quarterTurn_mod, h]
  rfl

/-- spec 070 FR14, FR22: turning an ordered rectangle preserves ordering. -/
theorem quarterTurn_ordered {q : Nat} {r : Rectangle}
    (h : r.left ≤ r.right ∧ r.bottom ≤ r.top) :
    (r.quarterTurn q).left ≤ (r.quarterTurn q).right ∧
    (r.quarterTurn q).bottom ≤ (r.quarterTurn q).top := by
  have hq : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;>
    simp only [quarterTurn, hq] <;> constructor <;> grind

/-- spec 070 FR14, FR22: even quarter turns preserve rectangle width. -/
theorem quarterTurn_width_even {q : Nat} (hq : q % 2 = 0) (r : Rectangle) :
    (r.quarterTurn q).width = r.width := by
  have h : q % 4 = 0 ∨ q % 4 = 2 := by omega
  rcases h with h | h <;> simp only [quarterTurn, width, h] <;> grind

/-- spec 070 FR14, FR22: even quarter turns preserve rectangle height. -/
theorem quarterTurn_height_even {q : Nat} (hq : q % 2 = 0) (r : Rectangle) :
    (r.quarterTurn q).height = r.height := by
  have h : q % 4 = 0 ∨ q % 4 = 2 := by omega
  rcases h with h | h <;> simp only [quarterTurn, height, h] <;> grind

/-- spec 070 FR14, FR22: odd quarter turns swap rectangle width to the original height. -/
theorem quarterTurn_width_odd {q : Nat} (hq : q % 2 = 1) (r : Rectangle) :
    (r.quarterTurn q).width = r.height := by
  have h : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h with h | h <;> simp only [quarterTurn, width, height, h] <;> grind

/-- spec 070 FR14, FR22: odd quarter turns swap rectangle height to the original width. -/
theorem quarterTurn_height_odd {q : Nat} (hq : q % 2 = 1) (r : Rectangle) :
    (r.quarterTurn q).height = r.width := by
  have h : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h with h | h <;> simp only [quarterTurn, width, height, h] <;> grind

/-- spec 070 FR14, FR22: point containment is equivariant under quarter turns. -/
theorem quarterTurn_has (q : Nat) (r : Rectangle) (p : Point) :
    (r.quarterTurn q).has (Pdf.quarterTurn q p) = r.has p := by
  apply Bool.eq_iff_iff.mpr
  have hq : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;>
    simp only [quarterTurn, Pdf.quarterTurn, has_iff, hq] <;> grind

/-- spec 070 FR14, FR22: turning an ordered rectangle agrees with the bounding box of its turned corners. -/
theorem quarterTurn_around_corners {q : Nat} {r : Rectangle}
    (h : r.left ≤ r.right ∧ r.bottom ≤ r.top) :
    around (r.corners.map (Pdf.quarterTurn q)) = some (r.quarterTurn q) := by
  apply congrArg some
  have hq : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;>
    (apply rect_ext <;>
      simp only [List.map_cons, List.map_nil, List.foldl,
        quarterTurn, Pdf.quarterTurn, hq] <;> grind)

/-- spec 070 FR14, FR22: `quarterTurn` commutes with `intersection`. -/
theorem quarterTurn_intersection (q : Nat) (r s : Rectangle) :
    (r.intersection s).quarterTurn q = (r.quarterTurn q).intersection (s.quarterTurn q) := by
  have hq : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;>
    (apply rect_ext <;> simp only [quarterTurn, intersection, hq] <;> grind)

/-- spec 070 FR14, FR22: `quarterTurn` commutes with `join`. -/
theorem quarterTurn_join (q : Nat) (r s : Rectangle) :
    (r.join s).quarterTurn q = (r.quarterTurn q).join (s.quarterTurn q) := by
  have hq : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;>
    (apply rect_ext <;> simp only [quarterTurn, join, hq] <;> grind)

end Rectangle

end Pdf
