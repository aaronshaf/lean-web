/-!
# Exact integrals of functions made of straight lines

The area of a region is an integral of the lengths of its slices, and for a region with straight edges that length is a
function made of straight lines. The integral of such a function is exact: over each piece it is the width times the
value in the middle.

`riemann` says what the number means without speaking of integrals: it is the limit of the mean of the function's
values at equally spaced points, with a bound on the difference for every number of points.
-/

namespace Raster

/-- `f 0 + f 1 + … + f (n - 1)` -/
def sum (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sum n f + f n

/-- The integral of `f` from `s` to `t`, for a function that is a straight line between neighbours among `cuts`, which
are in ascending order. -/
def integral (f : Rat → Rat) : List Rat → Rat → Rat → Rat
  | [], s, t => (t - s) * f ((s + t) / 2)
  | c :: cuts, s, t =>
    if c ≤ s then integral f cuts s t
    else if t ≤ c then (t - s) * f ((s + t) / 2)
    else (c - s) * f ((s + c) / 2) + integral f cuts c t

/-! ## Sums -/

theorem sum_add (n : Nat) (f g : Nat → Rat) : sum n (fun k => f k + g k) = sum n f + sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_sub (n : Nat) (f g : Nat → Rat) : sum n (fun k => f k - g k) = sum n f - sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_mul (n : Nat) (c : Rat) (f : Nat → Rat) : sum n (fun k => c * f k) = c * sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_const (n : Nat) (c : Rat) : sum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; push_cast; grind

theorem sum_congr {n : Nat} {f g : Nat → Rat} (h : ∀ k, k < n → f k = g k) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih fun k hk => h k (by omega), h n (by omega)]

theorem sum_le {n : Nat} {f g : Nat → Rat} (h : ∀ k, k < n → f k ≤ g k) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h n (by omega)
    simp only [sum]
    grind

theorem sum_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sum n f := by
  have h1 := sum_le h
  rw [sum_const] at h1
  grind

/-! ## What an integral needs -/

/-- `f` is a straight line strictly between `u` and `v`. -/
def Affine (f : Rat → Rat) (u v : Rat) : Prop := ∃ α β, ∀ y, u < y → y < v → f y = α + β * y

/-- Between `s` and `t`, `f` is a straight line wherever no cut comes in between. -/
def Straight (f : Rat → Rat) (cuts : List Rat) (s t : Rat) : Prop :=
  ∀ u v, s ≤ u → u < v → v ≤ t → (∀ c ∈ cuts, c ≤ u ∨ v ≤ c) → Affine f u v

/-- In ascending order. -/
def Ascending (cuts : List Rat) : Prop := cuts.Pairwise (· ≤ ·)

theorem Affine.mono {f : Rat → Rat} {u v u' v' : Rat} (h : Affine f u v) (hu : u ≤ u') (hv : v' ≤ v) :
    Affine f u' v' := by
  obtain ⟨α, β, h⟩ := h
  exact ⟨α, β, fun t h1 h2 => h t (by grind) (by grind)⟩

/-- Over a straight piece the parts add up. -/
theorem Affine.split {f : Rat → Rat} {s m t : Rat} (h : Affine f s t) (h1 : s ≤ m) (h2 : m ≤ t) :
    (t - s) * f ((s + t) / 2) = (m - s) * f ((s + m) / 2) + (t - m) * f ((m + t) / 2) := by
  obtain ⟨α, β, h⟩ := h
  by_cases e1 : s = m
  · subst e1; grind
  by_cases e2 : m = t
  · subst e2; grind
  rw [h ((s + t) / 2) (by grind) (by grind), h ((s + m) / 2) (by grind) (by grind),
    h ((m + t) / 2) (by grind) (by grind)]
  grind

theorem Straight.mono {f : Rat → Rat} {cuts : List Rat} {s t s' t' : Rat} (h : Straight f cuts s t) (hs : s ≤ s')
    (ht : t' ≤ t) : Straight f cuts s' t' :=
  fun u v hu huv hv hfree => h u v (by grind) huv (by grind) hfree

theorem Straight.drop {f : Rat → Rat} {c : Rat} {cuts : List Rat} {s t : Rat} (h : Straight f (c :: cuts) s t)
    (hc : c ≤ s) : Straight f cuts s t := by
  intro u v hu huv hv hfree
  apply h u v hu huv hv
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · left; grind
  · exact hfree d hd

/-- Up to the first cut, `f` is a straight line. -/
theorem Straight.first {f : Rat → Rat} {c : Rat} {cuts : List Rat} {s t v : Rat} (h : Straight f (c :: cuts) s t)
    (ha : Ascending (c :: cuts)) (hs : s < v) (hv : v ≤ t) (hc : v ≤ c) : Affine f s v := by
  apply h s v Rat.le_refl hs hv
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · right; exact hc
  · right; exact Rat.le_trans hc ((List.pairwise_cons.1 ha).1 d hd)

theorem integral_self (f : Rat → Rat) (cuts : List Rat) (s : Rat) : integral f cuts s s = 0 := by
  induction cuts with
  | nil => simp only [integral]; grind
  | cons c cuts ih => simp only [integral]; split <;> grind

/-- The integrals over two parts of an interval add up. -/
theorem integral_split {f : Rat → Rat} {cuts : List Rat} {s m t : Rat} (hf : Straight f cuts s t)
    (ha : Ascending cuts) (h1 : s ≤ m) (h2 : m ≤ t) :
    integral f cuts s t = integral f cuts s m + integral f cuts m t := by
  by_cases e1 : s = m
  · subst e1; rw [integral_self]; grind
  by_cases e2 : m = t
  · subst e2; rw [integral_self]; grind
  have l1 : s < m := by grind
  have l2 : m < t := by grind
  clear e1 e2 h1 h2
  induction cuts generalizing s m t with
  | nil => exact (hf s t Rat.le_refl (by grind) Rat.le_refl (by simp)).split (by grind) (by grind)
  | cons c cuts ih =>
    have ha' : Ascending cuts := (List.pairwise_cons.1 ha).2
    by_cases c1 : c ≤ s
    · have c2 : c ≤ m := by grind
      simp only [integral, c1, c2, ite_true]
      exact ih (hf.drop c1) ha' l1 l2
    by_cases c2 : t ≤ c
    · have c3 : m ≤ c := by grind
      have c4 : ¬ c ≤ m := by grind
      simp only [integral, c1, c2, c3, c4, ite_false, ite_true]
      exact (hf.first ha (by grind) Rat.le_refl c2).split (by grind) (by grind)
    have hs : Affine f s c := hf.first ha (by grind) (by grind) Rat.le_refl
    by_cases c3 : m ≤ c
    · by_cases c4 : c ≤ m
      · have : c = m := by grind
        subst this
        simp only [integral, c1, c2, ite_false, ite_true, Rat.le_refl]
      · have e := hs.split (m := m) (by grind) c3
        simp only [integral, c1, c2, c3, c4, ite_false, ite_true]
        grind
    · have c4 : c ≤ m := by grind
      simp only [integral, c1, c2, c3, c4, ite_false, ite_true]
      rw [ih ((hf.mono (s' := c) (by grind) Rat.le_refl).drop Rat.le_refl) ha' (by grind) l2]
      grind

/-- An integral is between the bounds of its function. -/
theorem integral_bounds {f : Rat → Rat} {cuts : List Rat} {s t : Rat} {lo hi : Rat} (h : s ≤ t)
    (hf : ∀ y, s ≤ y → y ≤ t → lo ≤ f y ∧ f y ≤ hi) :
    (t - s) * lo ≤ integral f cuts s t ∧ integral f cuts s t ≤ (t - s) * hi := by
  have piece : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
      (v - u) * lo ≤ (v - u) * f ((u + v) / 2) ∧ (v - u) * f ((u + v) / 2) ≤ (v - u) * hi := by
    intro u v h1 h2 h3
    have h4 := hf ((u + v) / 2) (by grind) (by grind)
    exact ⟨Rat.mul_le_mul_of_nonneg_left h4.1 (by grind), Rat.mul_le_mul_of_nonneg_left h4.2 (by grind)⟩
  suffices ∀ u, s ≤ u → u ≤ t →
      (t - u) * lo ≤ integral f cuts u t ∧ integral f cuts u t ≤ (t - u) * hi from this s Rat.le_refl h
  induction cuts with
  | nil => intro u h1 h2; exact piece u t h1 h2 Rat.le_refl
  | cons c cuts ih =>
    intro u h1 h2
    simp only [integral]
    split
    · exact ih u h1 h2
    · split
      · exact piece u t h1 h2 Rat.le_refl
      · have p := piece u c h1 (by grind) (by grind)
        have q := ih c (by grind) (by grind)
        grind

/-- Without a cut inside, an integral is one piece. -/
theorem integral_free {f : Rat → Rat} {cuts : List Rat} {s t : Rat} (h : ∀ c ∈ cuts, c ≤ s ∨ t ≤ c) :
    integral f cuts s t = (t - s) * f ((s + t) / 2) := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih =>
    have h1 := h c (by simp)
    have h2 := ih fun d hd => h d (by simp [hd])
    simp only [integral]
    split
    · exact h2
    · split
      · rfl
      · grind

/-! ## Means of equally spaced values -/

/-- 1 for true and 0 for false. -/
def one (b : Bool) : Rat := if b then 1 else 0

theorem one_bounds (b : Bool) : 0 ≤ one b ∧ one b ≤ 1 := by cases b <;> simp [one] <;> grind

/-- How many of the cuts are strictly between `s` and `t`. -/
def between (cuts : List Rat) (s t : Rat) : Rat :=
  match cuts with
  | [] => 0
  | c :: cuts => one (decide (s < c) && decide (c < t)) + between cuts s t

theorem between_nonneg (cuts : List Rat) (s t : Rat) : 0 ≤ between cuts s t := by
  induction cuts with
  | nil => exact Rat.le_refl
  | cons c cuts ih => simp only [between]; have := (one_bounds (decide (s < c) && decide (c < t))).1; grind

theorem one_le_between {cuts : List Rat} {s t c : Rat} (hc : c ∈ cuts) (h1 : s < c) (h2 : c < t) :
    1 ≤ between cuts s t := by
  induction cuts with
  | nil => cases hc
  | cons d cuts ih =>
    simp only [between]
    have := (one_bounds (decide (s < d) && decide (d < t))).1
    have := between_nonneg cuts s t
    rcases List.mem_cons.1 hc with rfl | hc
    · simp only [h1, h2, decide_true, Bool.and_self, one, ite_true]; grind
    · have := ih hc; grind

/-- A cut is strictly inside of one cell of a grid, at most. -/
theorem sum_between_le (cuts : List Rat) (s w : Rat) (hw : 0 ≤ w) (n : Nat) :
    sum n (fun k => between cuts (s + k * w) (s + (k + 1) * w)) ≤ cuts.length := by
  induction cuts with
  | nil => simp only [between, sum_const, List.length_nil]; grind
  | cons c cuts ih =>
    have one_cell : ∀ n : Nat, sum n (fun k => one (decide (s + k * w < c) && decide (c < s + (k + 1) * w))) ≤
        one (decide (c < s + n * w)) := by
      intro n
      induction n with
      | zero => simp only [sum]; exact (one_bounds _).1
      | succ n ih =>
        simp only [sum]
        have e : s + ((n + 1 : Nat) : Rat) * w = s + n * w + w := by push_cast; grind
        rw [e]
        have e' : s + ((n : Rat) + 1) * w = s + n * w + w := by grind
        rw [e']
        by_cases h1 : c < s + n * w
        · have h2 : ¬ s + n * w < c := by grind
          have h3 : c < s + n * w + w := by grind
          simp only [h1, h2, h3, decide_true, decide_false, Bool.false_and, one, ite_true] at ih ⊢
          simp only [Bool.false_eq_true, ite_false]
          grind
        · simp only [h1, decide_false, one, Bool.false_eq_true, ite_false] at ih
          by_cases h3 : c < s + n * w + w
          · simp only [h3, decide_true, Bool.and_true, one, ite_true]
            split <;> grind
          · simp only [h3, decide_false, Bool.and_false, one, Bool.false_eq_true, ite_false]
            grind
    have h := one_cell n
    have h' := (one_bounds (decide (c < s + n * w))).2
    simp only [between, sum_add, List.length_cons]
    push_cast
    grind

/-- The sum of the values in the middles of `n` cells of width `w`, times `w`, is the integral, up to one cell for each
cut. -/
theorem riemann {f : Rat → Rat} {cuts : List Rat} {s w : Rat} {n : Nat} (hw : 0 ≤ w)
    (hf : Straight f cuts s (s + n * w)) (ha : Ascending cuts) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    w * sum n (fun k => f (s + (k + 1 / 2) * w)) - integral f cuts s (s + n * w) ≤ cuts.length * w ∧
    integral f cuts s (s + n * w) - w * sum n (fun k => f (s + (k + 1 / 2) * w)) ≤ cuts.length * w := by
  have cell : ∀ k : Nat, integral f cuts (s + k * w) (s + (k + 1) * w) - w * f (s + (k + 1 / 2) * w) ≤
        w * between cuts (s + k * w) (s + (k + 1) * w) ∧
      w * f (s + (k + 1 / 2) * w) - integral f cuts (s + k * w) (s + (k + 1) * w) ≤
        w * between cuts (s + k * w) (s + (k + 1) * w) := by
    intro k
    have e1 : s + ((k : Rat) + 1) * w - (s + k * w) = w := by grind
    have e2 : (s + k * w + (s + ((k : Rat) + 1) * w)) / 2 = s + (k + 1 / 2) * w := by grind
    by_cases h : ∀ c ∈ cuts, c ≤ s + k * w ∨ s + (k + 1) * w ≤ c
    · rw [integral_free h, e1, e2]
      have := Rat.mul_nonneg hw (between_nonneg cuts (s + k * w) (s + (k + 1) * w))
      grind
    · have ⟨c, hc, h⟩ : ∃ c ∈ cuts, ¬ (c ≤ s + k * w ∨ s + (k + 1) * w ≤ c) := by
        simp only [Classical.not_forall] at h
        obtain ⟨c, hc, h⟩ := h
        exact ⟨c, hc, h⟩
      have h1 := one_le_between hc (s := s + k * w) (t := s + (k + 1) * w) (by grind) (by grind)
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hw
      have h3 := integral_bounds (f := f) (cuts := cuts) (s := s + k * w) (t := s + (k + 1) * w) (lo := 0) (hi := 1)
        (by grind) (fun y _ _ => hb y)
      have h4 := hb (s + (k + 1 / 2) * w)
      have h5 := Rat.mul_le_mul_of_nonneg_left h4.1 hw
      have h6 := Rat.mul_le_mul_of_nonneg_left h4.2 hw
      rw [e1] at h3
      grind
  have total : integral f cuts s (s + n * w) = sum n fun k => integral f cuts (s + k * w) (s + (k + 1) * w) := by
    clear cell
    induction n with
    | zero =>
      have : s + ((0 : Nat) : Rat) * w = s := by push_cast; grind
      simp only [sum, this, integral_self]
    | succ n ih =>
      have e : s + ((n + 1 : Nat) : Rat) * w = s + ((n : Rat) + 1) * w := by push_cast; grind
      have hn : 0 ≤ (n : Rat) * w := Rat.mul_nonneg Rat.natCast_nonneg hw
      rw [e] at hf ⊢
      rw [integral_split hf ha (m := s + n * w) (by grind) (by grind),
        ih (hf.mono Rat.le_refl (by grind))]
      simp only [sum]
  have cuts_total := Rat.mul_le_mul_of_nonneg_left (sum_between_le cuts s w hw n) hw
  rw [← sum_mul] at cuts_total ⊢
  rw [total, ← sum_sub, ← sum_sub]
  have a1 := sum_le (n := n) fun k _ => (cell k).2
  have a2 := sum_le (n := n) fun k _ => (cell k).1
  constructor <;> grind

/-! ## Limits -/

/-- What is at most `C / n` for every `n` is not positive. -/
theorem nonpos_of_le_div {x C : Rat} (h : ∀ n : Nat, 0 < n → x ≤ C * (1 / n)) : x ≤ 0 := by
  apply Classical.byContradiction
  intro hx
  have hx : 0 < x := Rat.not_le.1 hx
  -- `n` is chosen beyond `C / x`.
  have h1 := Rat.lt_floor_add_one (C / x)
  have h2 : (((C / x).floor + 1 : Int) : Rat) ≤ (((C / x).floor + 1).toNat + 1 : Nat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  generalize hn : ((C / x).floor + 1).toNat + 1 = n at h2
  have hn : 0 < n := by omega
  have h3 : C / x < (n : Rat) := by grind
  have h4 := (Rat.div_lt_iff hx).1 h3
  have h5 := h n hn
  have hn' : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have h6 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt hn')
  have h7 : C * (1 / (n : Rat)) * n = C := by
    have : (n : Rat) ≠ 0 := by grind
    grind
  rw [h7] at h6
  grind

end Raster
