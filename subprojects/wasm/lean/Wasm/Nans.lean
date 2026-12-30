import Wasm.Numbers

/-!
# NaNs

A result that is a NaN can be one of 2^52, so no example shows what `$nans_` gives where a NaN is not canonical. Here is which NaNs these are,
and that each operator gives `$nans_` its operands where one of them is a NaN.
-/

namespace Wasm.Nans

open Numbers

variable {N M E B : Nat} {P : Choices}

/-- A NaN, of either sign. -/
def IsNan : fN N → Prop
  | .POS (.NAN ..) | .NEG (.NAN ..) => True
  | _ => False

/-- A number that is no NaN, or the canonical one: its payload is `$canon_`, the number with only the highest bit. -/
def Canonical : fN N → Prop
  | .POS (.NAN n _) | .NEG (.NAN n _) => Spec.canon_ N = some n
  | _ => True

theorem canon_eq (w : Width N M E B) : Spec.canon_ N = some (2 ^ (M - 1)) := by
  have d : Spec.signif N = some M := w.digits
  unfold Spec.canon_
  rw [d]
  simp [w.digits_pos]

theorem canon_ok (w : Width N M E B) : FNMag.NAN_ok N (2 ^ (M - 1)) :=
  w.nan.mpr ⟨Nat.two_pow_pos _, Nat.pow_lt_pow_right (by decide) (by have := w.digits_pos; omega)⟩

instance (z : fN N) : Decidable (Canonical z) := by
  unfold Canonical; split <;> infer_instance

theorem canonical_iff (w : Width N M E B) {z : fN N} : Spec.canonical N z = some true ↔ Canonical z := by
  have c := canon_eq w
  cases z with
  | POS p => cases p <;> simp [Spec.canonical, Canonical, c, eq_comm]
  | NEG p => cases p <;> simp [Spec.canonical, Canonical, c, eq_comm]

/-- spec 016 FR1, FR3: in the deterministic profile a NaN is the positive canonical one. -/
theorem nans_deterministic (w : Width N M E B) (h : P.ND ≠ true) (zs : List (fN N)) :
    Spec.nans_ P N zs = some [.POS (.NAN (2 ^ (M - 1)) (canon_ok w))] := by
  unfold Spec.nans_
  rw [ite_eq_right (fun c => h c.1), ite_eq_right h, canon_eq w, Option.bind_eq_bind, Option.bind_some, dite_eq_left (canon_ok w)]

theorem one_ok (w : Width N M E B) : FNMag.NAN_ok N 1 := w.nan.mpr ⟨Nat.le_refl _, Nat.one_lt_two_pow (by have := w.digits_pos; omega)⟩

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y) →
    ∃ ys, xs.mapM f = some ys ∧ ∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = some y
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, h1, h2⟩ := mapM_all (xs := xs) fun x hx => h x (by simp [hx])
    refine ⟨y :: ys, by simp [List.mapM_cons, hy, h1], fun z => ?_⟩
    simp only [List.mem_cons, h2, exists_eq_or_imp, hy, Option.some.injEq]
    constructor <;> rintro (h | h)
    · exact .inl h.symm
    · exact .inr h
    · exact .inl h.symm
    · exact .inr h

/-- spec 016 FR1, FR3: **which NaNs an operator gives where it may give several**: of either sign, and with the canonical payload where the
payloads of all NaNs among its operands are canonical, and else with any arithmetic one, which has the highest bit. -/
theorem mem_nans (w : Width N M E B) (h : P.ND = true) (zs : List (fN N)) : ∃ out, Spec.nans_ P N zs = some out ∧
    ∀ z, z ∈ out ↔ ∃ n ok, (z = .POS (.NAN n ok) ∨ z = .NEG (.NAN n ok)) ∧
      (n = 2 ^ (M - 1) ∨ 2 ^ (M - 1) ≤ n ∧ ∃ z ∈ zs, ¬Canonical z) := by
  unfold Spec.nans_
  rw [canon_eq w]
  simp only [h, true_and, ite_true, Option.mem_def, exists_eq_right, canonical_iff w, Option.bind_eq_bind, Option.bind_some]
  have half : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
    have := Nat.pow_succ 2 (M - 1); rw [show (M - 1).succ = M by have := w.digits_pos; omega] at this; omega
  split
  · next all =>
    refine ⟨_, by rw [dite_eq_left (canon_ok w)], fun z => ?_⟩
    have none : ¬∃ z ∈ zs, ¬Canonical z := fun ⟨z, h1, h2⟩ => h2 (all z h1)
    simp only [none, and_false, or_false, List.mem_cons, List.not_mem_nil]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, canon_ok w, .inl rfl, rfl⟩
      · exact ⟨_, canon_ok w, .inr rfl, rfl⟩
    · rintro ⟨n, ok, h, rfl⟩; exact h
  · next some_not =>
    have other : ∃ z ∈ zs, ¬Canonical z := by simpa using some_not
    have ok {n : Nat} (hn : n < 2 ^ (M - 1)) : FNMag.NAN_ok N (2 ^ (M - 1) + n) := w.nan.mpr (by have := Nat.two_pow_pos (M - 1); omega)
    obtain ⟨xs, x1, x2⟩ := mapM_all (xs := List.range (2 ^ (M - 1)))
      (f := fun n => if h : FNMag.NAN_ok N (2 ^ (M - 1) + n) then some (fN.POS (.NAN (2 ^ (M - 1) + n) h)) else none)
      fun n hn => ⟨_, dite_eq_left (ok (List.mem_range.mp hn))⟩
    obtain ⟨ys, y1, y2⟩ := mapM_all (xs := List.range (2 ^ (M - 1)))
      (f := fun n => if h : FNMag.NAN_ok N (2 ^ (M - 1) + n) then some (fN.NEG (.NAN (2 ^ (M - 1) + n) h)) else none)
      fun n hn => ⟨_, dite_eq_left (ok (List.mem_range.mp hn))⟩
    refine ⟨xs ++ ys, by rw [x1, Option.bind_some, y1]; rfl, fun z => ?_⟩
    rw [List.mem_append, x2, y2]
    constructor
    · rintro (⟨n, hn, e⟩ | ⟨n, hn, e⟩)
      · rw [dite_eq_left (ok (List.mem_range.mp hn))] at e
        exact ⟨_, _, .inl (Option.some.inj e).symm, .inr ⟨Nat.le_add_right _ _, other⟩⟩
      · rw [dite_eq_left (ok (List.mem_range.mp hn))] at e
        exact ⟨_, _, .inr (Option.some.inj e).symm, .inr ⟨Nat.le_add_right _ _, other⟩⟩
    · rintro ⟨n, nok, h, hn⟩
      have low : 2 ^ (M - 1) ≤ n := by rcases hn with rfl | h; exact Nat.le_refl _; exact h.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
      have : k < 2 ^ (M - 1) := by have := w.nan.mp nok; omega
      rcases h with rfl | rfl
      · exact .inl ⟨k, List.mem_range.mpr this, by rw [dite_eq_left nok]⟩
      · exact .inr ⟨k, List.mem_range.mpr this, by rw [dite_eq_left nok]⟩

/-- The order of the operands does not matter. -/
theorem nans_perm {xs ys : List (fN N)} (h : xs.Perm ys) : Spec.nans_ P N xs = Spec.nans_ P N ys := by
  unfold Spec.nans_
  simp only [h.mem_iff]

/-! ## What each operator gives `$nans_`

“If the payload of all NaN inputs to the operator is canonical …”: these are the operands. -/

/-- spec 016 FR1: `$fsqrt_` of a NaN. -/
theorem fsqrt_nan {z : fN N} (h : IsNan z) : Spec.fsqrt_ P N z = Spec.nans_ P N [z] := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h

/-- spec 016 FR1: `$fceil_` of a NaN. -/
theorem fceil_nan {z : fN N} (h : IsNan z) : Spec.fceil_ P N z = Spec.nans_ P N [z] := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h

/-- spec 016 FR1: `$ffloor_` of a NaN. -/
theorem ffloor_nan {z : fN N} (h : IsNan z) : Spec.ffloor_ P N z = Spec.nans_ P N [z] := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h

/-- spec 016 FR1: `$ftrunc_` of a NaN. -/
theorem ftrunc_nan {z : fN N} (h : IsNan z) : Spec.ftrunc_ P N z = Spec.nans_ P N [z] := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h

/-- spec 016 FR1: `$fnearest_` of a NaN. -/
theorem fnearest_nan {z : fN N} (h : IsNan z) : Spec.fnearest_ P N z = Spec.nans_ P N [z] := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h

/-- spec 016 FR1: `$fadd_` with a NaN. -/
theorem fadd_nan {z_1 z_2 : fN N} (h : IsNan z_1 ∨ IsNan z_2) : Spec.fadd_ P N z_1 z_2 = Spec.nans_ P N [z_1, z_2] := by
  rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact nans_perm (.swap ..) | (exfalso; simp [IsNan] at h)

/-- spec 016 FR1: `$fsub_` with a NaN. -/
theorem fsub_nan {z_1 z_2 : fN N} (h : IsNan z_1 ∨ IsNan z_2) : Spec.fsub_ P N z_1 z_2 = Spec.nans_ P N [z_1, z_2] := by
  rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact nans_perm (.swap ..) | (exfalso; simp [IsNan] at h)

/-- spec 016 FR1: `$fmul_` with a NaN. -/
theorem fmul_nan {z_1 z_2 : fN N} (h : IsNan z_1 ∨ IsNan z_2) : Spec.fmul_ P N z_1 z_2 = Spec.nans_ P N [z_1, z_2] := by
  rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact nans_perm (.swap ..) | (exfalso; simp [IsNan] at h)

/-- spec 016 FR1: `$fdiv_` with a NaN. -/
theorem fdiv_nan {z_1 z_2 : fN N} (h : IsNan z_1 ∨ IsNan z_2) : Spec.fdiv_ P N z_1 z_2 = Spec.nans_ P N [z_1, z_2] := by
  rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact nans_perm (.swap ..) | (exfalso; simp [IsNan] at h)

/-- spec 016 FR1: `$fmin_` with a NaN. -/
theorem fmin_nan {z_1 z_2 : fN N} (h : IsNan z_1 ∨ IsNan z_2) : Spec.fmin_ P N z_1 z_2 = Spec.nans_ P N [z_1, z_2] := by
  rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact nans_perm (.swap ..) | (exfalso; simp [IsNan] at h)

/-- spec 016 FR1: `$fmax_` with a NaN. -/
theorem fmax_nan {z_1 z_2 : fN N} (h : IsNan z_1 ∨ IsNan z_2) : Spec.fmax_ P N z_1 z_2 = Spec.nans_ P N [z_1, z_2] := by
  rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact nans_perm (.swap ..) | (exfalso; simp [IsNan] at h)

/-- spec 016 FR1: `$fma_` with a NaN, which the relaxed operators use. -/
theorem fma_nan {z_1 z_2 z_3 : fN N} (h : IsNan z_1 ∨ IsNan z_2 ∨ IsNan z_3) : Spec.fma_ P N z_1 z_2 z_3 = Spec.nans_ P N [z_1, z_2, z_3] := by
  by_cases h1 : IsNan z_1
  · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h1
  by_cases h2 : IsNan z_2
  · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
      first | exact absurd h2 id | exact absurd trivial h1 | exact nans_perm (.swap ..)
  have h3 : IsNan z_3 := by rcases h with h | h | h; exact absurd h h1; exact absurd h h2; exact h
  have order (x : fN N) : [x, z_1, z_2].Perm [z_1, z_2, x] := .trans (.swap ..) (.cons _ (.swap ..))
  rcases z_3 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> try exact absurd h3 id
  all_goals
    refine Eq.trans ?_ (nans_perm (order _))
    rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;>
      first | exact absurd trivial h1 | exact absurd trivial h2 | rfl

/-- spec 016 FR1: a NaN of another width: a canonical one stays canonical, and every other one can become any arithmetic one. The document
says this with a NaN that is not canonical, `\NAN(1)`. -/
theorem promote_nan {N' : Nat} (w : Width N' M E B) {z : fN N} (h : IsNan z) :
    Spec.promote__ P N N' z = Spec.nans_ P N' (if Canonical z then [] else [.POS (.NAN 1 (one_ok w))]) ∧
      Spec.demote__ P N N' z = Spec.nans_ P N' (if Canonical z then [] else [.POS (.NAN 1 (one_ok w))]) := by
  rcases z with (_ | _ | _ | ⟨n, ok⟩) | (_ | _ | _ | ⟨n, ok⟩) <;> try cases h
  all_goals
    simp only [Spec.promote__, Spec.demote__, Option.mem_def, exists_eq_right', Canonical, dite_eq_left (one_ok w)]
    constructor <;> split <;> rfl

/-- And such a result can be every arithmetic NaN, as 1 is no canonical payload. -/
theorem one_is_not_canonical (w : Width N M E B) (h : 2 ≤ M) : ¬Canonical (.POS (.NAN 1 (one_ok w)) : fN N) := by
  rw [Canonical, canon_eq w, Option.some.injEq]
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ M - 1)
  omega

end Wasm.Nans
