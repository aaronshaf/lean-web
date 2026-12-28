import Crypto.Lattice.Values

/-!
# Polynomials with small coefficients

The infinity norm of FIPS 204, 2.3, by the integers that coefficients stand for: ML-DSA's secrets are small, and so are their products
with the challenge, which has few coefficients that are not 0.
-/

namespace Crypto.MlDsa

open Lattice (total)

/-- ‖f‖∞ ≤ b: each coefficient is the class of an integer from -b to b. -/
def Short (b : Nat) (f : Poly) : Prop := ∀ i < 256, ∃ n : Int, n.natAbs ≤ b ∧ f.at i = (n : Field q)

theorem val_intCast (n : Int) : (((n : Field q).val : Nat) : Int) = n % q := by
  show (((n % (q : Int)).toNat : Nat) : Int) = _
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem intCast_eq {n m : Int} (h : (n - m) % q = 0) : (n : Field q) = (m : Field q) := by
  apply Field.ext
  have := val_intCast n
  have := val_intCast m
  simp only [show q = 8380417 from rfl] at *
  omega

theorem intCast_add (n m : Int) : ((n + m : Int) : Field q) = (n : Field q) + (m : Field q) := by
  apply Field.ext
  have := val_intCast n
  have := val_intCast m
  have := val_intCast (n + m)
  rw [Field.val_add]
  simp only [show q = 8380417 from rfl] at *
  omega

/-- The size of a number is below a bound exactly when an integer that small stands for it. -/
theorem size_lt_iff {x : Field q} {b : Nat} (hb : 2 * b ≤ q + 1) : size x < b ↔ ∃ n : Int, n.natAbs < b ∧ x = (n : Field q) := by
  have hx := x.lt
  constructor
  · intro h
    by_cases low : x.val < b
    · exact ⟨x.val, by omega, Field.ext (by have := val_intCast (x.val : Int); simp only [show q = 8380417 from rfl] at *; omega)⟩
    · refine ⟨x.val - q, by unfold size at h; simp only [show q = 8380417 from rfl] at *; omega, Field.ext ?_⟩
      have := val_intCast ((x.val : Int) - q)
      simp only [show q = 8380417 from rfl] at *
      omega
  · rintro ⟨n, hn, rfl⟩
    have := val_intCast n
    unfold size
    simp only [show q = 8380417 from rfl] at *
    omega

theorem Short.zero (b : Nat) : Short b .zero := fun i _ => ⟨0, by simp, by rw [Lattice.Poly.at_zero]; rfl⟩

theorem Short.mono {a b : Nat} (h : a ≤ b) {f : Poly} (hf : Short a f) : Short b f := fun i hi =>
  let ⟨n, hn, eq⟩ := hf i hi; ⟨n, Nat.le_trans hn h, eq⟩

theorem Short.add {a b : Nat} {f g : Poly} (hf : Short a f) (hg : Short b g) : Short (a + b) (f.add g) := fun i hi => by
  obtain ⟨n, hn, fn⟩ := hf i hi
  obtain ⟨m, hm, gm⟩ := hg i hi
  exact ⟨n + m, by omega, by rw [Lattice.Poly.at_add _ _ _ hi, fn, gm, intCast_add]⟩

theorem Short.neg_at {b : Nat} {f : Poly} (hf : Short b f) {i : Nat} (hi : i < 256) : ∃ n : Int, n.natAbs ≤ b ∧ -f.at i = (n : Field q) := by
  obtain ⟨n, hn, fn⟩ := hf i hi
  exact ⟨-n, by omega, by rw [fn, Field.intCast_neg]⟩

/-- X f is as small as f. -/
theorem Short.shifts {b : Nat} {f : Poly} (hf : Short b f) (k : Nat) : Short b (f.shifts k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro i hi
    rw [Lattice.Poly.shifts, Lattice.Poly.at_shift _ _ hi]
    split
    · exact ih.neg_at (by decide)
    · exact ih _ (by omega)

/-- How many of the first n numbers of a polynomial are not 0. -/
def weight (c : Poly) : Nat → Nat
  | 0 => 0
  | n + 1 => weight c n + if c.at n = 0 then 0 else 1

/-- **A product with a polynomial of coefficients -1, 0 and 1** is no larger than the other factor times the number of those that are not 0. -/
theorem Short.mul {b : Nat} {c f : Poly} (hc : ∀ i < 256, c.at i = 0 ∨ c.at i = 1 ∨ c.at i = -1) (hf : Short b f) :
    Short (weight c 256 * b) (c.mul f) := by
  have part (n : Nat) (hn : n ≤ 256) : Short (weight c n * b) (Lattice.Poly.sum n fun i => (f.shifts i).scale (c.at i)) := by
    induction n with
    | zero => exact Short.zero _
    | succ n ih =>
      rw [Lattice.Poly.sum, weight, Nat.add_mul]
      refine (ih (by omega)).add fun i hi => ?_
      rw [Lattice.Poly.at_scale _ _ _ hi]
      obtain ⟨m, hm, eq⟩ := hf.shifts n i hi
      by_cases zero : c.at n = 0
      · rw [zero, ite_eq_left rfl]
        exact ⟨0, by simp, by rw [show ((0 : Int) : Field q) = 0 from rfl]; grind⟩
      · rw [ite_eq_right zero, Nat.one_mul]
        rcases (hc n (by omega)).resolve_left zero with one | minus
        · exact ⟨m, hm, by rw [one, eq]; grind⟩
        · exact ⟨-m, by omega, by rw [minus, eq, Field.intCast_neg]; grind⟩
  exact part 256 (Nat.le_refl _)

/-! ## What sampling gives -/

/-- What every block keeps, the result has. -/
theorem squeezeUntil_keeps {σ α : Type} {P : σ → Prop} {Q : α → Prop} {rate : Nat} {step : ByteArray → σ → σ} {done : σ → Option α}
    (keep : ∀ block s, P s → P (step block s)) (final : ∀ s r, P s → done s = some r → Q r) (fuel : Nat) (state : Sha3.State) (s : σ)
    (hs : P s) {r : α} (h : Lattice.squeezeUntil rate step done fuel state s = some r) : Q r := by
  induction fuel generalizing state s with
  | zero => simp [Lattice.squeezeUntil] at h
  | succ fuel ih =>
    rw [Lattice.squeezeUntil] at h
    dsimp only at h
    split at h
    · next result eq => rw [Option.some.injEq] at h; subst h; exact final _ _ (keep _ _ hs) eq
    · exact ih _ _ (keep _ _ hs) h

/-- The numbers of an array that is being filled are small. -/
def AllShort (b : Nat) (a : Array (Field q)) : Prop := ∀ x ∈ a, ∃ n : Int, n.natAbs ≤ b ∧ x = (n : Field q)

theorem AllShort.push {b : Nat} {a : Array (Field q)} (ha : AllShort b a) {x : Field q} (hx : ∃ n : Int, n.natAbs ≤ b ∧ x = (n : Field q)) :
    AllShort b (a.push x) := fun y hy => by
  rcases Array.mem_push.mp hy with hy | rfl
  · exact ha y hy
  · exact hx

/-- spec 063 FR7: CoeffFromHalfByte gives a number from -η to η (Algorithm 15). -/
theorem fromHalfByte_short {eta b : Nat} {x : Field q} (h : fromHalfByte eta b = some x) : ∃ n : Int, n.natAbs ≤ eta ∧ x = (n : Field q) := by
  unfold fromHalfByte at h
  split at h
  · next two =>
    obtain ⟨rfl, _⟩ := two
    rw [Option.some.injEq] at h; subst h
    refine ⟨2 - (b % 5 : Nat), by omega, Field.ext ?_⟩
    have := val_intCast (2 - (b % 5 : Nat))
    rw [Field.val_sub, Field.val_natCast, show ((2 : Field q).val) = 2 from rfl]
    simp only [show q = 8380417 from rfl] at *
    omega
  · split at h
    · next four =>
      obtain ⟨rfl, small⟩ := four
      rw [Option.some.injEq] at h; subst h
      refine ⟨4 - (b : Nat), by omega, Field.ext ?_⟩
      have := val_intCast (4 - (b : Nat))
      rw [Field.val_sub, Field.val_natCast, show ((4 : Field q).val) = 4 from rfl]
      simp only [show q = 8380417 from rfl] at *
      omega
    · simp at h

theorem pushed_short {b : Nat} {a : Array (Field q)} (ha : AllShort b a) {x : Option (Field q)}
    (hx : ∀ y, x = some y → ∃ n : Int, n.natAbs ≤ b ∧ y = (n : Field q)) : AllShort b (pushed a x) := by
  cases x with
  | none => exact ha
  | some y =>
    unfold pushed
    dsimp only
    split
    · exact ha.push (hx y rfl)
    · exact ha

theorem takeHalves_short {eta : Nat} (block : ByteArray) (n i : Nat) (a : Array (Field q)) (ha : AllShort eta a) :
    AllShort eta (takeHalves eta block n i a) := by
  induction n generalizing i a with
  | zero => exact ha
  | succ n ih => exact ih _ _ (pushed_short (pushed_short ha fun _ h => fromHalfByte_short h) fun _ h => fromHalfByte_short h)

/-- spec 063 FR7: RejBoundedPoly gives coefficients from -η to η (Algorithm 31). -/
theorem rejBoundedPoly_short {eta : Nat} {rho : ByteArray} {f : Poly} (h : rejBoundedPoly eta rho = some f) : Short eta f := by
  refine squeezeUntil_keeps (P := AllShort eta) (Q := Short eta) (fun block a ha => takeHalves_short block 136 0 a ha) ?_ _ _ _ ?_ h
  · intro a r ha hr
    unfold whole at hr
    split at hr
    · next size =>
      rw [Option.some.injEq] at hr; subst hr
      intro i hi
      have : (Lattice.Poly.at (⟨a, size⟩ : Poly) i) = a[i]'(by omega) := by rw [← Lattice.Poly.getElem_nat _ hi]; rfl
      rw [this]
      exact ha _ (Array.getElem_mem _)
    · simp at hr
  · intro x hx; simp at hx

/-- What SampleInBall keeps: coefficients -1, 0 and 1, zeros from i on, and one coefficient that is not 0 for each step taken. -/
def InBall (tau : Nat) (s : Ball) : Prop :=
  (∀ k < 256, s.c.at k = 0 ∨ s.c.at k = 1 ∨ s.c.at k = -1) ∧ (∀ k < 256, s.i ≤ k → s.c.at k = 0) ∧ weight s.c 256 + 256 = s.i + tau

theorem at_set (c : Poly) (k : Nat) (x : Field q) {j : Nat} (hj : j < 256) :
    Lattice.Poly.at (c.setIfInBounds k x) j = if j = k then x else c.at j := by
  rw [← Lattice.Poly.getElem_nat _ hj, ← Lattice.Poly.getElem_nat _ hj, Vector.getElem_setIfInBounds]
  split
  · next h => rw [ite_eq_left h.symm]
  · next h => rw [ite_eq_right (Ne.symm h)]

/-- Setting one coefficient changes the weight by that one. -/
theorem weight_set (c : Poly) {k : Nat} (x : Field q) (n : Nat) (hn : n ≤ 256) :
    weight (c.setIfInBounds k x) n + (if k < n ∧ c.at k ≠ 0 then 1 else 0) = weight c n + (if k < n ∧ x ≠ 0 then 1 else 0) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have ih := ih (by omega)
    rw [weight, weight, at_set c k x (by omega)]
    by_cases here : n = k
    · subst here
      simp only [Nat.lt_irrefl, false_and, ite_false, Nat.add_zero, Nat.lt_succ_self, true_and, ite_true] at ih ⊢
      rw [ih]
      by_cases zero : c.at n = 0 <;> by_cases zero' : x = 0 <;> simp [zero, zero']
    · rw [ite_eq_right here]
      have : (k < n + 1) ↔ k < n := by omega
      simp only [this]
      omega

theorem inBall_next {tau signs : Nat} {s : Ball} (hs : InBall tau s) (j : Nat) : InBall tau (s.next tau signs j) := by
  unfold Ball.next
  split
  · next inside =>
    obtain ⟨hi, hj⟩ := inside
    obtain ⟨values, zeros, count⟩ := hs
    dsimp only
    generalize sign : (if signs >>> (s.i + tau - 256) % 2 = 1 then (-1 : Field q) else 1) = x
    have hx : x = 1 ∨ x = -1 := by rw [← sign]; split <;> simp
    have nonzero : x ≠ 0 := by rcases hx with rfl | rfl <;> decide
    refine ⟨fun k hk => ?_, fun k hk above => ?_, ?_⟩
    · rw [at_set _ _ _ hk]
      split
      · exact Or.inr hx
      · rw [at_set _ _ _ hk]
        split
        · exact values _ (by omega)
        · exact values k hk
    · have above : s.i + 1 ≤ k := above
      rw [at_set _ _ _ hk, ite_eq_right (by omega), at_set _ _ _ hk, ite_eq_right (by omega)]
      exact zeros k hk (by omega)
    · -- c_i takes c_j, which is 0 when j = i; then c_j takes a sign.
      have empty := zeros s.i hi (Nat.le_refl _)
      have one := weight_set s.c (k := s.i) (s.c.at j) 256 (Nat.le_refl _)
      have two := weight_set (s.c.setIfInBounds s.i (s.c.at j)) (k := j) x 256 (Nat.le_refl _)
      rw [at_set _ _ _ (by omega : j < 256)] at two
      have was : (if s.i < 256 ∧ s.c.at s.i ≠ 0 then 1 else 0) = 0 := ite_eq_right fun h => h.2 empty
      have sign : (if j < 256 ∧ x ≠ 0 then 1 else 0) = 1 := ite_eq_left ⟨by omega, nonzero⟩
      rw [was, Nat.add_zero] at one
      rw [sign] at two
      show weight ((s.c.setIfInBounds s.i (s.c.at j)).setIfInBounds j x) 256 + 256 = s.i + 1 + tau
      by_cases same : j = s.i
      · have gone : (if j < 256 ∧ (if j = s.i then s.c.at j else s.c.at j) ≠ 0 then 1 else 0) = 0 :=
          ite_eq_right fun h => h.2 (by rw [ite_eq_left same, same]; exact empty)
        have put : (if s.i < 256 ∧ s.c.at j ≠ 0 then 1 else 0) = 0 := ite_eq_right fun h => h.2 (by rw [same]; exact empty)
        rw [gone, Nat.add_zero] at two
        rw [put, Nat.add_zero] at one
        omega
      · have keep : (if j = s.i then s.c.at j else s.c.at j) = s.c.at j := ite_eq_right same
        rw [keep] at two
        by_cases zero : s.c.at j = 0
        · rw [ite_eq_right (fun h => h.2 zero), Nat.add_zero] at one two
          omega
        · rw [ite_eq_left ⟨by omega, zero⟩] at two
          rw [ite_eq_left ⟨hi, zero⟩] at one
          omega
  · exact hs

theorem inBall_take {tau signs : Nat} (block : ByteArray) (n i : Nat) {s : Ball} (hs : InBall tau s) :
    InBall tau (Ball.take tau signs block n i s) := by
  induction n generalizing i s with
  | zero => exact hs
  | succ n ih => exact ih _ (inBall_next hs _)

theorem weight_zero (n : Nat) : weight .zero n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weight, ih, Lattice.Poly.at_zero, ite_eq_left rfl]

/-- spec 063 FR7: SampleInBall gives coefficients -1, 0 and 1, of which exactly τ are not 0 (Algorithm 29). -/
theorem sampleInBall_spec {tau : Nat} (ht : tau ≤ 256) {rho : ByteArray} {c : Poly} (h : sampleInBall tau rho = some c) :
    (∀ k < 256, c.at k = 0 ∨ c.at k = 1 ∨ c.at k = -1) ∧ weight c 256 = tau := by
  refine squeezeUntil_keeps (P := InBall tau) (Q := fun c => (∀ k < 256, c.at k = 0 ∨ c.at k = 1 ∨ c.at k = -1) ∧ weight c 256 = tau)
    ?_ ?_ _ _ _ ?_ h
  · intro block s hs
    split
    · exact inBall_take block 128 8 hs
    · exact inBall_take block 136 0 hs
  · intro s r hs hr
    split at hr
    · next last => rw [Option.some.injEq] at hr; subst hr; exact ⟨hs.1, by have := hs.2.2; omega⟩
    · simp at hr
  · refine ⟨fun k _ => Or.inl (Lattice.Poly.at_zero k), fun k _ _ => Lattice.Poly.at_zero k, ?_⟩
    show weight .zero 256 + 256 = 256 - tau + tau
    rw [weight_zero]; omega

end Crypto.MlDsa
