/-!
# Prime numbers

What the arithmetic of curves and of RSA needs of prime numbers: that a prime number which divides a product divides a factor,
Fermat's little theorem, and Pocklington's criterion, by which the kernel sees from a certificate that a large number is prime.
-/

namespace Crypto

/-- A prime number: at least 2, and divided by 1 and by itself only. -/
structure Prime (p : Nat) : Prop where
  two_le : 2 ≤ p
  eq_one_or_self : ∀ m, m ∣ p → m = 1 ∨ m = p

namespace Prime

theorem pos {p : Nat} (hp : Prime p) : 0 < p := Nat.lt_of_lt_of_le Nat.two_pos hp.two_le

theorem coprime_of_not_dvd {p a : Nat} (hp : Prime p) (h : ¬p ∣ a) : Nat.Coprime p a :=
  (hp.eq_one_or_self _ (Nat.gcd_dvd_left p a)).resolve_right fun eq => h (eq ▸ Nat.gcd_dvd_right p a)

/-- A prime number that divides a product divides one of its factors. -/
theorem dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · exact .inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem dvd_of_dvd_pow {p a n : Nat} (hp : Prime p) (h : p ∣ a ^ n) : p ∣ a := by
  induction n with
  | zero =>
    have := hp.two_le
    have := Nat.le_of_dvd Nat.one_pos (by simpa using h)
    omega
  | succ n ih => exact (hp.dvd_mul (by rwa [Nat.pow_succ] at h)).elim ih id

theorem two : Prime 2 := ⟨Nat.le_refl 2, fun m h => by have := Nat.le_of_dvd Nat.two_pos h; match m with | 0 | 1 | 2 => simp_all⟩

/-- Every number from 2 on is divided by a prime number. -/
theorem exists_dvd (n : Nat) (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases prime : ∀ m, m ∣ n → m = 1 ∨ m = n
    · exact ⟨n, ⟨h, prime⟩, Nat.dvd_refl n⟩
    · have ⟨m, not⟩ := Classical.not_forall.mp prime
      have ⟨dvd, not⟩ := Classical.not_imp.mp not
      have le := Nat.le_of_dvd (by omega) dvd
      have : m ≠ 0 := fun eq => by subst eq; have := Nat.zero_dvd.mp dvd; omega
      have ⟨p, hp, hpm⟩ := ih m (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpm dvd⟩

/-- A number that is not prime is divided by a prime number that is not larger than its square root. -/
theorem of_no_small_dvd {n : Nat} (h : 2 ≤ n) (none : ∀ p, Prime p → p ∣ n → n < p * p) : Prime n := by
  refine ⟨h, fun m dvd => ?_⟩
  apply Classical.byContradiction
  intro not
  have ⟨k, eq⟩ := dvd
  -- The smaller one of the two factors has a prime number that divides it.
  have small (a b : Nat) (eq : n = a * b) (le : a ≤ b) (ha : a ≠ 1) : False := by
    have : a ≠ 0 := fun zero => by subst zero; omega
    have ⟨p, hp, hpa⟩ := exists_dvd a (by omega)
    have := none p hp (eq ▸ Nat.dvd_mul_right_of_dvd hpa b)
    have := Nat.mul_le_mul (Nat.le_of_dvd (by omega) hpa) (Nat.le_trans (Nat.le_of_dvd (by omega) hpa) le)
    omega
  rcases Nat.le_total m k with le | le
  · exact small m k eq le (by omega)
  · refine small k m (by rw [eq, Nat.mul_comm]) le fun one => ?_
    subst one
    omega

end Prime

/-! ## The binomial theorem, for the powers of a + 1 -/

/-- The binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => match k, h with | k + 1, _ => rfl
  | succ n ih => match k, h with | k + 1, h => rw [choose, ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, choose_of_lt (Nat.lt_succ_self n)]

theorem succ_mul_choose (n k : Nat) : (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have := ih 0
      simp only [choose] at this ⊢
      simp at this
      rw [Nat.mul_one, Nat.zero_add, Nat.mul_one, ← this]
      omega
    | succ k =>
      have before := ih k
      have after := ih (k + 1)
      have step : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      have next : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      rw [next]
      grind

/-- A prime number divides its binomial coefficients but the first and the last one. -/
theorem Prime.dvd_choose {p k : Nat} (hp : Prime p) (h : 0 < k) (h' : k < p) : p ∣ choose p k := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : n + 1 ∣ choose (n + 1) (j + 1) * (j + 1) := ⟨choose n j, (succ_mul_choose n j).symm⟩
  refine (hp.dvd_mul this).resolve_right fun dvd => ?_
  have := Nat.le_of_dvd (Nat.succ_pos j) dvd
  omega

/-- f 0 + … + f (n - 1) -/
def sum : (n : Nat) → (f : Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_succ_eq_add_sum (n : Nat) (f : Nat → Nat) : sum (n + 1) f = f 0 + sum n fun i => f (i + 1) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih, sum, Nat.add_assoc]

theorem sum_add (n : Nat) (f g : Nat → Nat) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, sum, ih]; omega

theorem sum_mul (n : Nat) (f : Nat → Nat) (a : Nat) : sum n (fun i => f i * a) = sum n f * a := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, sum, ih, Nat.add_mul]

theorem dvd_sum {p n : Nat} {f : Nat → Nat} (h : ∀ i < n, p ∣ f i) : p ∣ sum n f := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih => exact Nat.dvd_add (ih fun i hi => h i (by omega)) (h n (Nat.lt_succ_self n))

/-- The binomial theorem. -/
theorem add_one_pow (a n : Nat) : (a + 1) ^ n = sum (n + 1) fun k => choose n k * a ^ k := by
  induction n with
  | zero => simp [sum, choose]
  | succ n ih =>
    have shifted : sum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1)) + 1 = sum (n + 1) fun k => choose n k * a ^ k := by
      have := sum_succ_eq_add_sum (n + 1) fun k => choose n k * a ^ k
      rw [sum, choose_of_lt (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero] at this
      rw [this]
      simp [choose, Nat.add_comm]
    rw [sum_succ_eq_add_sum, Nat.pow_succ, Nat.mul_add, Nat.mul_one, ih]
    simp only [choose, Nat.add_mul, sum_add, Nat.pow_zero, Nat.mul_one]
    simp only [Nat.pow_succ a, ← Nat.mul_assoc, sum_mul] at shifted ⊢
    omega

/-! ## Fermat's little theorem -/

namespace Prime

/-- Fermat's little theorem. -/
theorem pow_self_mod {p : Nat} (hp : Prime p) (a : Nat) : a ^ p % p = a % p := by
  have := hp.two_le
  induction a with
  | zero => rw [Nat.zero_pow hp.pos]
  | succ a ih =>
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    -- Of the binomial theorem's sum, only the first and the last term stay.
    have middle : n + 1 ∣ sum n fun k => choose (n + 1) (k + 1) * a ^ (k + 1) :=
      dvd_sum fun i hi => Nat.dvd_mul_right_of_dvd (hp.dvd_choose (Nat.succ_pos i) (by omega)) _
    rw [add_one_pow, sum, sum_succ_eq_add_sum, choose_self, Nat.one_mul]
    have ⟨m, hm⟩ := middle
    rw [hm]
    simp only [choose, Nat.pow_zero, Nat.mul_one]
    rw [show 1 + (n + 1) * m + a ^ (n + 1) = a ^ (n + 1) + 1 + (n + 1) * m by omega, Nat.add_mul_mod_self_left, Nat.add_mod, ih,
      ← Nat.add_mod]

/-- Fermat's little theorem, for what the prime number does not divide. -/
theorem pow_sub_one_mod {p a : Nat} (hp : Prime p) (h : ¬p ∣ a) : a ^ (p - 1) % p = 1 := by
  have two := hp.two_le
  have pos : 0 < a ^ (p - 1) := Nat.pow_pos (Nat.pos_of_ne_zero fun zero => h (zero ▸ Nat.dvd_zero p))
  have same : a ^ (p - 1) * a % p = 1 * a % p := by
    rw [← Nat.pow_succ, show (p - 1).succ = p by omega, Nat.one_mul]
    exact hp.pow_self_mod a
  have dvd : p ∣ (a ^ (p - 1) - 1) * a := by
    rw [Nat.sub_mul]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
  have := Nat.mod_eq_zero_of_dvd ((hp.dvd_mul dvd).resolve_right h)
  rw [show a ^ (p - 1) = a ^ (p - 1) - 1 + 1 by omega, Nat.add_mod, this, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

end Prime

end Crypto
