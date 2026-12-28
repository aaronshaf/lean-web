import Crypto.Number.Prime

/-!
# Certificates of primality

Pocklington's criterion: a number `n` is prime when n - 1 has a factor larger than the square root of `n` whose own prime factors
are known, and for each of these a number `a` with a^(n - 1) = 1 modulo `n` where a^((n - 1)/q) - 1 has no divisor in common with
`n`. A certificate has these numbers, and the kernel checks one of 521 bits in a moment.
-/

namespace Crypto

theorem dvd_pow_self (a : Nat) {n : Nat} (h : n ≠ 0) : a ∣ a ^ n :=
  ⟨a ^ (n - 1), by rw [← Nat.pow_succ', show (n - 1).succ = n by omega]⟩

/-- Powers that are 1 modulo `p` have an exponent in common that is their greatest common divisor. -/
theorem pow_gcd_mod {p a : Nat} (h : 1 < p) (m k : Nat) (hm : a ^ m % p = 1) (hk : a ^ k % p = 1) : a ^ Nat.gcd m k % p = 1 := by
  induction m, k using Nat.gcd.induction with
  | H0 k => simpa using hk
  | H1 m k _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ hm
    have split : a ^ k = (a ^ m) ^ (k / m) * a ^ (k % m) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    rw [split, Nat.mul_mod, Nat.pow_mod, hm, Nat.one_pow, Nat.mod_eq_of_lt h, Nat.one_mul, Nat.mod_mod] at hk
    exact hk

/-- What a prime number `p` has to do with the powers of `a`: if a^N is 1 modulo `p` and a^(N/q) is not, for a prime number `q`,
then the powers of `q` that divide `N` divide p - 1. -/
theorem pow_dvd_sub_one {p q a N e : Nat} (hp : Prime p) (hq : Prime q) (dvd : q ^ e ∣ N) (hN : 0 < N)
    (one : a ^ N % p = 1) (not_one : a ^ (N / q) % p ≠ 1) : q ^ e ∣ p - 1 := by
  have two := hp.two_le
  have not_dvd : ¬p ∣ a := fun dvd => by
    have : a ^ N % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd (dvd_pow_self a (by omega)))
    omega
  have common := pow_gcd_mod (by omega) N (p - 1) one (hp.pow_sub_one_mod not_dvd)
  have ⟨k, hk⟩ := Nat.gcd_dvd_left N (p - 1)
  generalize hg : Nat.gcd N (p - 1) = g at common hk
  by_cases qk : q ∣ k
  · -- Then a^(N/q) is a power of what is 1.
    have ⟨j, hj⟩ := qk
    refine absurd ?_ not_one
    rw [hk, hj, Nat.mul_left_comm, Nat.mul_div_cancel_left _ hq.pos, Nat.pow_mul, Nat.pow_mod, common, Nat.one_pow,
      Nat.mod_eq_of_lt (by omega)]
  · have : Nat.Coprime (q ^ e) k := (hq.coprime_of_not_dvd qk).pow_left e
    have : q ^ e ∣ g := this.dvd_of_dvd_mul_right (hk ▸ dvd)
    exact Nat.dvd_trans this (hg ▸ Nat.gcd_dvd_right N (p - 1))

/-- A prime factor `q` of n - 1, how often it is one, and the number `a` for it. -/
structure Factor where
  (q e a : Nat)

/-- The product of the powers of prime numbers. -/
def product : List Factor → Nat
  | [] => 1
  | f :: fs => f.q ^ f.e * product fs

/-- What a certificate has to say of a factor of n - 1, with the known prime numbers. -/
def Factor.check (known : List Nat) (n : Nat) (f : Factor) : Bool :=
  known.contains f.q && 0 < f.e && Nat.powMod f.a (n - 1) n == 1 && Nat.gcd (Nat.powMod f.a ((n - 1) / f.q) n - 1) n == 1

/-- Whether powers of prime numbers have no divisor in common. -/
def coprime : List Factor → Bool
  | [] => true
  | f :: fs => Nat.gcd (f.q ^ f.e) (product fs) == 1 && coprime fs

/-- A number and the factors of the number before it, or as many of them as make the criterion hold. -/
structure Certificate where
  n : Nat
  factors : List Factor

def Certificate.check (known : List Nat) (c : Certificate) : Bool :=
  2 ≤ c.n && c.factors.all (·.check known c.n) && coprime c.factors && (c.n - 1) % product c.factors == 0 &&
    c.n < (product c.factors + 1) ^ 2

theorem dvd_product {f : Factor} {fs : List Factor} (h : f ∈ fs) : f.q ^ f.e ∣ product fs := by
  induction fs with
  | nil => simp at h
  | cons g fs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem product_dvd {fs : List Factor} {m : Nat} (hc : coprime fs) (h : ∀ f ∈ fs, f.q ^ f.e ∣ m) : product fs ∣ m := by
  induction fs with
  | nil => exact Nat.one_dvd m
  | cons f fs ih =>
    simp only [coprime, Bool.and_eq_true, beq_iff_eq] at hc
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc.1 (h f List.mem_cons_self) (ih hc.2 fun g hg => h g (List.mem_cons_of_mem f hg))

/-- Pocklington's criterion (spec 063 FR5). -/
theorem Prime.pocklington {known : List Nat} (h : ∀ q ∈ known, Prime q) (c : Certificate) (hc : c.check known) : Prime c.n := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨two, factors⟩, coprime⟩, divides⟩, large⟩ := hc
  refine Prime.of_no_small_dvd two fun p hp dvd => ?_
  have p_two := hp.two_le
  have all : product c.factors ∣ p - 1 := by
    refine product_dvd coprime fun f hf => ?_
    have check := factors f hf
    simp only [Factor.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem, Nat.powMod_def] at check
    obtain ⟨⟨⟨prime, positive⟩, one⟩, apart⟩ := check
    have dvd_n : f.q ^ f.e ∣ c.n - 1 := Nat.dvd_trans (dvd_product hf) (Nat.dvd_of_mod_eq_zero divides)
    refine pow_dvd_sub_one hp (h _ prime) dvd_n (by omega) (a := f.a) ?_ ?_
    · rw [← Nat.mod_mod_of_dvd _ dvd, one, Nat.mod_eq_of_lt (by omega)]
    · intro power
      rw [← Nat.mod_mod_of_dvd _ dvd] at power
      have : p ∣ f.a ^ ((c.n - 1) / f.q) % c.n - 1 := Nat.dvd_of_mod_eq_zero
        (Nat.sub_mod_eq_zero_of_mod_eq (by rw [power, Nat.mod_eq_of_lt (by omega)]))
      have := Nat.dvd_gcd this dvd
      rw [apart] at this
      have := Nat.le_of_dvd Nat.one_pos this
      omega
  have := Nat.le_of_dvd (by omega) all
  have := Nat.mul_le_mul (show product c.factors + 1 ≤ p by omega) (show product c.factors + 1 ≤ p by omega)
  rw [Nat.pow_two] at large
  omega

/-- Whether every certificate of a list holds, where each can use the numbers of those before it. -/
def checkAll (known : List Nat) : List Certificate → Bool
  | [] => true
  | c :: cs => c.check known && checkAll (c.n :: known) cs

/-- What the certificates of a list are of is prime. The first ones start from 2. -/
theorem Prime.of_checkAll {known : List Nat} {cs : List Certificate} (hc : checkAll known cs) (h : ∀ q ∈ known, Prime q) :
    ∀ c ∈ cs, Prime c.n := by
  induction cs generalizing known with
  | nil => simp
  | cons c cs ih =>
    simp only [checkAll, Bool.and_eq_true] at hc
    have first := Prime.pocklington h c hc.1
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact first
    · refine ih hc.2 (fun q hq => ?_) d hd
      rcases List.mem_cons.mp hq with rfl | hq
      · exact first
      · exact h q hq

end Crypto
