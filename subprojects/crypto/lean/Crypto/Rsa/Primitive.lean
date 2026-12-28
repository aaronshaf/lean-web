import Crypto.Basic.Bytes
import Crypto.Number.Prime

/-!
# RSA's primitives

RFC 8017, 3 to 5: keys, the conversion between numbers and strings of bytes, and the four primitives. That decryption undoes
encryption, for every message below n and every valid key of two primes, is `Rsa.decrypt_encrypt`.
-/

namespace Crypto.Rsa

/-- A public key (3.1): the modulus n and the exponent e. -/
structure PublicKey where
  (n e : Nat)
deriving DecidableEq

/-- A private key (3.2), in the first form, (n, d), or in the second: the two first primes with their exponents and coefficient,
and a triplet (r, d, t) for each prime after them. -/
inductive PrivateKey where
  | exponent (n d : Nat)
  | crt (p q dP dQ qInv : Nat) (others : List (Nat × Nat × Nat))
deriving DecidableEq

/-- The modulus of a private key: n, or the product of its primes. -/
def PrivateKey.modulus : PrivateKey → Nat
  | .exponent n _ => n
  | .crt p q _ _ _ others => others.foldl (fun n (r, _, _) => n * r) (p * q)

/-- k: how many bytes the modulus has. -/
def byteLength (n : Nat) : Nat := (n.log2 + 8) / 8

/-- I2OSP (4.1): `none` when x needs more than `xLen` bytes ("integer too large"). -/
def i2osp (x xLen : Nat) : Option ByteArray := if x < 256 ^ xLen then some (ofNatBE xLen x) else none

/-- OS2IP (4.2). -/
def os2ip (bytes : ByteArray) : Nat := toNatBE bytes

/-- RSAEP and RSAVP1 (5.1.1, 5.2.2): m^e mod n, for m below n ("out of range" otherwise). -/
def ep (k : PublicKey) (m : Nat) : Option Nat := if m < k.n then some (Nat.powMod m k.e k.n) else none

/-- The CRT's steps for the primes after the first two (5.1.2, step 2.b.v). -/
def crtRest (c : Nat) : (others : List (Nat × Nat × Nat)) → (R m : Nat) → Nat
  | [], _, m => m
  | (r, d, t) :: others, R, m =>
    let mi := Nat.powMod c d r
    -- h = (m_i - m) t mod r, with the difference taken modulo r.
    let h := ((mi + r - m % r) * t) % r
    crtRest c others (R * r) (m + R * h)

/-- RSADP and RSASP1 (5.1.2, 5.2.1), for c below the modulus. -/
def dp (k : PrivateKey) (c : Nat) : Option Nat :=
  if c < k.modulus then
    match k with
    | .exponent n d => some (Nat.powMod c d n)
    | .crt p q dP dQ qInv others =>
      let m1 := Nat.powMod c dP p
      let m2 := Nat.powMod c dQ q
      let h := ((m1 + p - m2 % p) * qInv) % p
      some (crtRest c others (p * q) (m2 + q * h))
  else none

/-! ## Keys from their primes -/

/-- λ(n) of n = p q (RFC 8017, 3.1): the least common multiple of p - 1 and q - 1. -/
def carmichael (p q : Nat) : Nat := Nat.lcm (p - 1) (q - 1)

/-- The inverse of `a` modulo `m`, if it has one: the coefficient that the extended Euclidean algorithm gives. -/
def inverse? (a m : Nat) : Option Nat :=
  let x := ((Nat.extendedGcd a m).coeffA % (m : Int)).toNat
  if 1 < m ∧ a * x % m = 1 then some x else none

/-- The private key in its second form for two different odd primes and e (3.2), with d for its first form: d is the inverse of e
modulo λ(n), dP and dQ those modulo p - 1 and q - 1, and qInv that of q modulo p. `none` when the primes are the same or even, or
when e is not odd, below 3 or without an inverse (3.1). That p and q are primes is for whoever chose them (spec 063 FR14). -/
def ofPrimes (p q e : Nat) : Option (PublicKey × Nat × PrivateKey) :=
  if p = q ∨ p % 2 = 0 ∨ q % 2 = 0 ∨ p < 3 ∨ q < 3 ∨ e < 3 ∨ p * q ≤ e then none
  else (inverse? e (carmichael p q)).bind fun d => (inverse? q p).map fun qInv =>
    (⟨p * q, e⟩, d, .crt p q (d % (p - 1)) (d % (q - 1)) qInv [])

/-! ## Decryption undoes encryption -/

/-- m^e is m modulo a prime r when e - 1 is a multiple of r - 1, by Fermat's little theorem. -/
theorem pow_exponent_mod {r m e : Nat} (hr : Prime r) (he : e % (r - 1) = 1 % (r - 1)) (pos : 0 < e) :
    m ^ e % r = m % r := by
  have two := hr.two_le
  -- e = 1 + j (r - 1).
  obtain ⟨j, hj⟩ : ∃ j, e = 1 + j * (r - 1) := by
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he)
    exact ⟨j, by rw [Nat.mul_comm] at hj; omega⟩
  subst hj
  by_cases dvd : r ∣ m
  · have power : m ∣ m ^ (1 + j * (r - 1)) := by
      have := Nat.pow_dvd_pow m (show 1 ≤ 1 + j * (r - 1) by omega)
      rwa [Nat.pow_one] at this
    rw [Nat.mod_eq_zero_of_dvd dvd, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd power)]
  · have fermat := hr.pow_sub_one_mod dvd
    rw [Nat.mul_comm j, Nat.pow_add, Nat.pow_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, fermat, Nat.one_pow,
      Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mul_one, Nat.mod_mod]

/-- Two different primes have no common divisor. -/
theorem coprime_of_ne {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q) : Nat.Coprime p q :=
  hp.coprime_of_not_dvd fun dvd => ne ((hq.eq_one_or_self p dvd).resolve_left (by have := hp.two_le; omega))

/-- For n = p q with two different primes and e d ≡ 1 modulo p - 1 and q - 1, as λ(n) makes them (3.2), decryption undoes
encryption for every message below n. -/
theorem decrypt_encrypt {p q e d m : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q)
    (hdp : e * d % (p - 1) = 1 % (p - 1)) (hdq : e * d % (q - 1) = 1 % (q - 1)) (pos : 0 < e * d) (hm : m < p * q) :
    (ep ⟨p * q, e⟩ m).bind (dp (.exponent (p * q) d)) = some m := by
  simp only [ep, hm, ite_true, Option.bind_some, dp, PrivateKey.modulus, Nat.powMod_def]
  have hc : m ^ e % (p * q) < p * q := Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)
  rw [ite_eq_left hc, ← Nat.pow_mod, ← Nat.pow_mul]
  congr 1
  have modp := pow_exponent_mod hp hdp pos (m := m)
  have modq := pow_exponent_mod hq hdq pos (m := m)
  have coprime := coprime_of_ne hp hq ne
  -- m^(e d) - m is a multiple of p and of q, so of p q.
  have le : m ≤ m ^ (e * d) := by
    rcases Nat.eq_zero_or_pos m with zero | pos'
    · simp [zero]
    · exact Nat.le_self_pow (by omega) m
  have both : p * q ∣ m ^ (e * d) - m := Nat.Coprime.mul_dvd_of_dvd_of_dvd coprime
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modp))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modq))
  have := Nat.mod_eq_zero_of_dvd both
  rw [show m ^ (e * d) = m ^ (e * d) - m + m by omega, Nat.add_mod, this, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]

/-- What `inverse?` gives is an inverse. -/
theorem inverse?_spec {a m x : Nat} (h : inverse? a m = some x) : 1 < m ∧ a * x % m = 1 := by
  unfold inverse? at h
  dsimp only at h
  split at h
  · next ok => simp only [Option.some.injEq] at h; subst h; exact ok
  · simp at h

/-- Two numbers below p q with the same remainders by p and by q, which have no common divisor, are the same. -/
theorem eq_of_mod_eq {p q a b : Nat} (coprime : Nat.Coprime p q) (ha : a < p * q) (hb : b < p * q)
    (modp : a % p = b % p) (modq : a % q = b % q) : a = b := by
  have key : ∀ {a b : Nat}, a < p * q → a % p = b % p → a % q = b % q → b ≤ a → a = b := by
    intro a b ha modp modq le
    have both : p * q ∣ a - b := Nat.Coprime.mul_dvd_of_dvd_of_dvd coprime
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modp))
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq modq))
    have := Nat.eq_zero_of_dvd_of_lt both (by omega)
    omega
  rcases Nat.le_total b a with le | le
  · exact key ha modp modq le
  · exact (key hb modp.symm modq.symm le).symm

/-- The two last steps of the CRT (5.1.2, steps 2.b.iii and iv) give the number below p q that is m₁ modulo p and m₂ modulo q. -/
theorem crt_combine {p q qInv m : Nat} (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q) (hm : m < p * q)
    (inv : q * qInv % p = 1) :
    m % q + q * (((m % p + p - m % q % p) * qInv) % p) = m := by
  have m2 := Nat.mod_lt m hq
  have h := Nat.mod_lt ((m % p + p - m % q % p) * qInv) hp
  generalize hX : m % p + p - m % q % p = X at h ⊢
  refine eq_of_mod_eq coprime ?_ hm ?_ ?_
  · calc m % q + q * (X * qInv % p) < q + q * (X * qInv % p) := by omega
      _ = q * (X * qInv % p + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ q * p := Nat.mul_le_mul_left q h
      _ = p * q := Nat.mul_comm q p
  · -- q (X qInv) is X modulo p.
    have mul : q * (X * qInv % p) % p = X % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show q * (X * qInv) = X * (q * qInv) by
        rw [← Nat.mul_assoc, Nat.mul_comm q X, Nat.mul_assoc], Nat.mul_mod, inv, Nat.mul_one, Nat.mod_mod]
    have le := Nat.mod_lt (m % q) hp
    rw [Nat.add_mod, mul, ← hX, Nat.add_mod_mod, show m % q % p + (m % p + p - m % q % p) = m % p + p by omega,
      Nat.add_mod_right, Nat.mod_mod]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Modulo a prime p, the exponent counts modulo p - 1, unless that makes it 0. -/
theorem pow_reduce {p c d : Nat} (hp : Prime p) (pos : 0 < d % (p - 1)) : c ^ (d % (p - 1)) % p = c ^ d % p := by
  have whole := Nat.div_add_mod d (p - 1)
  generalize d % (p - 1) = r at pos whole ⊢
  generalize d / (p - 1) = j at whole
  subst whole
  by_cases dvd : p ∣ c
  · have zero {i : Nat} (h : 0 < i) : c ^ i % p = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd (by have := Nat.pow_dvd_pow c h; rwa [Nat.pow_one] at this))
    rw [zero pos, zero (by omega)]
  · rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (c ^ (p - 1)), hp.pow_sub_one_mod dvd, Nat.one_pow,
      Nat.mod_eq_of_lt (show 1 < p from hp.two_le), Nat.one_mul, Nat.mod_mod]

/-- What `ofPrimes` gives: n = p q, and an exponent d with e d ≡ 1 modulo p - 1 and q - 1. -/
theorem ofPrimes_spec {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (h : ofPrimes p q e = some (k, d, key)) :
    p ≠ q ∧ 3 ≤ p ∧ 3 ≤ q ∧ k = ⟨p * q, e⟩ ∧ 0 < e * d ∧ e * d % (p - 1) = 1 % (p - 1) ∧ e * d % (q - 1) = 1 % (q - 1) ∧
      ∃ qInv, q * qInv % p = 1 ∧ key = .crt p q (d % (p - 1)) (d % (q - 1)) qInv [] := by
  unfold ofPrimes at h
  split at h
  · simp at h
  next ok =>
  obtain ⟨d', hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨qInv, hi, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have ⟨_, one⟩ := inverse?_spec hd
  have ⟨_, inv⟩ := inverse?_spec hi
  exact ⟨fun same => ok (Or.inl same), by omega, by omega, rfl,
    Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.zero_mod] at one; omega,
    by rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left (p - 1) (q - 1)), ← carmichael, one],
    by rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right (p - 1) (q - 1)), ← carmichael, one], qInv, inv, rfl⟩

/-- An exponent that has an inverse modulo r - 1 is not 0 modulo r - 1. -/
theorem part_pos {r e d : Nat} (three : 3 ≤ r) (h : e * d % (r - 1) = 1 % (r - 1)) : 0 < d % (r - 1) :=
  Nat.pos_of_ne_zero fun zero => by
    rw [Nat.mul_mod, zero, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- **The two forms of a private key compute the same.** For two primes, RSADP with the primes, by the CRT (5.1.2, step 2.b), gives
what it gives with d (step 2.a), for every number (spec 063 FR5). -/
theorem dp_ofPrimes {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (c : Nat) : dp key c = dp (.exponent k.n d) c := by
  obtain ⟨ne, hp3, hq3, rfl, _, hdp, hdq, qInv, inv, rfl⟩ := ofPrimes_spec h
  simp only [dp, PrivateKey.modulus, List.foldl_nil, crtRest, Nat.powMod_def]
  split
  · have hm : c ^ d % (p * q) < p * q := Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)
    have m1 : c ^ (d % (p - 1)) % p = c ^ d % (p * q) % p := by
      rw [pow_reduce hp (part_pos hp3 hdp), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q)]
    have m2 : c ^ (d % (q - 1)) % q = c ^ d % (p * q) % q := by
      rw [pow_reduce hq (part_pos hq3 hdq), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q p)]
    rw [m1, m2, crt_combine hp.pos hq.pos (coprime_of_ne hp hq ne) hm inv]
  · rfl

/-- **Decryption undoes encryption**, for the keys that `ofPrimes` makes of two primes and every message below n (5.1; spec 063
FR5). -/
theorem dp_ep {p q e d m : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hm : m < k.n) : (ep k m).bind (dp key) = some m := by
  rw [show dp key = dp (.exponent k.n d) from funext (dp_ofPrimes hp hq h)]
  obtain ⟨ne, _, _, rfl, pos, hdp, hdq, _⟩ := ofPrimes_spec h
  exact decrypt_encrypt hp hq ne hdp hdq pos hm

/-- **Verification undoes signing**, for the same keys: RSAVP1 opens what RSASP1 gives, for every message below n (5.2; spec 063
FR5). -/
theorem ep_dp {p q e d m : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hm : m < k.n) : (dp key m).bind (ep k) = some m := by
  rw [dp_ofPrimes hp hq h]
  obtain ⟨ne, _, _, rfl, pos, hdp, hdq, _⟩ := ofPrimes_spec h
  -- The two exponents change places: both primitives are the same power.
  have power (n x : Nat) : ep ⟨n, x⟩ = dp (.exponent n x) := rfl
  rw [← power, power (p * q) e]
  exact decrypt_encrypt hp hq ne (by rw [Nat.mul_comm, hdp]) (by rw [Nat.mul_comm, hdq]) (by rw [Nat.mul_comm]; exact pos) hm

end Crypto.Rsa
