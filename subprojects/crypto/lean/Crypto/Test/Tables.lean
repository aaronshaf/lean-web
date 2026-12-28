import Crypto.Hash.Function

/-!
# The constants of hash functions

Where a standard gives a table and also says how it is made, the library has the table, and the kernel computes here that it is
the one that is made so.
-/

namespace Crypto.Test.Tables

/-! ## MD4 and MD5 -/

/-- spec 063 FR5: the constants of MD4 "represent" the square roots of 2 and 3 (RFC 1320, 3.4): they are these times 2^30,
rounded down. -/
theorem md4_constants :
    (0x5a827999 ^ 2 ≤ 2 * 2 ^ 60 ∧ 2 * 2 ^ 60 < 0x5a82799a ^ 2) ∧ (0x6ed9eba1 ^ 2 ≤ 3 * 2 ^ 60 ∧ 3 * 2 ^ 60 < 0x6ed9eba2 ^ 2) := by
  decide

/-- The sum of the first `n + 1` terms of sin x = x - x^3/3! + x^5/5! - …, times (2n + 1)!. -/
def sineSum (x : Int) : (n : Nat) → Int
  | 0 => x
  | n + 1 => sineSum x n * ((2 * n + 2) * (2 * n + 3)) + (-1) ^ (n + 1) * x ^ (2 * n + 3)

/-- (2n + 1)! -/
def oddFactorial : (n : Nat) → Nat
  | 0 => 1
  | n + 1 => oddFactorial n * ((2 * n + 2) * (2 * n + 3))

/-- The integer part of 2^32 times the absolute value of that sum. -/
def sineConstant (x n : Nat) : Nat := 2 ^ 32 * (sineSum x n).natAbs / oddFactorial n

set_option maxRecDepth 100000 in
/-- spec 063 FR5: T[i] is "the integer part of 4294967296 times abs(sin(i))" (RFC 1321, 3.4). The terms of the sine's series
have alternating signs and, from the 32nd on for these `i`, get smaller, so the sine is between any two sums that follow each
other from there on. Those of 110 and of 111 terms have the same sign, so its absolute value is between theirs, and both give the
constant. -/
theorem md5_constants :
    (∀ i ∈ List.range 64, (sineSum (i + 1 : Nat) 109).sign = (sineSum (i + 1 : Nat) 110).sign) ∧
      Md5.constants.map UInt32.toNat = (List.range 64).map (fun i => sineConstant (i + 1) 109) ∧
      Md5.constants.map UInt32.toNat = (List.range 64).map (fun i => sineConstant (i + 1) 110) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## SHA-2 -/

/-- The prime numbers below a bound. -/
def primesBelow (bound : Nat) : List Nat :=
  (List.range bound).filter fun n => 2 ≤ n ∧ (List.range n).all fun d => d < 2 ∨ n % d ≠ 0

/-- Whether `k` is the first `bits` bits of the fractional part of a root of `n`: with some whole part below 8, it is that root
times 2^bits, rounded down. -/
def isFractionOfRoot (degree bits n k : Nat) : Bool :=
  k < 2 ^ bits ∧ (List.range 8).any fun whole =>
    let root := whole * 2 ^ bits + k
    root ^ degree ≤ n * 2 ^ (bits * degree) ∧ n * 2 ^ (bits * degree) < (root + 1) ^ degree

/-- Whether constants are those fractions for these prime numbers, one for each. -/
def areFractionsOfRoots (degree bits : Nat) (primes constants : List Nat) : Bool :=
  constants.length = primes.length ∧ (primes.zip constants).all fun (n, k) => isFractionOfRoot degree bits n k

/-- The words of a hash value, as numbers. -/
def numbers {W : Type} (value : W → Nat) (h : Sha2.State W) : List Nat := [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h].map value

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the constants of SHA-256 are "the first thirty-two bits of the fractional parts of the cube roots of the first
sixty-four prime numbers" (FIPS 180-4, 4.2.2). -/
theorem sha256_constants :
    areFractionsOfRoots 3 32 ((primesBelow 312).take 64) (Sha2.Words.k.map UInt32.toNat) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the constants of SHA-512 are the first 64 bits of those of the first 80 prime numbers (FIPS 180-4, 4.2.3). -/
theorem sha512_constants :
    areFractionsOfRoots 3 64 ((primesBelow 410).take 80) (Sha2.Words.k.map UInt64.toNat) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the initial hash values of SHA-256, SHA-512 and SHA-384 are the first bits of the fractional parts of the
square roots of the first eight prime numbers, and of the eight after them (FIPS 180-4, 5.3.3 to 5.3.5). -/
theorem sha2_initial_values :
    (areFractionsOfRoots 2 32 (primesBelow 20) (numbers UInt32.toNat Sha2.initial256) ∧
      areFractionsOfRoots 2 64 (primesBelow 20) (numbers UInt64.toNat Sha2.initial512) ∧
      areFractionsOfRoots 2 64 ((primesBelow 54).drop 8) (numbers UInt64.toNat Sha2.initial384)) := by decide +kernel

/-- The SHA-512/t IV Generation Function (FIPS 180-4, 5.3.6), on the name of the function. -/
def generatedInitial (name : String) : ByteArray :=
  let changed := fun w => w ^^^ 0xa5a5a5a5a5a5a5a5
  let h := Sha2.initial512
  Sha2.final ⟨changed h.a, changed h.b, changed h.c, changed h.d, changed h.e, changed h.f, changed h.g, changed h.h⟩
    ⟨name.toUTF8, 0⟩

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the initial hash values of SHA-512/224 and SHA-512/256 are what the generation function gives. -/
theorem sha512_t_initial_values :
    Sha2.initial512_224.bytes = generatedInitial "SHA-512/224" ∧
      Sha2.initial512_256.bytes = generatedInitial "SHA-512/256" := by decide +kernel

/-! ## SHA-3 -/

/-- The register of rc after `n` steps (FIPS 202, 3.2.5, Algorithm 5, step 3), with R[i] the bit of 2^i. -/
def register : (n : Nat) → Nat
  | 0 => 1
  | n + 1 =>
    let r := 2 * register n
    if r.testBit 8 then r % 256 ^^^ 0b1110001 else r

/-- The round constant of the round `i` (Algorithm 6, steps 2 and 3): the bit 2^j - 1 is rc(j + 7i). -/
def roundConstant (i : Nat) : Nat :=
  (List.range 7).foldl (fun rc j => rc + (register ((j + 7 * i) % 255) % 2) * 2 ^ (2 ^ j - 1)) 0

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the round constants of Keccak are those that Algorithms 5 and 6 give. -/
theorem round_constants : Sha3.roundConstants.map UInt64.toNat = (List.range 24).map roundConstant := by decide +kernel

/-- The lane at (x, y) of a state. -/
def lane (a : Sha3.State) (x y : Nat) : UInt64 :=
  let plane := match y with | 0 => a.y0 | 1 => a.y1 | 2 => a.y2 | 3 => a.y3 | _ => a.y4
  match x with | 0 => plane.x0 | 1 => plane.x1 | 2 => plane.x2 | 3 => plane.x3 | _ => plane.x4

/-- How far ρ rotates the lane at (x, y): (t + 1)(t + 2)/2 for the lane that the walk of Algorithm 2 comes to at `t`, and not at
all for the lane at (0, 0), which it does not come to. -/
def offset (x y : Nat) : Nat := go 24 0 (1, 0)
where
  go : (n t : Nat) → Nat × Nat → Nat
    | 0, _, _ => 0
    | n + 1, t, (x', y') => if x' = x ∧ y' = y then (t + 1) * (t + 2) / 2 % 64 else go n (t + 1) (y', (2 * x' + 3 * y') % 5)

/-- spec 063 FR5: after ρ and π, the lane at (x, y) is the one that was at ((x + 3y) mod 5, x), rotated by its offset
(FIPS 202, 3.2.2 and 3.2.3). -/
theorem rho_pi (a : Sha3.State) : ∀ x < 5, ∀ y < 5,
    lane a.rhoPi x y = rotl64 (lane a ((x + 3 * y) % 5) x) (offset ((x + 3 * y) % 5) x).toUInt64 := by
  have still (w : UInt64) : w = rotl64 w 0 := by
    apply UInt64.toBitVec_inj.mp; simp [rotl64]
  intro x hx y hy
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases ‹x = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;> rcases ‹y = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact still _

end Crypto.Test.Tables
