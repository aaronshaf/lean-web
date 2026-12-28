import Crypto.Lattice.MlKem

/-!
# What ML-KEM's algorithms do, for all inputs

- The transform is the one that FIPS 203, 4.3 defines (`ntt_eq`), it has the inverse that Algorithm 10 computes (`nttInverse_ntt`,
  `ntt_nttInverse`), and it turns products of R_q into products of T_q (`ntt_mul`).
- Decryption computes the message and a noise (`opened_eq`, `pkeDecrypt_eq`), and finds the message when the noise is small
  (`pkeDecrypt_pkeEncrypt`).
- So decapsulation gives the secret that encapsulation gave when the noise is small (`decaps_encaps_of_small`), and for every other
  ciphertext the implicit rejection (`decaps_rejects`).
- For all inputs, and not only for keys that key generation makes, there is a result exactly when the checks pass and the matrix can be
  sampled (`keyGen_isSome`, `encaps_isSome_iff`, `decaps_isSome_iff`).

The text has no bound for the noise that always holds: it gives the rate of failures (3.2).
-/

namespace Crypto.MlKem

open Lattice (concat extract_middle pack part part_concat poly_getElem poly_map poly_map_getElem poly_ofFn size_concat unpack)

/-! ## The transform -/

set_option maxRecDepth 100000 in
theorem zeta_table : Lattice.Table zeta 128 := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
theorem zeta_opposite : ∀ len ∈ [128, 64, 32, 16, 8, 4, 2], len ∈ Lattice.lengths ∧ Lattice.Opposite zeta len := by
  unfold Lattice.Opposite; decide +kernel

set_option maxRecDepth 100000 in
/-- The root of the last pass's block i is ζ^(2 BitRev_7(i) + 1). -/
theorem root_eq : ∀ i < 128, Lattice.root zeta 2 i = (17 : Field q) ^ (2 * bitRev7 i + 1) := by decide +kernel

/-- spec 063 FR7: **NTT(f) is what (4.12) and (4.13) define**: its numbers 2i and 2i + 1 are the coefficients of f modulo X² - ζ^(2
BitRev_7(i) + 1), for every f. -/
theorem ntt_eq (f : Poly) {i r : Nat} (hi : i < 128) (hr : r < 2) :
    (ntt f).at (2 * i + r) = Lattice.residue f 2 ((17 : Field q) ^ (2 * bitRev7 i + 1)) r := by
  have := (Lattice.residues_transform zeta_table f).1 (by decide) (2 * i + r) (by omega)
  rw [show (2 * i + r) / 2 = i by omega, show (2 * i + r) % 2 = r by omega, root_eq i hi] at this
  exact this

theorem two_pow_seven : (3303 : Field q) * 2 ^ 7 = 1 := by decide +kernel

/-- Without the last step of Algorithm 10 the inverse is one but for the factor 128. -/
theorem inverse_ntt (f : Poly) : Lattice.inverse zeta [2, 4, 8, 16, 32, 64, 128] (ntt f) = f.scale (2 ^ 7) :=
  Lattice.inverse_transform [128, 64, 32, 16, 8, 4, 2] zeta_opposite f

/-- spec 063 FR7: NTT⁻¹(NTT(f)) = f, for every f. -/
theorem nttInverse_ntt (f : Poly) : nttInverse (ntt f) = f := by
  rw [nttInverse, inverse_ntt, Lattice.Poly.scale_scale, two_pow_seven, Lattice.Poly.scale_one]

/-- spec 063 FR7: NTT(NTT⁻¹(f)) = f, for every f. -/
theorem ntt_nttInverse (f : Poly) : ntt (nttInverse f) = f := by
  have := Lattice.transform_inverse [128, 64, 32, 16, 8, 4, 2] zeta_opposite f
  unfold nttInverse ntt
  rw [Lattice.transform_scale zeta _ (fun len h => (zeta_opposite len h).1),
    show ([2, 4, 8, 16, 32, 64, 128] : List Nat) = [128, 64, 32, 16, 8, 4, 2].reverse from rfl, this, Lattice.Poly.scale_scale,
    show ([128, 64, 32, 16, 8, 4, 2] : List Nat).length = 7 from rfl, two_pow_seven, Lattice.Poly.scale_one]

set_option maxRecDepth 100000 in
theorem gamma_eq : ∀ i < 128, zeta i * zeta i * 17 = Lattice.root zeta 2 i := by decide +kernel

/-- A number of a product in T_q (Algorithms 11 and 12). -/
theorem at_multiply (f g : Poly) {j : Nat} (hj : j < 256) :
    (multiply f g).at j = if j % 2 = 0 then f.at j * g.at j + f.at (j + 1) * g.at (j + 1) * Lattice.root zeta 2 (j / 2)
      else f.at (j - 1) * g.at j + f.at j * g.at (j - 1) := by
  rw [multiply, Lattice.Poly.at_ofFn _ _ hj]
  dsimp only
  rw [gamma_eq _ (by omega)]
  by_cases even : j % 2 = 0
  · rw [ite_eq_left even, ite_eq_left even, show 2 * (j / 2) = j by omega]
  · rw [ite_eq_right even, ite_eq_right even, show 2 * (j / 2) = j - 1 by omega, show j - 1 + 1 = j by omega]

theorem multiplies : Lattice.Multiplies zeta 2 multiply where
  add a b c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.Poly.at_add (multiply a c) _ _ hj, at_multiply _ _ hj, at_multiply _ _ hj]
    by_cases even : j % 2 = 0
    · rw [ite_eq_left even, ite_eq_left even, ite_eq_left even, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ (by omega)]; grind
    · rw [ite_eq_right even, ite_eq_right even, ite_eq_right even, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ (by omega)]; grind
  scale x a c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.Poly.at_scale _ (multiply a c) _ hj, at_multiply _ _ hj]
    by_cases even : j % 2 = 0
    · rw [ite_eq_left even, ite_eq_left even, Lattice.Poly.at_scale _ _ _ hj, Lattice.Poly.at_scale _ _ _ (by omega)]; grind
    · rw [ite_eq_right even, ite_eq_right even, Lattice.Poly.at_scale _ _ _ hj, Lattice.Poly.at_scale _ _ _ (by omega)]; grind
  step a c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.step, Lattice.step, Lattice.Poly.at_ofFn _ _ hj, Lattice.Poly.at_ofFn _ _ hj]
    by_cases even : j % 2 = 0
    · rw [ite_eq_left even, ite_eq_left even, Lattice.Poly.at_ofFn _ _ (by omega : j + 1 < 256)]
      rw [ite_eq_left even, ite_eq_right (by dsimp only; omega), at_multiply _ _ (by omega : j + 2 - 1 < 256), ite_eq_right (by omega)]
      simp only [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel]
      grind
    · rw [ite_eq_right even, ite_eq_right even, Lattice.Poly.at_ofFn _ _ (by omega : j - 1 < 256)]
      rw [ite_eq_right even, ite_eq_left (by dsimp only; omega), at_multiply _ _ (by omega : j - 1 < 256), ite_eq_left (by omega)]
      simp only [show j - 1 + 2 - 1 = j by omega, show j - 1 + 1 = j by omega, show (j - 1) / 2 = j / 2 by omega]
      grind
  one c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.Poly.at_ofFn _ _ hj]
    by_cases even : j % 2 = 0
    · rw [ite_eq_left even, Lattice.Poly.at_ofFn _ _ (by omega : j + 1 < 256), ite_eq_left even, ite_eq_right (by dsimp only; omega)]; grind
    · rw [ite_eq_right even, Lattice.Poly.at_ofFn _ _ (by omega : j - 1 < 256), ite_eq_right even, ite_eq_left (by dsimp only; omega)]; grind

/-- spec 063 FR7: **NTT(f · g) = NTT(f) ∘ NTT(g)** for all f and g (4.9), with the product of R_q. -/
theorem ntt_mul (f g : Poly) : ntt (f.mul g) = multiply (ntt f) (ntt g) :=
  Lattice.transform_mul (fun len h => (zeta_opposite len h).1) (by decide) ((Lattice.powers zeta_table).1 (by decide))
    (fun f => (Lattice.residues_transform zeta_table f).1 (by decide)) multiplies f g

/-! ## The algebra of T_q -/

theorem multiply_comm (a b : Poly) : multiply a b = multiply b a := Lattice.Poly.ext_at fun j hj => by
  rw [at_multiply _ _ hj, at_multiply _ _ hj]; split <;> grind

theorem multiply_assoc (a b c : Poly) : multiply (multiply a b) c = multiply a (multiply b c) := Lattice.Poly.ext_at fun j hj => by
  rw [at_multiply _ _ hj, at_multiply _ _ hj, at_multiply _ _ hj, at_multiply _ _ hj]
  by_cases even : j % 2 = 0
  · rw [ite_eq_left even, ite_eq_left even, ite_eq_left even, ite_eq_left even, at_multiply _ _ (by omega : j + 1 < 256),
      at_multiply _ _ (by omega : j + 1 < 256), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
    grind
  · rw [ite_eq_right even, ite_eq_right even, ite_eq_right even, ite_eq_right even, at_multiply _ _ (by omega : j - 1 < 256),
      at_multiply _ _ (by omega : j - 1 < 256), ite_eq_left (by omega), ite_eq_left (by omega), show j - 1 + 1 = j by omega,
      show (j - 1) / 2 = j / 2 by omega]
    grind

theorem multiply_zero (a : Poly) : multiply a .zero = .zero := Lattice.Poly.ext_at fun j hj => by
  rw [at_multiply _ _ hj]; simp only [Lattice.Poly.at_zero]; split <;> grind

theorem multiply_add (a b c : Poly) : multiply a (b.add c) = (multiply a b).add (multiply a c) := by
  rw [multiply_comm, multiplies.add, multiply_comm b, multiply_comm c]

theorem multiply_sum (a : Poly) (n : Nat) (f : Nat → Poly) :
    multiply a (Lattice.Poly.sum n f) = Lattice.Poly.sum n fun i => multiply a (f i) := by
  induction n with
  | zero => exact multiply_zero a
  | succ n ih => rw [Lattice.Poly.sum, Lattice.Poly.sum, multiply_add, ih]

theorem sum_multiply (n : Nat) (f : Nat → Poly) (a : Poly) :
    multiply (Lattice.Poly.sum n f) a = Lattice.Poly.sum n fun i => multiply (f i) a := by
  rw [multiply_comm, multiply_sum]; exact Lattice.Poly.sum_congr fun i => multiply_comm _ _

theorem ntt_add (f g : Poly) : ntt (f.add g) = (ntt f).add (ntt g) := Lattice.transform_add zeta _ (fun len h => (zeta_opposite len h).1) f g

/-- NTT⁻¹ is linear, as the inverse of a map that is. -/
theorem nttInverse_add (f g : Poly) : nttInverse (f.add g) = (nttInverse f).add (nttInverse g) := by
  rw [← nttInverse_ntt ((nttInverse f).add (nttInverse g)), ntt_add, ntt_nttInverse, ntt_nttInverse]

theorem ntt_sum (n : Nat) (f : Nat → Poly) : ntt (Lattice.Poly.sum n f) = Lattice.Poly.sum n fun i => ntt (f i) :=
  Lattice.transform_sum zeta _ (fun len h => (zeta_opposite len h).1) n f

/-- NTT⁻¹(Σ NTT(f[i]) ∘ NTT(g[i])) = Σ f[i] · g[i]. -/
theorem nttInverse_sum (n : Nat) (f g : Nat → Poly) :
    nttInverse (Lattice.Poly.sum n fun i => multiply (ntt (f i)) (ntt (g i))) = Lattice.Poly.sum n fun i => (f i).mul (g i) := by
  rw [← nttInverse_ntt (Lattice.Poly.sum n fun i => (f i).mul (g i)), ntt_sum]
  exact congrArg _ (Lattice.Poly.sum_congr fun i => (ntt_mul _ _).symm)

/-! ## Decryption finds the message and a noise -/

/-- The product of two vectors of R_q. -/
def product {k : Nat} (a b : Vector Poly k) : Poly := Lattice.Poly.sum k fun i => (a.poly i).mul (b.poly i)

/-- The sum and the difference of two vectors. -/
def plus {k : Nat} (a b : Vector Poly k) : Vector Poly k := Vector.ofFn fun i => a[i].add b[i]
def minus {k : Nat} (a b : Vector Poly k) : Vector Poly k := Vector.ofFn fun i => a[i].sub b[i]

/-- The noise that decryption finds beside the message, for a ciphertext (u', v') that was rounded (3.2):
eᵀ y + e₂ + (v' - v) - sᵀ (e₁ + (u' - u)). -/
def noise {k : Nat} (A : Vector (Vector Poly k) k) (s e y e1 u' : Vector Poly k) (e2 mu v' : Poly) : Poly :=
  (((product e y).add e2).add (v'.sub (masked (publicVector A s e) y e2 mu))).sub
    (product s (plus e1 (minus u' (hidden A y e1))))

/-- A product of vectors through the transform. -/
theorem nttInverse_dot {k : Nat} (a b : Vector Poly k) : nttInverse (dot (a.map ntt) (b.map ntt)) = product a b := by
  rw [dot, product, ← nttInverse_sum]
  exact congrArg _ (Lattice.Poly.sum_congr_lt fun i hi => by rw [poly_map _ _ hi, poly_map _ _ hi])

/-- What stands in u before e₁ is added. -/
def lifted {k : Nat} (A : Vector (Vector Poly k) k) (y : Vector Poly k) : Vector Poly k :=
  Vector.ofFn fun i => nttInverse (dot (A.map (·[i])) (y.map ntt))

/-- t̂ᵀ ∘ ŷ is eᵀ y + sᵀ NTT⁻¹(Âᵀ ∘ ŷ), as t̂ is Â ∘ ŝ + ê. -/
theorem nttInverse_public {k : Nat} (A : Vector (Vector Poly k) k) (s e y : Vector Poly k) :
    nttInverse (dot (publicVector A s e) (y.map ntt)) = (product e y).add (product s (lifted A y)) := by
  -- Â[i, j], and zero outside.
  let entry := fun i j : Nat => if h : i < k then (A[i]).poly j else Lattice.Poly.zero
  have row (i : Nat) (hi : i < k) : (publicVector A s e).poly i =
      (Lattice.Poly.sum k fun j => multiply (entry i j) (ntt (s.poly j))).add (ntt (e.poly i)) := by
    have inner : dot A[i] (s.map ntt) = Lattice.Poly.sum k fun j => multiply (entry i j) (ntt (s.poly j)) := by
      refine Lattice.Poly.sum_congr_lt fun j hj => ?_
      rw [poly_map _ _ hj]
      simp only [entry, hi, dite_true]
    rw [publicVector, poly_ofFn _ hi, poly_getElem e hi, ← inner]
    rfl
  have column (j : Nat) (hj : j < k) : ntt ((lifted A y).poly j) = Lattice.Poly.sum k fun i => multiply (entry i j) (ntt (y.poly i)) := by
    rw [lifted, poly_ofFn _ hj, ntt_nttInverse, dot]
    refine Lattice.Poly.sum_congr_lt fun i hi => ?_
    rw [poly_map_getElem _ _ hi, poly_map _ _ hi]
    simp only [entry, hi, dite_true, poly_getElem A[i] hj]
    rfl
  have double : dot (publicVector A s e) (y.map ntt) =
      (Lattice.Poly.sum k fun i => multiply (ntt (e.poly i)) (ntt (y.poly i))).add
        (Lattice.Poly.sum k fun j => multiply (ntt (s.poly j)) (ntt ((lifted A y).poly j))) := by
    have terms : dot (publicVector A s e) (y.map ntt) = Lattice.Poly.sum k fun i =>
        (Lattice.Poly.sum k fun j => multiply (ntt (s.poly j)) (multiply (entry i j) (ntt (y.poly i)))).add
          (multiply (ntt (e.poly i)) (ntt (y.poly i))) := by
      refine Lattice.Poly.sum_congr_lt fun i hi => ?_
      have moved : (Lattice.Poly.sum k fun j => multiply (multiply (entry i j) (ntt (s.poly j))) (ntt (y.poly i))) =
          Lattice.Poly.sum k fun j => multiply (ntt (s.poly j)) (multiply (entry i j) (ntt (y.poly i))) :=
        Lattice.Poly.sum_congr fun j => by rw [multiply_comm (entry i j), multiply_assoc]
      rw [row i hi, poly_map _ _ hi, multiplies.add, sum_multiply, moved]
    rw [terms, Lattice.Poly.sum_add, Lattice.Poly.sum_exchange, Lattice.Poly.add_comm]
    refine congrArg _ (Lattice.Poly.sum_congr_lt fun j hj => ?_)
    rw [column j hj, multiply_sum]
  rw [double, nttInverse_add, nttInverse_sum, nttInverse_sum]
  rfl

/-- The product in R_q is linear in its second factor, as the one in T_q is. -/
theorem mul_add (a b c : Poly) : a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  rw [← nttInverse_ntt (a.mul (b.add c)), ntt_mul, ntt_add, multiply_add, nttInverse_add, ← ntt_mul, ← ntt_mul, nttInverse_ntt,
    nttInverse_ntt]

theorem product_add {k : Nat} (a b c : Vector Poly k) :
    product a (plus b c) = (product a b).add (product a c) := by
  rw [product, product, product, ← Lattice.Poly.sum_add]
  refine Lattice.Poly.sum_congr_lt fun i hi => ?_
  rw [plus, poly_ofFn _ hi, ← mul_add, poly_getElem b hi, poly_getElem c hi]
  rfl

/-- **What decryption computes is the message's polynomial and the noise**, whatever the matrix, the secrets and the errors are, and
to whatever ciphertext u and v were rounded (5.3; spec 063 FR5): Â drops out. -/
theorem opened_eq {k : Nat} (A : Vector (Vector Poly k) k) (s e y e1 u' : Vector Poly k) (e2 mu v' : Poly) :
    opened (s.map ntt) u' v' = mu.add (noise A s e y e1 u' e2 mu v') := by
  -- u' is NTT⁻¹(Âᵀ ∘ ŷ) + e₁ + (u' - u).
  have split : u' = plus (lifted A y) (plus e1 (minus u' (hidden A y e1))) := by
    apply Vector.ext
    intro i hi
    refine Lattice.Poly.ext_at fun j hj => ?_
    simp only [plus, minus, hidden, lifted, Vector.getElem_ofFn, Fin.getElem_fin]
    rw [Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_sub _ _ _ hj, Lattice.Poly.at_add _ _ _ hj]
    grind
  have inner : product s u' = (product s (lifted A y)).add (product s (plus e1 (minus u' (hidden A y e1)))) := by
    rw [← product_add]; exact congrArg _ split
  rw [opened, nttInverse_dot, noise, masked, nttInverse_public]
  refine Lattice.Poly.ext_at fun j hj => ?_
  have inner := congrArg (Lattice.Poly.at · j) inner
  simp only [Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_sub _ _ _ hj] at inner ⊢
  grind

/-! ## Rounding -/

/-- For fewer than 6 bits the numbers are few. -/
theorem compress_decompress_small : ∀ d < 6, ∀ y < 2 ^ d, compress d (decompress d y) = y := by decide +kernel

/-- spec 063 FR7: compressing what was decompressed gives it back, for all numbers of fewer than 12 bits (4.2.1). -/
theorem compress_decompress {d y : Nat} (hd : d < 12) (hy : y < 2 ^ d) : compress d (decompress d y) = y := by
  by_cases small : d < 6
  · exact compress_decompress_small d small y hy
  · have cases : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases cases with h | h | h | h | h | h <;> subst h <;>
      simp only [compress, decompress, Field.val_natCast, show q = 3329 from rfl, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hy ⊢ <;>
      -- The decompressed number is below q, and within 1/2 of q / 2^d · y.
      rw [Nat.mod_eq_of_lt (b := 3329) (by omega), Nat.div_eq_of_lt_le (k := y) (by omega) (by omega), Nat.mod_eq_of_lt hy]

/-! ## Bytes -/

/-- What an encoded polynomial is decoded to (4.2.1). -/
theorem decode12_encode12 (f : Poly) : decode12 (encode12 f) = f := by
  rw [decode12, encode12, Lattice.unpack_pack fun x hx => by
    obtain ⟨y, _, rfl⟩ := Vector.mem_map.mp hx
    exact Nat.lt_trans y.lt (by decide)]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  exact Field.ext (by rw [Field.val_natCast, Nat.mod_eq_of_lt f[i].lt])

/-- A polynomial rounded to d bits a coefficient, as a ciphertext has it. -/
def rounded (d : Nat) (f : Poly) : Poly := f.map fun x => decompress d (compress d x)

theorem unpack_shorten (d : Nat) (f : Poly) : unpack d (shorten d f) = f.map (compress d) :=
  Lattice.unpack_pack fun x hx => by
    obtain ⟨y, _, rfl⟩ := Vector.mem_map.mp hx
    exact Nat.mod_lt _ (Nat.two_pow_pos d)

theorem lengthen_shorten (d : Nat) (f : Poly) : lengthen d (shorten d f) = rounded d f := by
  rw [lengthen, unpack_shorten]
  simp [rounded, Vector.map_map, Function.comp_def]

/-- And the other way round: bytes that are read as numbers of d bits and decompressed give the same bytes again. -/
theorem shorten_lengthen {d : Nat} (hd : d < 12) {B : ByteArray} (h : B.size = 32 * d) : shorten d (lengthen d B) = B := by
  have same : (lengthen d B).map (compress d) = unpack d B := by
    apply Vector.ext
    intro i hi
    simp only [lengthen, Vector.getElem_map]
    exact compress_decompress hd (Lattice.unpack_lt d B hi)
  rw [shorten, same]
  exact Lattice.pack_unpack h

/-- The four parts of a decapsulation key (Algorithm 16, step 3; Algorithm 18, steps 1 to 4). -/
theorem parts_of_key {a b c z : ByteArray} {k : Nat} (ha : a.size = 384 * k) (hb : b.size = 384 * k + 32) (hc : c.size = 32)
    (hz : z.size = 32) :
    (a ++ b ++ c ++ z).size = 768 * k + 96 ∧ (a ++ b ++ c ++ z).extract 0 (384 * k) = a ∧
      (a ++ b ++ c ++ z).extract (384 * k) (768 * k + 32) = b ∧ (a ++ b ++ c ++ z).extract (768 * k + 32) (768 * k + 64) = c := by
  refine ⟨by simp only [ByteArray.size_append]; omega, ?_, ?_, ?_⟩
  · rw [ByteArray.append_assoc, ByteArray.append_assoc]; exact ByteArray.extract_append_eq_left ha.symm
  · rw [ByteArray.append_assoc (a := a ++ b)]; exact extract_middle ha (by omega)
  · exact extract_middle (by rw [ByteArray.size_append]; omega) (by omega)

/-! ## Sizes -/

theorem size_G (s : ByteArray) : (G s).1.size = 32 ∧ (G s).2.size = 32 := by
  have : (Sha3.digest 64 s).size = 64 := Sha3.size_digest (by decide) _ _
  simp only [G, ByteArray.size_extract, this]; omega

theorem size_H (s : ByteArray) : (H s).size = 32 := Sha3.size_digest (by decide) _ _

theorem size_shorten (d : Nat) (f : Poly) : (shorten d f).size = 32 * d := Lattice.size_pack _ _

/-- The keys and ciphertexts have the lengths of Table 3. -/
theorem size_pkeKeyGen {P : Params} {d ek dk : ByteArray} (h : pkeKeyGen P d = some (ek, dk)) :
    ek.size = 384 * P.k + 32 ∧ dk.size = 384 * P.k := by
  unfold pkeKeyGen at h
  obtain ⟨A, _, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have all (v : Vector Poly P.k) : (concat (v.map encode12)).size = P.k * 384 :=
    size_concat _ fun b hb => by
      obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hb
      exact Lattice.size_pack 12 _
  have rho := (size_G (d.push P.k.toUInt8)).1
  simp only [G] at rho
  rw [ByteArray.size_append, all, all, rho, Nat.mul_comm]
  exact ⟨rfl, rfl⟩

theorem size_pkeEncrypt {P : Params} {ek m r c : ByteArray} (h : pkeEncrypt P ek m r = some c) : c.size = P.ciphertextSize := by
  unfold pkeEncrypt at h
  obtain ⟨A, _, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  rw [ByteArray.size_append, size_shorten, size_concat (n := 32 * P.du) _ fun b hb => by
    obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hb
    exact size_shorten _ _]
  unfold Params.ciphertextSize
  rw [Nat.mul_add, Nat.mul_comm P.k, Nat.mul_assoc]

/-! ## The message comes back -/

/-- The noise of the ciphertext that K-PKE makes of m with the random r, for the keys that d gives (Algorithms 13 to 15). -/
def noiseOf (P : Params) (d m r : ByteArray) : Option Poly :=
  (sampleMatrix P.k (G (d.push P.k.toUInt8)).1).map fun A =>
    let sigma := (G (d.push P.k.toUInt8)).2
    let s := sampleVector P.k P.eta1 sigma 0
    let e := sampleVector P.k P.eta1 sigma P.k
    let y := sampleVector P.k P.eta1 r 0
    let e1 := sampleVector P.k P.eta2 r P.k
    let e2 := samplePolyCbd P.eta2 (prf P.eta2 r (2 * P.k))
    let mu := lengthen 1 m
    noise A s e y e1 ((hidden A y e1).map (rounded P.du)) e2 mu (rounded P.dv (masked (publicVector A s e) y e2 mu))

/-- What key generation makes, by its parts. -/
theorem pkeKeyGen_eq {P : Params} {d ek dk : ByteArray} (h : pkeKeyGen P d = some (ek, dk)) :
    ∃ A, sampleMatrix P.k (G (d.push P.k.toUInt8)).1 = some A ∧
      ek = concat ((publicVector A (sampleVector P.k P.eta1 (G (d.push P.k.toUInt8)).2 0)
        (sampleVector P.k P.eta1 (G (d.push P.k.toUInt8)).2 P.k)).map encode12) ++ (G (d.push P.k.toUInt8)).1 ∧
      dk = concat (((sampleVector P.k P.eta1 (G (d.push P.k.toUInt8)).2 0).map ntt).map encode12) := by
  unfold pkeKeyGen at h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨A, hA, h.1.symm, h.2.symm⟩

theorem size_encoded {k : Nat} (v : Vector Poly k) : (concat (v.map encode12)).size = 384 * k := by
  rw [Nat.mul_comm]
  refine size_concat _ fun b hb => ?_
  obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hb
  exact Lattice.size_pack 12 _

/-- The polynomials of an encoded vector. -/
theorem part_encoded {k : Nat} (v : Vector Poly k) (rest : ByteArray) {i : Nat} (hi : i < k) :
    part (concat (v.map encode12) ++ rest) 384 i = encode12 v[i] := by
  rw [part_concat _ (fun b hb => by
    obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hb
    exact Lattice.size_pack 12 _) rest hi, Vector.getElem_map]

theorem decoded {k : Nat} (v : Vector Poly k) (rest : ByteArray) :
    (Vector.ofFn fun i : Fin k => decode12 (part (concat (v.map encode12) ++ rest) 384 i.val)) = v := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, part_encoded v rest hi, decode12_encode12]

/-- The matrix's seed is the end of the encapsulation key. -/
theorem seed_of_key {k : Nat} (v : Vector Poly k) {rho : ByteArray} (h : rho.size = 32) :
    (concat (v.map encode12) ++ rho).extract (384 * k) (384 * k + 32) = rho := by
  have := extract_middle (c := .empty) (size_encoded v) (show 384 * k + rho.size = 384 * k + 32 by rw [h])
  rwa [ByteArray.append_empty] at this

/-- **Decrypting an encryption gives the message's polynomial and the noise**, rounded to one bit a coefficient (Algorithms 13 to 15). -/
theorem pkeDecrypt_eq {P : Params} {d ek dk m r c : ByteArray} (keys : pkeKeyGen P d = some (ek, dk)) (sent : pkeEncrypt P ek m r = some c) :
    ∃ n, noiseOf P d m r = some n ∧ pkeDecrypt P dk c = shorten 1 ((lengthen 1 m).add n) := by
  obtain ⟨A, hA, rfl, rfl⟩ := pkeKeyGen_eq keys
  unfold pkeEncrypt at sent
  rw [seed_of_key _ (size_G _).1, decoded] at sent
  dsimp only at sent
  rw [hA] at sent
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at sent
  subst sent
  refine ⟨_, by rw [noiseOf, hA]; rfl, ?_⟩
  rw [pkeDecrypt, ← opened_eq]
  have secret := decoded ((sampleVector P.k P.eta1 (G (d.push P.k.toUInt8)).2 0).map ntt) .empty
  rw [ByteArray.append_empty] at secret
  dsimp only
  rw [secret]
  have sizes (v : Vector Poly P.k) : ∀ b ∈ v.map (shorten P.du), b.size = 32 * P.du := fun b hb => by
    obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hb
    exact size_shorten _ _
  congr 2
  · apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, part_concat _ (sizes _) _ hi, Vector.getElem_map, Vector.getElem_map, lengthen_shorten]
  · have whole := size_concat _ (sizes (hidden A (sampleVector P.k P.eta1 r 0) (sampleVector P.k P.eta2 r P.k)))
    have second := extract_middle (c := .empty) whole (show P.k * (32 * P.du) + (shorten P.dv (masked (publicVector A
        (sampleVector P.k P.eta1 (G (d.push P.k.toUInt8)).2 0) (sampleVector P.k P.eta1 (G (d.push P.k.toUInt8)).2 P.k))
        (sampleVector P.k P.eta1 r 0) (samplePolyCbd P.eta2 (prf P.eta2 r (2 * P.k))) (lengthen 1 m))).size = 32 * (P.du * P.k + P.dv) by
      rw [size_shorten, Nat.mul_add, Nat.mul_comm P.k, Nat.mul_assoc])
    rw [ByteArray.append_empty, Nat.mul_comm P.k] at second
    rw [second, lengthen_shorten]

/-- A noise that no coefficient of the message is lost in: from -832 to 831. A quarter of q is 832.25, and where the message has a 1,
its 1665 was rounded up. -/
def Small (n : Poly) : Prop := ∀ i < 256, (n.at i).val ≤ 831 ∨ q - 832 ≤ (n.at i).val

/-- One bit of the message with a small noise. -/
theorem compress_noise {b : Nat} (hb : b < 2) {x : Field q} (small : x.val ≤ 831 ∨ q - 832 ≤ x.val) :
    compress 1 (decompress 1 b + x) = b := by
  have hx := x.lt
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [compress, Field.val_add, show (decompress 1 0).val = 0 from rfl, show q = 3329 from rfl] at small hx ⊢
    omega
  · simp only [compress, Field.val_add, show (decompress 1 1).val = 1665 from rfl, show q = 3329 from rfl] at small hx ⊢
    omega

theorem at_lengthen (d : Nat) (B : ByteArray) {i : Nat} (hi : i < 256) : (lengthen d B).at i = decompress d (unpack d B)[i] := by
  rw [← Lattice.Poly.getElem_nat _ hi, lengthen, Vector.getElem_map]

/-- With a small noise the message is found. -/
theorem shorten_add {m : ByteArray} (hm : m.size = 32) {n : Poly} (small : Small n) : shorten 1 ((lengthen 1 m).add n) = m := by
  have each (i : Nat) (hi : i < 256) : compress 1 (((lengthen 1 m).add n).at i) = (unpack 1 m)[i] := by
    rw [Lattice.Poly.at_add _ _ _ hi, at_lengthen 1 m hi]
    exact compress_noise (Lattice.unpack_lt 1 m hi) (small i hi)
  have same : ((lengthen 1 m).add n).map (compress 1) = unpack 1 m :=
    Vector.ext fun i hi => by rw [Vector.getElem_map, Lattice.Poly.getElem_nat _ hi]; exact each i hi
  rw [shorten, same]
  exact Lattice.pack_unpack hm

/-- spec 063 FR5: **What is encrypted is decrypted when its noise is small** (5.3). -/
theorem pkeDecrypt_pkeEncrypt {P : Params} {d ek dk m r c : ByteArray} (keys : pkeKeyGen P d = some (ek, dk))
    (sent : pkeEncrypt P ek m r = some c) (hm : m.size = 32) (small : ∀ n, noiseOf P d m r = some n → Small n) : pkeDecrypt P dk c = m := by
  obtain ⟨n, hn, eq⟩ := pkeDecrypt_eq keys sent
  rw [eq, shorten_add hm (small n hn)]

/-! ## Encapsulation -/

/-- The parts of the keys that key generation makes (Algorithm 16), where decapsulation finds them (Algorithm 18, steps 1 to 4), and that the
decapsulation key passes the checks (7.3). -/
theorem keyGen_eq {P : Params} {d z ek dk : ByteArray} (h : keyGen P d z = some (ek, dk)) :
    pkeKeyGen P d = some (ek, dk.extract 0 (384 * P.k)) ∧ isDecapsulationKey P dk = true ∧
      dk.extract (384 * P.k) (768 * P.k + 32) = ek ∧ dk.extract (768 * P.k + 32) (768 * P.k + 64) = H ek ∧
      dk.extract (768 * P.k + 64) (768 * P.k + 96) = z := by
  unfold keyGen at h
  split at h
  · next sizes =>
    obtain ⟨⟨ek', dkPke⟩, made, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ekSize, dkSize⟩ := size_pkeKeyGen made
    obtain ⟨whole, first, second, third⟩ := parts_of_key dkSize ekSize (size_H ek') sizes.2
    have last : (dkPke ++ ek' ++ H ek' ++ z).extract (768 * P.k + 64) (768 * P.k + 96) = z := by
      have := extract_middle (a := dkPke ++ ek' ++ H ek') (b := z) (c := .empty) (i := 768 * P.k + 64) (j := 768 * P.k + 96)
        (by simp only [ByteArray.size_append, size_H]; omega) (by omega)
      rwa [ByteArray.append_empty] at this
    exact ⟨by rw [first]; exact made, by unfold isDecapsulationKey; rw [second, third, whole]; simp, second, third, last⟩
  · simp at h

/-- 384 bytes are an encoding exactly when their numbers of 12 bits are below q. -/
theorem encode12_decode12 {B : ByteArray} (h : B.size = 384) : encode12 (decode12 B) = B ↔ ∀ x ∈ unpack 12 B, x < q := by
  constructor
  · intro same x hx
    rw [← same, encode12, Lattice.unpack_pack fun x hx => by
      obtain ⟨y, _, rfl⟩ := Vector.mem_map.mp hx
      exact Nat.lt_trans y.lt (by decide)] at hx
    obtain ⟨y, _, rfl⟩ := Vector.mem_map.mp hx
    exact y.lt
  · intro small
    have : (decode12 B).map (·.val) = unpack 12 B := by
      apply Vector.ext
      intro i hi
      simp only [decode12, Vector.getElem_map, Field.val_natCast]
      exact Nat.mod_eq_of_lt (small _ (Vector.getElem_mem hi))
    rw [encode12, this]
    exact Lattice.pack_unpack h

/-- spec 063 FR15: **The checks of an encapsulation key** (7.2) are for its length and for numbers below q. -/
theorem isEncapsulationKey_iff {P : Params} {ek : ByteArray} :
    isEncapsulationKey P ek = true ↔ ek.size = 384 * P.k + 32 ∧ ∀ i < P.k, ∀ x ∈ unpack 12 (part ek 384 i), x < q := by
  rw [isEncapsulationKey, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro ⟨size, all⟩
    refine ⟨size, fun i hi => (encode12_decode12 ?_).mp (beq_iff_eq.mp (all i (List.mem_range.mpr hi)))⟩
    rw [part, ByteArray.size_extract, size]; omega
  · intro ⟨size, all⟩
    refine ⟨size, fun i hi => beq_iff_eq.mpr ((encode12_decode12 ?_).mpr (all i (List.mem_range.mp hi)))⟩
    have := List.mem_range.mp hi
    rw [part, ByteArray.size_extract, size]; omega

/-- What encapsulation gives, by its parts (Algorithms 17 and 20). -/
theorem encaps_eq {P : Params} {ek m K c : ByteArray} : encaps P ek m = some (K, c) ↔
    (isEncapsulationKey P ek = true ∧ m.size = 32) ∧ pkeEncrypt P ek m (G (m ++ H ek)).2 = some c ∧ K = (G (m ++ H ek)).1 := by
  unfold encaps
  constructor
  · intro h
    split at h
    · next valid =>
      obtain ⟨c', encrypted, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨valid, h.2 ▸ encrypted, h.1.symm⟩
    · simp at h
  · intro ⟨valid, encrypted, secret⟩
    rw [ite_eq_left valid]
    dsimp only
    rw [encrypted, secret]
    rfl

/-- spec 063 FR15: **Encapsulation gives a result for every key that key generation makes** and every m of 32 bytes (7.2). -/
theorem encaps_isSome {P : Params} {d z ek dk m : ByteArray} (keys : keyGen P d z = some (ek, dk)) (hm : m.size = 32) :
    (encaps P ek m).isSome := by
  obtain ⟨made, _⟩ := keyGen_eq keys
  have size := (size_pkeKeyGen made).1
  obtain ⟨A, hA, eq, _⟩ := pkeKeyGen_eq made
  have valid : isEncapsulationKey P ek = true := by
    rw [isEncapsulationKey, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨size, fun i hi => ?_⟩
    rw [beq_iff_eq, eq, part_encoded _ _ (List.mem_range.mp hi), decode12_encode12]
  have encrypted (r : ByteArray) : ∃ c, pkeEncrypt P ek m r = some c := by
    unfold pkeEncrypt
    dsimp only
    rw [eq, seed_of_key _ (size_G _).1, hA]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := encrypted (G (m ++ H ek)).2
  exact Option.isSome_iff_exists.mpr ⟨_, encaps_eq.mpr ⟨⟨valid, hm⟩, hc, rfl⟩⟩

/-- **What is encapsulated is decapsulated, but for a failure of decryption** (6.3; spec 063 FR5): for keys that key generation makes, and the
secret K and ciphertext c that encapsulation makes of m, decapsulating c gives K when K-PKE's decryption of c gives m. -/
theorem decaps_encaps {P : Params} {d z ek dk m K c : ByteArray} (keys : keyGen P d z = some (ek, dk))
    (sent : encaps P ek m = some (K, c)) (decrypts : pkeDecrypt P (dk.extract 0 (384 * P.k)) c = m) : decaps P dk c = some K := by
  obtain ⟨_, valid, second, third, _⟩ := keyGen_eq keys
  obtain ⟨_, encrypted, rfl⟩ := encaps_eq.mp sent
  unfold decaps
  rw [ite_eq_left ⟨valid, size_pkeEncrypt encrypted⟩]
  dsimp only
  rw [decrypts, second, third, encrypted]
  simp

/-- spec 063 FR5: **Decapsulation gives the secret whenever the noise is small** (3.2, 6.3). The text gives the rates of decapsulation
failures, 2^-138.8, 2^-164.8 and 2^-174.8 (Table 1), under the heuristic assumption that the hashes are random functions: rates, and
not bounds. -/
theorem decaps_encaps_of_small {P : Params} {d z ek dk m K c : ByteArray} (keys : keyGen P d z = some (ek, dk))
    (sent : encaps P ek m = some (K, c)) (small : ∀ n, noiseOf P d m (G (m ++ H ek)).2 = some n → Small n) : decaps P dk c = some K := by
  obtain ⟨valid, encrypted, _⟩ := encaps_eq.mp sent
  exact decaps_encaps keys sent (pkeDecrypt_pkeEncrypt (keyGen_eq keys).1 encrypted valid.2 small)

/-! ## When there is a result -/

/-- K-PKE.Encrypt has a result exactly when its matrix can be sampled. -/
theorem pkeEncrypt_isSome {P : Params} {ek m r : ByteArray} :
    (pkeEncrypt P ek m r).isSome = (sampleMatrix P.k (ek.extract (384 * P.k) (384 * P.k + 32))).isSome := by
  unfold pkeEncrypt; dsimp only; cases sampleMatrix P.k (ek.extract (384 * P.k) (384 * P.k + 32)) <;> rfl

/-- spec 063 FR15: **key generation has a result exactly when d and z have 32 bytes**, and the matrix can be sampled, which takes at most
2^64 blocks of SHAKE128 for each polynomial (`Lattice.sample`). -/
theorem keyGen_isSome {P : Params} {d z : ByteArray} : (keyGen P d z).isSome = true ↔
    (d.size = 32 ∧ z.size = 32) ∧ (sampleMatrix P.k (G (d.push P.k.toUInt8)).1).isSome = true := by
  unfold keyGen pkeKeyGen
  by_cases sizes : d.size = 32 ∧ z.size = 32
  · rw [ite_eq_left sizes]; dsimp only; cases sampleMatrix P.k (G (d.push P.k.toUInt8)).1 <;> simp [sizes]
  · rw [ite_eq_right sizes]; simp [sizes]

/-- spec 063 FR15: **encapsulation has a result exactly when the key passes the checks of 7.2 and m has 32 bytes**, for every key, and the
matrix can be sampled. -/
theorem encaps_isSome_iff {P : Params} {ek m : ByteArray} : (encaps P ek m).isSome = true ↔
    (isEncapsulationKey P ek = true ∧ m.size = 32) ∧ (sampleMatrix P.k (ek.extract (384 * P.k) (384 * P.k + 32))).isSome = true := by
  unfold encaps
  by_cases valid : isEncapsulationKey P ek = true ∧ m.size = 32
  · rw [ite_eq_left valid, ← pkeEncrypt_isSome (m := m) (r := (G (m ++ H ek)).2)]
    dsimp only
    cases pkeEncrypt P ek m (G (m ++ H ek)).2 <;> simp [valid]
  · rw [ite_eq_right valid]; simp [valid]

/-- spec 063 FR15: **decapsulation has a result exactly when the key and the ciphertext pass the checks of 7.3**, for every key, and the
matrix can be sampled: the text asks no more of the encapsulation key in it. -/
theorem decaps_isSome_iff {P : Params} {dk c : ByteArray} : (decaps P dk c).isSome = true ↔
    (isDecapsulationKey P dk = true ∧ c.size = P.ciphertextSize) ∧
      (sampleMatrix P.k ((dk.extract (384 * P.k) (768 * P.k + 32)).extract (384 * P.k) (384 * P.k + 32))).isSome = true := by
  unfold decaps
  by_cases valid : isDecapsulationKey P dk = true ∧ c.size = P.ciphertextSize
  · rw [ite_eq_left valid]
    dsimp only
    rw [← pkeEncrypt_isSome (m := pkeDecrypt P (dk.extract 0 (384 * P.k)) c)
      (r := (G (pkeDecrypt P (dk.extract 0 (384 * P.k)) c ++ dk.extract (768 * P.k + 32) (768 * P.k + 64))).2)]
    cases pkeEncrypt P (dk.extract (384 * P.k) (768 * P.k + 32)) (pkeDecrypt P (dk.extract 0 (384 * P.k)) c)
      (G (pkeDecrypt P (dk.extract 0 (384 * P.k)) c ++ dk.extract (768 * P.k + 32) (768 * P.k + 64))).2 <;> simp [valid]
  · rw [ite_eq_right valid]; simp [valid]

/-- spec 063 FR15: **Every other ciphertext gives the implicit rejection** (Algorithm 18, steps 7 to 11): a ciphertext of the right
length that encapsulation gives for no m, or only for one that decryption does not find, decapsulates to J(z ‖ c). -/
theorem decaps_rejects {P : Params} {d z ek dk c : ByteArray} (keys : keyGen P d z = some (ek, dk)) (hc : c.size = P.ciphertextSize)
    (none_ : ∀ m K, encaps P ek m = some (K, c) → pkeDecrypt P (dk.extract 0 (384 * P.k)) c ≠ m) : decaps P dk c = some (J (z ++ c)) := by
  obtain ⟨_, valid, second, third, last⟩ := keyGen_eq keys
  have found : (pkeDecrypt P (dk.extract 0 (384 * P.k)) c).size = 32 := size_shorten 1 _
  obtain ⟨⟨K, again⟩, sent⟩ := Option.isSome_iff_exists.mp (encaps_isSome keys found)
  obtain ⟨_, encrypted, _⟩ := encaps_eq.mp sent
  have differs : ¬c = again := by rintro rfl; exact none_ _ K sent rfl
  unfold decaps
  rw [ite_eq_left ⟨valid, hc⟩]
  dsimp only
  rw [second, third, last, encrypted]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, ite_eq_right differs]

/-- One bit of the message with a noise: it comes back exactly when the noise does not carry it past a quarter of q. -/
theorem compress_noise_iff {b : Nat} (hb : b < 2) (x : Field q) :
    compress 1 (decompress 1 b + x) = b ↔ x.val + b ≤ 832 ∨ q - 832 ≤ x.val := by
  have hx := x.lt
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [compress, Field.val_add, show (decompress 1 0).val = 0 from rfl, show q = 3329 from rfl] at hx ⊢; omega
  · simp only [compress, Field.val_add, show (decompress 1 1).val = 1665 from rfl, show q = 3329 from rfl] at hx ⊢; omega

/-- spec 063 FR5: **exactly when decryption finds the message**: when each coefficient of the noise, with the message's bit, stays below a
quarter of q. A noise of 832 still loses no bit 0. -/
theorem pkeDecrypt_iff {P : Params} {d ek dk m r c : ByteArray} (keys : pkeKeyGen P d = some (ek, dk))
    (sent : pkeEncrypt P ek m r = some c) (hm : m.size = 32) : pkeDecrypt P dk c = m ↔
      ∃ n, noiseOf P d m r = some n ∧ ∀ i (hi : i < 256), (n.at i).val + (unpack 1 m)[i] ≤ 832 ∨ q - 832 ≤ (n.at i).val := by
  obtain ⟨n, hn, eq⟩ := pkeDecrypt_eq keys sent
  have bits (i : Nat) (hi : i < 256) : (((lengthen 1 m).add n).map (compress 1))[i] = (unpack 1 m)[i] ↔
      (n.at i).val + (unpack 1 m)[i] ≤ 832 ∨ q - 832 ≤ (n.at i).val := by
    rw [Vector.getElem_map, Lattice.Poly.getElem_nat _ hi, Lattice.Poly.at_add _ _ _ hi, at_lengthen 1 m hi]
    exact compress_noise_iff (Lattice.unpack_lt 1 m hi) _
  rw [eq]
  constructor
  · intro same
    exact ⟨n, hn, fun i hi => (bits i hi).mp (by rw [← unpack_shorten, same])⟩
  · rintro ⟨n', hn', small⟩
    obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
    rw [shorten, show ((lengthen 1 m).add n).map (compress 1) = unpack 1 m from Vector.ext fun i hi => (bits i hi).mpr (small i hi)]
    exact Lattice.pack_unpack hm

/-! ## Whether a result is one that some random value gives -/

/-- spec 063 FR14: where `isEncapsulation` says yes, some m gives the secret and the ciphertext. -/
theorem isEncapsulation_sound {P : Params} {d z ek dk K c : ByteArray} (keys : keyGen P d z = some (ek, dk))
    (h : isEncapsulation P dk K c = true) : ∃ m, encaps P ek m = some (K, c) := by
  rw [isEncapsulation, beq_iff_eq] at h
  exact ⟨_, (keyGen_eq keys).2.2.1 ▸ h⟩

/-- spec 063 FR14: where some m gives them, it says yes, but for a failure of decryption. -/
theorem isEncapsulation_complete {P : Params} {d z ek dk m K c : ByteArray} (keys : keyGen P d z = some (ek, dk))
    (sent : encaps P ek m = some (K, c)) (decrypts : pkeDecrypt P (dk.extract 0 (384 * P.k)) c = m) : isEncapsulation P dk K c = true := by
  rw [isEncapsulation, beq_iff_eq, (keyGen_eq keys).2.2.1, decrypts, sent]

end Crypto.MlKem
