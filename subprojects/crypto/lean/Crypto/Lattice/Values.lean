import Crypto.Lattice.MlDsa

/-!
# The transform of ML-DSA

It is the one that FIPS 204, 7.5 defines: the values of a polynomial at the roots of X^256 + 1 (`ntt_eq`). Algorithm 42 computes its
inverse, and it turns products of R_q into products of T_q (`ntt_mul`).
-/

namespace Crypto.MlDsa

open Lattice (all? concat pack part unpack)

/-! ## The transform -/

/-- The table by its powers, which the kernel computes sooner than it looks them up. -/
def power (i : Nat) : Field q := (1753 : Field q) ^ bitRev8 i

theorem zeta_eq {i : Nat} (hi : i < 256) : zeta i = power i := Lattice.Poly.at_ofFn _ _ hi

theorem powers_square : ∀ m < 256, 2 ≤ m → power m * power m = if m % 2 = 0 then power (m / 2) else -power (m / 2) := by decide +kernel

theorem zeta_table : Lattice.Table zeta 256 := by
  refine ⟨?_, fun m hm two => ?_⟩
  · rw [zeta_eq (by decide)]; decide +kernel
  · rw [zeta_eq hm, zeta_eq (by omega : m / 2 < 256)]; exact powers_square m hm two

theorem powers_opposite : ∀ len ∈ [128, 64, 32, 16, 8, 4, 2, 1], ∀ b < 128 / len, power (128 / len + b) * power (256 / len - 1 - b) = -1 := by
  decide +kernel

theorem zeta_opposite : ∀ len ∈ [128, 64, 32, 16, 8, 4, 2, 1], len ∈ Lattice.lengths ∧ Lattice.Opposite zeta len := by
  intro len hl
  refine ⟨hl, fun b hb => ?_⟩
  have inside : 128 / len + b < 256 ∧ 256 / len - 1 - b < 256 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [zeta_eq inside.1, zeta_eq inside.2]
  exact powers_opposite len hl b hb

theorem powers_last : ∀ i < 256, (if i % 2 = 0 then power (128 + i / 2) else -power (128 + i / 2)) = (1753 : Field q) ^ (2 * bitRev8 i + 1) := by
  decide +kernel

/-- The root of the last pass's block i is ζ_i = ζ^(2 BitRev_8(i) + 1). -/
theorem root_eq : ∀ i < 256, Lattice.root zeta 1 i = (1753 : Field q) ^ (2 * bitRev8 i + 1) := by
  intro i hi
  rw [Lattice.root, ite_eq_right (by decide), show 128 / 1 = 128 from rfl, zeta_eq (by omega : 128 + i / 2 < 256)]
  exact powers_last i hi

/-- w(x) = w_0 + w_1 x + … + w_255 x^255. -/
def eval (w : Poly) (x : Field q) : Field q := Lattice.total 256 fun i => w.at i * x ^ i

/-- spec 063 FR7: **NTT(w) is what (7.1) defines**: the values of w at ζ^(2 BitRev_8(i) + 1), for every w. -/
theorem ntt_eq (w : Poly) {i : Nat} (hi : i < 256) : (ntt w).at i = eval w ((1753 : Field q) ^ (2 * bitRev8 i + 1)) := by
  have := (Lattice.residues_transform zeta_table w).2 (by decide) i hi
  rw [Nat.div_one, Nat.mod_one, root_eq i hi] at this
  rw [ntt, this, Lattice.residue, eval]
  exact Lattice.total_congr fun j _ => by rw [Nat.mul_one, Nat.add_zero]

theorem two_pow_eight : (8347681 : Field q) * 2 ^ 8 = 1 := by decide +kernel

/-- Without the last step of Algorithm 42 the inverse is one but for the factor 256. -/
theorem inverse_ntt (w : Poly) : Lattice.inverse zeta [1, 2, 4, 8, 16, 32, 64, 128] (ntt w) = w.scale (2 ^ 8) :=
  Lattice.inverse_transform [128, 64, 32, 16, 8, 4, 2, 1] zeta_opposite w

/-- spec 063 FR7: NTT⁻¹(NTT(w)) = w, for every w. -/
theorem nttInverse_ntt (w : Poly) : nttInverse (ntt w) = w := by
  rw [nttInverse, inverse_ntt, Lattice.Poly.scale_scale, two_pow_eight, Lattice.Poly.scale_one]

/-- spec 063 FR7: NTT(NTT⁻¹(w)) = w, for every w. -/
theorem ntt_nttInverse (w : Poly) : ntt (nttInverse w) = w := by
  have := Lattice.transform_inverse [128, 64, 32, 16, 8, 4, 2, 1] zeta_opposite w
  unfold nttInverse ntt
  rw [Lattice.transform_scale zeta _ (fun len h => (zeta_opposite len h).1),
    show ([1, 2, 4, 8, 16, 32, 64, 128] : List Nat) = [128, 64, 32, 16, 8, 4, 2, 1].reverse from rfl, this, Lattice.Poly.scale_scale,
    show ([128, 64, 32, 16, 8, 4, 2, 1] : List Nat).length = 8 from rfl, two_pow_eight, Lattice.Poly.scale_one]

theorem at_multiply (a b : Poly) {j : Nat} (hj : j < 256) : (multiply a b).at j = a.at j * b.at j := by
  rw [multiply, Lattice.Poly.at_ofFn _ _ hj, Lattice.Poly.getElem_eq_at, Lattice.Poly.getElem_eq_at]

theorem multiplies : Lattice.Multiplies zeta 1 multiply where
  add a b c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, at_multiply _ _ hj, at_multiply _ _ hj]; grind
  scale x a c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.Poly.at_scale _ _ _ hj, Lattice.Poly.at_scale _ _ _ hj, at_multiply _ _ hj]; grind
  step a c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.step, Lattice.step, Lattice.Poly.at_ofFn _ _ hj, Lattice.Poly.at_ofFn _ _ hj,
      ite_eq_left (Nat.mod_one j), ite_eq_left (Nat.mod_one j)]
    simp only [Nat.add_sub_cancel]
    rw [at_multiply _ _ hj]; grind
  one c := Lattice.Poly.ext_at fun j hj => by
    rw [at_multiply _ _ hj, Lattice.Poly.at_ofFn _ _ hj, ite_eq_left (Nat.mod_one j)]; grind

/-- spec 063 FR7: **NTT(a b) = NTT(a) ∘ NTT(b)** for all a and b ((2.2)), with the product of R_q. -/
theorem ntt_mul (a b : Poly) : ntt (a.mul b) = multiply (ntt a) (ntt b) :=
  Lattice.transform_mul (fun len h => (zeta_opposite len h).1) (by decide) ((Lattice.powers zeta_table).2 (by decide))
    (fun f => (Lattice.residues_transform zeta_table f).2 (by decide)) multiplies a b

theorem ntt_add (a b : Poly) : ntt (a.add b) = (ntt a).add (ntt b) := Lattice.transform_add zeta _ (fun len h => (zeta_opposite len h).1) a b

theorem nttInverse_add (a b : Poly) : nttInverse (a.add b) = (nttInverse a).add (nttInverse b) := by
  rw [← nttInverse_ntt ((nttInverse a).add (nttInverse b)), ntt_add, ntt_nttInverse, ntt_nttInverse]

/-- A product through the transform is the product in R_q. -/
theorem nttInverse_multiply (a b : Poly) : nttInverse (multiply (ntt a) (ntt b)) = a.mul b := by rw [← ntt_mul, nttInverse_ntt]

end Crypto.MlDsa
