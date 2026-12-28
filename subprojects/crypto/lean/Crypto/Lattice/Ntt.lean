import Crypto.Number.Field

/-!
# The number-theoretic transform

ML-KEM (FIPS 203, 4.3) and ML-DSA (FIPS 204, 7.5) compute with polynomials of 256 coefficients modulo a prime q, in the ring
R_q = Z_q[X]/(X^256 + 1), and multiply them by the same transform: it splits a polynomial modulo X^(2 len) - ζ² into the two modulo
X^len - ζ and X^len + ζ, for len = 128, 64 and so on. ML-DSA goes down to len = 1, the values of the polynomial, and ML-KEM, for whose q
there are no roots for that, to len = 2.

`residues_transform` says that this gives the residues that the standards define the transform as, for every polynomial;
`inverse_transform` and `transform_inverse` that the inverse is one; and `transform_mul` that a product in R_q becomes one of the residues.
-/

namespace Crypto.Lattice

variable {q : Nat} [NeZero q]

/-- 256 numbers modulo q: a polynomial of R_q by its coefficients, or an element of T_q (FIPS 203, 2.4.4; FIPS 204, 2.4.1). -/
abbrev Poly (q : Nat) := Vector (Field q) 256

/-- A coefficient; 0 where there is none. -/
def Poly.at (f : Poly q) (i : Nat) : Field q := f.getD i 0

namespace Poly

def zero : Poly q := Vector.replicate 256 0
def add (f g : Poly q) : Poly q := Vector.ofFn fun i => f[i] + g[i]
def sub (f g : Poly q) : Poly q := Vector.ofFn fun i => f[i] - g[i]
def scale (c : Field q) (f : Poly q) : Poly q := Vector.ofFn fun i => c * f[i]

/-- X f in R_q, where X^256 = -1. -/
def shift (f : Poly q) : Poly q := Vector.ofFn fun i => if i.val = 0 then -f.at 255 else f.at (i.val - 1)

/-- The sum of the terms for 0 to n - 1. -/
def sum : Nat → (Nat → Poly q) → Poly q
  | 0, _ => zero
  | n + 1, f => (sum n f).add (f n)

/-- X^n f in R_q. -/
def shifts (f : Poly q) : Nat → Poly q
  | 0 => f
  | n + 1 => (f.shifts n).shift

/-- The product in R_q: Σ f[i] X^i g (FIPS 203, 2.4.5; FIPS 204, 2.4.1). The algorithms multiply by the transform, and this is what they
compute. -/
def mul (f g : Poly q) : Poly q := sum 256 fun i => (g.shifts i).scale (f.at i)

end Poly

/-! ## The algorithms -/

/-- One pass of the transform (FIPS 203, Algorithm 9, steps 4 to 12; FIPS 204, Algorithm 41, steps 7 to 17). The table's place is
counted up from 1 there, once for each block of 2 len: for the block of j it is 128 / len + j / (2 len). In each block the second half
becomes f[j] - t and the first one f[j] + t, with t = ζ f[j + len]. -/
def pass (zeta : Nat → Field q) (len : Nat) (f : Poly q) : Poly q :=
  Vector.ofFn fun j =>
    let z := zeta (128 / len + j.val / (2 * len))
    if j.val / len % 2 = 0 then f[j] + z * f.at (j.val + len) else f.at (j.val - len) - z * f[j]

/-- One pass of the inverse (FIPS 203, Algorithm 10, steps 4 to 12; FIPS 204, Algorithm 42, steps 7 to 18). The table's place is counted down
there: for the block of j it is 256 / len - 1 - j / (2 len). The first half becomes f[j] + f[j + len], and the second one
ζ (f[j + len] - f[j]), which FIPS 204 has as -ζ (f[j] - f[j + len]). -/
def inversePass (zeta : Nat → Field q) (len : Nat) (f : Poly q) : Poly q :=
  Vector.ofFn fun j =>
    let z := zeta (256 / len - 1 - j.val / (2 * len))
    if j.val / len % 2 = 0 then f[j] + f.at (j.val + len) else z * (f[j] - f.at (j.val - len))

/-- The transform: a pass for each `len`, from 128 down. -/
def transform (zeta : Nat → Field q) (lens : List Nat) (f : Poly q) : Poly q := lens.foldl (fun f len => pass zeta len f) f

/-- The inverse, before its result is divided by 2^n, with n the number of passes: the passes for each `len` up to 128. -/
def inverse (zeta : Nat → Field q) (lens : List Nat) (f : Poly q) : Poly q := lens.foldl (fun f len => inversePass zeta len f) f

/-! ## Coefficients -/

namespace Poly

theorem ext_at {f g : Poly q} (h : ∀ i < 256, f.at i = g.at i) : f = g := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [Poly.at, Vector.getD, hi] using this

theorem at_ofFn (f : Fin 256 → Field q) (i : Nat) (hi : i < 256) : Poly.at (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [Poly.at, Vector.getD, hi]

theorem getElem_eq_at (f : Poly q) (i : Fin 256) : f[i] = f.at i.val := by simp [Poly.at, Vector.getD]

theorem getElem_nat (f : Poly q) {i : Nat} (hi : i < 256) : f[i] = f.at i := by simp [Poly.at, Vector.getD, hi]

theorem at_zero (i : Nat) : (zero : Poly q).at i = 0 := by
  by_cases h : i < 256 <;> simp [Poly.at, zero, Vector.getD, h]

theorem at_add (f g : Poly q) (i : Nat) (hi : i < 256) : (f.add g).at i = f.at i + g.at i := by
  rw [add, at_ofFn _ _ hi, getElem_eq_at, getElem_eq_at]

theorem at_sub (f g : Poly q) (i : Nat) (hi : i < 256) : (f.sub g).at i = f.at i - g.at i := by
  rw [sub, at_ofFn _ _ hi, getElem_eq_at, getElem_eq_at]

theorem at_scale (c : Field q) (f : Poly q) (i : Nat) (hi : i < 256) : (f.scale c).at i = c * f.at i := by
  rw [scale, at_ofFn _ _ hi, getElem_eq_at]

theorem add_comm (f g : Poly q) : f.add g = g.add f := ext_at fun j hj => by rw [at_add _ _ _ hj, at_add _ _ _ hj]; grind

theorem at_shift (f : Poly q) (i : Nat) (hi : i < 256) : f.shift.at i = if i = 0 then -f.at 255 else f.at (i - 1) := by
  rw [shift, at_ofFn _ _ hi]

end Poly

/-! ## Sums of numbers -/

/-- F 0 + … + F (n - 1). -/
def total : Nat → (Nat → Field q) → Field q
  | 0, _ => 0
  | n + 1, F => total n F + F n

theorem total_congr {n : Nat} {F G : Nat → Field q} (h : ∀ i < n, F i = G i) : total n F = total n G := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih fun i hi => h i (by omega), h n (by omega)]

theorem total_add (n : Nat) (F G : Nat → Field q) : total n (fun i => F i + G i) = total n F + total n G := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

theorem total_mul (n : Nat) (c : Field q) (F : Nat → Field q) : total n (fun i => c * F i) = c * total n F := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

/-- The terms two at a time. -/
theorem total_double (n : Nat) (F : Nat → Field q) : total (2 * n) F = total n (fun i => F (2 * i)) + total n (fun i => F (2 * i + 1)) := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; simp only [total, ih]; grind

/-! ## The transform gives the residues -/

/-- What a table of ζs must be: its squares are the roots of the block above, where X^256 + 1 is X^256 - (-1) and each block
X^(2 len) - ζ² has the two halves X^len - ζ and X^len + ζ. -/
def Table (zeta : Nat → Field q) (n : Nat) : Prop :=
  zeta 1 * zeta 1 = -1 ∧ ∀ m < n, 2 ≤ m → zeta m * zeta m = if m % 2 = 0 then zeta (m / 2) else -zeta (m / 2)

/-- The root of block b after the pass for `len`: the block is the polynomial modulo X^len - root. -/
def root (zeta : Nat → Field q) (len b : Nat) : Field q :=
  if len = 256 then -1 else if b % 2 = 0 then zeta (128 / len + b / 2) else -zeta (128 / len + b / 2)

/-- The coefficient of X^r in f modulo X^len - x, for r below len: Σ f[t len + r] x^t. -/
def residue (f : Poly q) (len : Nat) (x : Field q) (r : Nat) : Field q := total (256 / len) fun t => f.at (t * len + r) * x ^ t

/-- Blocks of `len` coefficients that are f modulo X^len - root, for the roots of `len`. -/
def Residues (zeta : Nat → Field q) (f : Poly q) (len : Nat) (g : Poly q) : Prop :=
  ∀ j < 256, g.at j = residue f len (root zeta len (j / len)) (j % len)

/-- A polynomial modulo X^(2 len) - x² gives those modulo X^len - x and X^len + x. -/
theorem residue_split (f : Poly q) (len : Nat) (x : Field q) (r : Nat) (h : 256 / len = 2 * (256 / (2 * len))) :
    residue f len x r = residue f (2 * len) (x * x) r + x * residue f (2 * len) (x * x) (r + len) := by
  unfold residue
  rw [h, total_double, ← total_mul]
  have square (i : Nat) : x ^ (2 * i) = (x * x) ^ i := by
    rw [← Field.pow_mul', Field.pow_succ, Field.pow_succ, Field.pow_zero]; congr 1; grind
  congr 1
  · refine total_congr fun i _ => ?_
    rw [show 2 * i * len = i * (2 * len) by rw [Nat.mul_comm 2 i, Nat.mul_assoc], square]
  · refine total_congr fun i _ => ?_
    rw [show (2 * i + 1) * len + r = i * (2 * len) + (r + len) by rw [Nat.add_mul, Nat.mul_comm 2 i, Nat.mul_assoc]; omega,
      Field.pow_succ, square]
    grind

/-- The lengths of the passes. -/
def lengths : List Nat := [128, 64, 32, 16, 8, 4, 2, 1]

/-- The square of a block's root is the root of the block that it came from. -/
theorem root_square {zeta : Nat → Field q} {n : Nat} (table : Table zeta n) {len : Nat} (hlen : len ∈ lengths) (small : 256 / len ≤ n)
    {b : Nat} (hb : b < 256 / len) : root zeta len b * root zeta len b = root zeta (2 * len) (b / 2) := by
  obtain ⟨one, others⟩ := table
  have square : zeta (128 / len + b / 2) * zeta (128 / len + b / 2) = root zeta (2 * len) (b / 2) := by
    by_cases top : len = 128
    · subst top
      rw [show b / 2 = 0 by omega]
      exact one
    · have places : 128 / len + b / 2 < 256 / len ∧ 2 ≤ 128 / len + b / 2 ∧ (128 / len + b / 2) % 2 = b / 2 % 2 ∧
          (128 / len + b / 2) / 2 = 128 / (2 * len) + b / 2 / 2 ∧ 2 * len ≠ 256 := by
        simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
        rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      obtain ⟨below, two, parity, half, ne⟩ := places
      rw [others _ (by omega) two, root, ite_eq_right ne, parity, half]
  have ne : len ≠ 256 := by rintro rfl; exact absurd hlen (by decide)
  rw [← square, root, ite_eq_right ne]
  split
  · rfl
  · grind

/-- A pass takes the residues for 2 len to those for len. -/
theorem residues_pass {zeta : Nat → Field q} {n : Nat} (table : Table zeta n) {f g : Poly q} {len : Nat} (hlen : len ∈ lengths)
    (small : 256 / len ≤ n) (h : Residues zeta f (2 * len) g) : Residues zeta f len (pass zeta len g) := by
  intro j hj
  have places : 256 / len = 2 * (256 / (2 * len)) ∧ len ≠ 256 ∧ j / len / 2 = j / (2 * len) ∧ j / len < 256 / len := by
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨halves, ne, half, inside⟩ := places
  have square := root_square table hlen small inside
  rw [half] at square
  rw [pass, Poly.at_ofFn _ _ hj, residue_split f len _ _ halves, square]
  simp only [Poly.getElem_eq_at]
  by_cases even : j / len % 2 = 0
  · have places : j + len < 256 ∧ (j + len) / (2 * len) = j / (2 * len) ∧ j % (2 * len) = j % len ∧
        (j + len) % (2 * len) = j % len + len := by
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨inside, block, first, second⟩ := places
    have plus : root zeta len (j / len) = zeta (128 / len + j / (2 * len)) := by rw [root, ite_eq_right ne, ite_eq_left even, half]
    rw [ite_eq_left even, h j hj, h (j + len) inside, block, first, second, plus]
  · have places : j - len < 256 ∧ (j - len) / (2 * len) = j / (2 * len) ∧ (j - len) % (2 * len) = j % len ∧
        j % (2 * len) = j % len + len := by
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨inside, block, first, second⟩ := places
    have minus : root zeta len (j / len) = -zeta (128 / len + j / (2 * len)) := by rw [root, ite_eq_right ne, ite_eq_right even, half]
    rw [ite_eq_right even, h j hj, h (j - len) inside, block, first, second, minus]
    grind

/-- Before the first pass there is one block, the polynomial modulo X^256 + 1. -/
theorem residues_start (zeta : Nat → Field q) (f : Poly q) : Residues zeta f 256 f := by
  intro j hj
  simp only [residue, total, Nat.div_self (show 0 < 256 by decide), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hj, Field.pow_zero]
  grind

/-- After the passes down to len = 2, which are ML-KEM's, and after the one for len = 1 too, which are ML-DSA's. -/
theorem residues_transform {zeta : Nat → Field q} {n : Nat} (table : Table zeta n) (f : Poly q) :
    (128 ≤ n → Residues zeta f 2 (transform zeta [128, 64, 32, 16, 8, 4, 2] f)) ∧
      (256 ≤ n → Residues zeta f 1 (transform zeta [128, 64, 32, 16, 8, 4, 2, 1] f)) := by
  have six (large : 128 ≤ n) : Residues zeta f 2 (transform zeta [128, 64, 32, 16, 8, 4, 2] f) :=
    residues_pass table (by decide) (by omega) <| residues_pass table (by decide) (by omega) <|
      residues_pass table (by decide) (by omega) <| residues_pass table (by decide) (by omega) <|
        residues_pass table (by decide) (by omega) <| residues_pass table (by decide) (by omega) <|
          residues_pass table (by decide) (by omega) <| residues_start zeta f
  exact ⟨six, fun large => residues_pass table (by decide) (by omega) (six (by omega))⟩

/-! ## The inverse -/

/-- What the two directions need of each other: the table's places that they use for a block multiply to -1. -/
def Opposite (zeta : Nat → Field q) (len : Nat) : Prop := ∀ b < 128 / len, zeta (128 / len + b) * zeta (256 / len - 1 - b) = -1

theorem at_pass (zeta : Nat → Field q) (len : Nat) (f : Poly q) {j : Nat} (hj : j < 256) :
    (pass zeta len f).at j = if j / len % 2 = 0 then f.at j + zeta (128 / len + j / (2 * len)) * f.at (j + len)
      else f.at (j - len) - zeta (128 / len + j / (2 * len)) * f.at j := by
  rw [pass, Poly.at_ofFn _ _ hj]; simp only [Poly.getElem_eq_at]

theorem at_inversePass (zeta : Nat → Field q) (len : Nat) (f : Poly q) {j : Nat} (hj : j < 256) :
    (inversePass zeta len f).at j = if j / len % 2 = 0 then f.at j + f.at (j + len)
      else zeta (256 / len - 1 - j / (2 * len)) * (f.at j - f.at (j - len)) := by
  rw [inversePass, Poly.at_ofFn _ _ hj]; simp only [Poly.getElem_eq_at]

/-- The places of the other half of a block. -/
theorem halves {len j : Nat} (hlen : len ∈ lengths) (hj : j < 256) :
    j / (2 * len) < 128 / len ∧
      (j / len % 2 = 0 → j + len < 256 ∧ (j + len) / len % 2 ≠ 0 ∧ (j + len) / (2 * len) = j / (2 * len)) ∧
      (j / len % 2 ≠ 0 → len ≤ j ∧ (j - len) / len % 2 = 0 ∧ (j - len) / (2 * len) = j / (2 * len)) := by
  simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
  rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- A pass of the inverse after the pass for the same `len` doubles. -/
theorem inversePass_pass {zeta : Nat → Field q} {len : Nat} (hlen : len ∈ lengths) (opposite : Opposite zeta len) (f : Poly q) :
    inversePass zeta len (pass zeta len f) = f.scale 2 := by
  refine Poly.ext_at fun j hj => ?_
  obtain ⟨block, first, second⟩ := halves hlen hj
  have minus := opposite _ block
  rw [at_inversePass _ _ _ hj, Poly.at_scale _ _ _ hj]
  by_cases even : j / len % 2 = 0
  · obtain ⟨inside, odd, same⟩ := first even
    rw [ite_eq_left even, at_pass _ _ _ hj, at_pass _ _ _ inside, ite_eq_left even, ite_eq_right odd, same, Nat.add_sub_cancel]
    grind
  · obtain ⟨le, even', same⟩ := second even
    rw [ite_eq_right even, at_pass _ _ _ hj, at_pass _ _ _ (by omega : j - len < 256), ite_eq_right even, ite_eq_left even', same,
      Nat.sub_add_cancel le]
    grind

/-- And the other way round. -/
theorem pass_inversePass {zeta : Nat → Field q} {len : Nat} (hlen : len ∈ lengths) (opposite : Opposite zeta len) (f : Poly q) :
    pass zeta len (inversePass zeta len f) = f.scale 2 := by
  refine Poly.ext_at fun j hj => ?_
  obtain ⟨block, first, second⟩ := halves hlen hj
  have minus := opposite _ block
  rw [at_pass _ _ _ hj, Poly.at_scale _ _ _ hj]
  by_cases even : j / len % 2 = 0
  · obtain ⟨inside, odd, same⟩ := first even
    rw [ite_eq_left even, at_inversePass _ _ _ hj, at_inversePass _ _ _ inside, ite_eq_left even, ite_eq_right odd, same, Nat.add_sub_cancel]
    grind
  · obtain ⟨le, even', _⟩ := second even
    rw [ite_eq_right even, at_inversePass _ _ _ hj, at_inversePass _ _ _ (by omega : j - len < 256), ite_eq_right even, ite_eq_left even',
      Nat.sub_add_cancel le]
    grind

/-! ## Linear -/

theorem pass_scale (zeta : Nat → Field q) {len : Nat} (hlen : len ∈ lengths) (c : Field q) (f : Poly q) :
    pass zeta len (f.scale c) = (pass zeta len f).scale c := by
  refine Poly.ext_at fun j hj => ?_
  obtain ⟨_, first, _⟩ := halves hlen hj
  rw [at_pass _ _ _ hj, Poly.at_scale _ _ _ hj, Poly.at_scale _ _ _ hj, at_pass _ _ _ hj]
  by_cases even : j / len % 2 = 0
  · rw [ite_eq_left even, ite_eq_left even, Poly.at_scale _ _ _ (first even).1]; grind
  · rw [ite_eq_right even, ite_eq_right even, Poly.at_scale _ _ _ (by omega : j - len < 256)]; grind

theorem pass_add (zeta : Nat → Field q) {len : Nat} (hlen : len ∈ lengths) (f g : Poly q) :
    pass zeta len (f.add g) = (pass zeta len f).add (pass zeta len g) := by
  refine Poly.ext_at fun j hj => ?_
  obtain ⟨_, first, _⟩ := halves hlen hj
  rw [at_pass _ _ _ hj, Poly.at_add _ _ _ hj, Poly.at_add _ _ _ hj, at_pass _ _ _ hj, at_pass _ _ _ hj]
  by_cases even : j / len % 2 = 0
  · rw [ite_eq_left even, ite_eq_left even, ite_eq_left even, Poly.at_add _ _ _ (first even).1]; grind
  · rw [ite_eq_right even, ite_eq_right even, ite_eq_right even, Poly.at_add _ _ _ (by omega : j - len < 256)]; grind

theorem inversePass_scale (zeta : Nat → Field q) {len : Nat} (hlen : len ∈ lengths) (c : Field q) (f : Poly q) :
    inversePass zeta len (f.scale c) = (inversePass zeta len f).scale c := by
  refine Poly.ext_at fun j hj => ?_
  obtain ⟨_, first, _⟩ := halves hlen hj
  rw [at_inversePass _ _ _ hj, Poly.at_scale _ _ _ hj, Poly.at_scale _ _ _ hj, at_inversePass _ _ _ hj]
  by_cases even : j / len % 2 = 0
  · rw [ite_eq_left even, ite_eq_left even, Poly.at_scale _ _ _ (first even).1]; grind
  · rw [ite_eq_right even, ite_eq_right even, Poly.at_scale _ _ _ (by omega : j - len < 256)]; grind

theorem transform_scale (zeta : Nat → Field q) (lens : List Nat) (hl : ∀ len ∈ lens, len ∈ lengths) (c : Field q) (f : Poly q) :
    transform zeta lens (f.scale c) = (transform zeta lens f).scale c := by
  induction lens generalizing f with
  | nil => rfl
  | cons len lens ih =>
    simp only [transform, List.foldl_cons] at ih ⊢
    rw [pass_scale zeta (hl len List.mem_cons_self), ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]

theorem transform_add (zeta : Nat → Field q) (lens : List Nat) (hl : ∀ len ∈ lens, len ∈ lengths) (f g : Poly q) :
    transform zeta lens (f.add g) = (transform zeta lens f).add (transform zeta lens g) := by
  induction lens generalizing f g with
  | nil => rfl
  | cons len lens ih =>
    simp only [transform, List.foldl_cons] at ih ⊢
    rw [pass_add zeta (hl len List.mem_cons_self), ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]

theorem Poly.scale_scale (a b : Field q) (f : Poly q) : (f.scale a).scale b = f.scale (b * a) :=
  Poly.ext_at fun j hj => by rw [Poly.at_scale _ _ _ hj, Poly.at_scale _ _ _ hj, Poly.at_scale _ _ _ hj]; grind

theorem Poly.scale_one (f : Poly q) : f.scale 1 = f := Poly.ext_at fun j hj => by rw [Poly.at_scale _ _ _ hj]; grind

/-- **The inverse undoes the transform**, but for the factor 2 of each pass (spec 063 FR7). -/
theorem inverse_transform {zeta : Nat → Field q} (lens : List Nat) (hl : ∀ len ∈ lens, len ∈ lengths ∧ Opposite zeta len) (f : Poly q) :
    inverse zeta lens.reverse (transform zeta lens f) = f.scale (2 ^ lens.length) := by
  induction lens generalizing f with
  | nil => rw [List.length_nil, Field.pow_zero, Poly.scale_one]; rfl
  | cons len lens ih =>
    obtain ⟨here, opposite⟩ := hl len List.mem_cons_self
    have rest := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (pass zeta len f)
    simp only [inverse, transform, List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil] at rest ⊢
    rw [rest, inversePass_scale zeta here, inversePass_pass here opposite, Poly.scale_scale, List.length_cons, Field.pow_succ]

/-- **And the transform undoes the inverse** (spec 063 FR7). -/
theorem transform_inverse {zeta : Nat → Field q} (lens : List Nat) (hl : ∀ len ∈ lens, len ∈ lengths ∧ Opposite zeta len) (f : Poly q) :
    transform zeta lens (inverse zeta lens.reverse f) = f.scale (2 ^ lens.length) := by
  induction lens generalizing f with
  | nil => rw [List.length_nil, Field.pow_zero, Poly.scale_one]; rfl
  | cons len lens ih =>
    obtain ⟨here, opposite⟩ := hl len List.mem_cons_self
    have tail := fun x hx => hl x (List.mem_cons_of_mem len hx)
    have rest := ih tail f
    have scaled := transform_scale zeta lens (fun x hx => (tail x hx).1) 2 (inverse zeta lens.reverse f)
    simp only [inverse, transform, List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil] at rest scaled ⊢
    rw [pass_inversePass here opposite, scaled, rest, Poly.scale_scale, List.length_cons, Field.pow_succ]
    congr 1
    grind

/-! ## Products -/

/-- That x^(256 / len) = -1 for the roots x of the blocks of `len` coefficients: X^256 is -1 modulo X^len - x too. -/
def Powers (zeta : Nat → Field q) (len : Nat) : Prop := ∀ b < 256 / len, root zeta len b ^ (256 / len) = -1

theorem powers_step {zeta : Nat → Field q} {n : Nat} (table : Table zeta n) {len : Nat} (hlen : len ∈ lengths) (small : 256 / len ≤ n)
    (above : Powers zeta (2 * len)) : Powers zeta len := by
  intro b hb
  have places : 256 / len = 2 * (256 / (2 * len)) ∧ b / 2 < 256 / (2 * len) := by
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [places.1, ← Field.pow_mul', Field.pow_succ, Field.pow_succ, Field.pow_zero,
    show (1 : Field q) * root zeta len b * root zeta len b = root zeta len b * root zeta len b by grind, root_square table hlen small hb]
  exact above _ places.2

theorem powers {zeta : Nat → Field q} {n : Nat} (table : Table zeta n) : (128 ≤ n → Powers zeta 2) ∧ (256 ≤ n → Powers zeta 1) := by
  have start : Powers zeta 256 := by
    intro b _
    rw [root, ite_eq_left rfl, show 256 / 256 = 0 + 1 from rfl, Field.pow_succ, Field.pow_zero]; grind
  have seven (large : 128 ≤ n) : Powers zeta 2 :=
    powers_step table (by decide) (by omega) <| powers_step table (by decide) (by omega) <| powers_step table (by decide) (by omega) <|
      powers_step table (by decide) (by omega) <| powers_step table (by decide) (by omega) <| powers_step table (by decide) (by omega) <|
        powers_step table (by decide) (by omega) start
  exact ⟨seven, fun large => powers_step table (by decide) (by omega) (seven (by omega))⟩

/-- X f modulo X^len - x, when X^256 = -1 there: each coefficient moves up by one, and the last one comes back with x. -/
theorem residue_shift (f : Poly q) {len : Nat} (hlen : len ∈ lengths) {x : Field q} (hx : x ^ (256 / len) = -1) {r : Nat} (hr : r < len) :
    residue f.shift len x r = if r = 0 then x * residue f len x (len - 1) else residue f len x (r - 1) := by
  have pos : 0 < 256 / len ∧ 256 / len * len = 256 := by
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold residue
  by_cases zero : r = 0
  · subst zero
    rw [ite_eq_left rfl]
    obtain ⟨T, hT⟩ : ∃ T, 256 / len = T + 1 := ⟨256 / len - 1, by omega⟩
    rw [hT] at pos hx ⊢
    -- The first term is -f[255], and the others are those of the other side, one place further.
    have first (n : Nat) (hn : n ≤ T) : total (n + 1) (fun t => f.shift.at (t * len + 0) * x ^ t) =
        -f.at 255 + x * total n fun t => f.at (t * len + (len - 1)) * x ^ t := by
      induction n with
      | zero =>
        simp only [total, Nat.zero_mul, Nat.zero_add, Field.pow_zero]
        rw [Poly.at_shift _ _ (by decide), ite_eq_left rfl]; grind
      | succ n ih =>
        have inside : (n + 1) * len < 256 := by
          have := Nat.mul_lt_mul_of_pos_right (show n + 1 < T + 1 by omega) (show 0 < len by omega)
          omega
        rw [total, ih (by omega), Poly.at_shift _ _ (by omega), ite_eq_right (by rw [Nat.add_mul]; omega), total,
          show (n + 1) * len + 0 - 1 = n * len + (len - 1) by rw [Nat.add_mul]; omega, Field.pow_succ]
        grind
    rw [first T (Nat.le_refl T), total, show T * len + (len - 1) = 255 by have := pos.2; rw [Nat.add_mul] at this; omega]
    rw [Field.pow_succ] at hx
    grind
  · rw [ite_eq_right zero]
    refine total_congr fun t ht => ?_
    have inside : t * len + r < 256 := by
      have := Nat.mul_le_mul_right len (show t + 1 ≤ 256 / len by omega)
      rw [Nat.add_mul] at this
      omega
    rw [Poly.at_shift _ _ inside, ite_eq_right (by omega), show t * len + r - 1 = t * len + (r - 1) by omega]

/-- What multiplying by X does to the residues: in each block of `len` numbers they move up by one, and the last one comes back with
the root. -/
def step (zeta : Nat → Field q) (len : Nat) (g : Poly q) : Poly q :=
  Vector.ofFn fun j => if j.val % len = 0 then root zeta len (j.val / len) * g.at (j.val + len - 1) else g.at (j.val - 1)

theorem residues_shift {zeta : Nat → Field q} {len : Nat} (hlen : len ∈ lengths) (powers : Powers zeta len) {f g g' : Poly q}
    (h : Residues zeta f len g) (h' : Residues zeta f.shift len g') : g' = step zeta len g := by
  refine Poly.ext_at fun j hj => ?_
  have places : j / len < 256 / len ∧ j % len < len ∧
      (j % len = 0 → j + len - 1 < 256 ∧ (j + len - 1) / len = j / len ∧ (j + len - 1) % len = len - 1) ∧
      (j % len ≠ 0 → (j - 1) / len = j / len ∧ (j - 1) % len = j % len - 1) := by
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨block, small, first, others⟩ := places
  rw [h' j hj, residue_shift f hlen (powers _ block) small, step, Poly.at_ofFn _ _ hj]
  by_cases zero : j % len = 0
  · obtain ⟨inside, same, last⟩ := first zero
    rw [ite_eq_left zero, ite_eq_left zero, h _ inside, same, last]
  · obtain ⟨same, before⟩ := others zero
    rw [ite_eq_right zero, ite_eq_right zero, h _ (by omega : j - 1 < 256), same, before]

namespace Poly

/-- The polynomial 1. -/
def one : Poly q := Vector.ofFn fun i => if i.val = 0 then 1 else 0

theorem at_one (i : Nat) (hi : i < 256) : (one : Poly q).at i = if i = 0 then 1 else 0 := at_ofFn _ _ hi

theorem at_sum (n : Nat) (f : Nat → Poly q) (j : Nat) (hj : j < 256) : (sum n f).at j = total n fun i => (f i).at j := by
  induction n with
  | zero => rw [sum, at_zero, total]
  | succ n ih => rw [sum, at_add _ _ _ hj, ih, total]

theorem sum_congr {n : Nat} {f g : Nat → Poly q} (h : ∀ i, f i = g i) : sum n f = sum n g := by rw [funext h]

/-- As above, where the terms are the same up to n. -/
theorem sum_congr_lt {n : Nat} {f g : Nat → Poly q} (h : ∀ i < n, f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat → Poly q) : sum n (fun i => (f i).add (g i)) = (sum n f).add (sum n g) := ext_at fun j hj => by
  rw [at_add _ _ _ hj, at_sum _ _ _ hj, at_sum _ _ _ hj, at_sum _ _ _ hj, ← total_add]
  exact total_congr fun i _ => at_add _ _ _ hj

theorem sum_sub (n : Nat) (f g : Nat → Poly q) : sum n (fun i => (f i).sub (g i)) = (sum n f).sub (sum n g) := by
  induction n with
  | zero => exact ext_at fun j hj => by rw [at_sub _ _ _ hj, sum, sum, sum, at_zero]; grind
  | succ n ih =>
    rw [sum, sum, sum, ih]
    exact ext_at fun j hj => by
      rw [at_add _ _ _ hj, at_sub _ _ _ hj, at_sub _ _ _ hj, at_sub _ _ _ hj, at_add _ _ _ hj, at_add _ _ _ hj]; grind

/-- The two sums of a double sum in the other order. -/
theorem sum_exchange (m n : Nat) (f : Nat → Nat → Poly q) :
    (sum m fun i => sum n fun j => f i j) = sum n fun j => sum m fun i => f i j := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => rw [sum] at ih ⊢; rw [sum, ← ih]; exact ext_at fun j hj => by rw [at_add _ _ _ hj, sum, at_zero]; grind
  | succ m ih => rw [sum, ih, ← sum_add]; rfl

/-- X^i has one coefficient. -/
theorem at_shifts_one {i j : Nat} (hi : i < 256) (hj : j < 256) : ((one : Poly q).shifts i).at j = if j = i then 1 else 0 := by
  induction i generalizing j with
  | zero => exact at_one j hj
  | succ i ih =>
    rw [shifts, at_shift _ _ hj]
    by_cases zero : j = 0
    · subst zero
      rw [ite_eq_left rfl, ih (by omega) (by decide), ite_eq_right (by omega), ite_eq_right (by omega)]; grind
    · rw [ite_eq_right zero, ih (by omega) (by omega)]
      by_cases same : j = i + 1
      · rw [ite_eq_left (by omega), ite_eq_left same]
      · rw [ite_eq_right (by omega), ite_eq_right same]

end Poly

theorem total_single (n j : Nat) (c : Nat → Field q) : total n (fun i => c i * if j = i then 1 else 0) = if j < n then c j else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih]
    by_cases below : j < n
    · rw [ite_eq_left below, ite_eq_right (by omega), ite_eq_left (by omega)]; grind
    · by_cases same : j = n
      · subst same; rw [ite_eq_right below, ite_eq_left rfl, ite_eq_left (by omega)]; grind
      · rw [ite_eq_right below, ite_eq_right same, ite_eq_right (by omega)]; grind

/-- A polynomial is f[0] + f[1] X + …. -/
theorem Poly.mul_one (f : Poly q) : f.mul .one = f := by
  refine Poly.ext_at fun j hj => ?_
  rw [mul, at_sum _ _ _ hj]
  rw [total_congr (G := fun i => f.at i * if j = i then 1 else 0) fun i hi => by rw [at_scale _ _ _ hj, at_shifts_one hi hj],
    total_single, ite_eq_left hj]

theorem transform_zero (zeta : Nat → Field q) (lens : List Nat) (hl : ∀ len ∈ lens, len ∈ lengths) :
    transform zeta lens .zero = .zero := by
  have none_ (f : Poly q) : f.scale 0 = .zero := Poly.ext_at fun j hj => by rw [Poly.at_scale _ _ _ hj, Poly.at_zero]; grind
  have := transform_scale zeta lens hl 0 .zero
  rwa [none_, none_] at this

theorem transform_sum (zeta : Nat → Field q) (lens : List Nat) (hl : ∀ len ∈ lens, len ∈ lengths) (n : Nat) (f : Nat → Poly q) :
    transform zeta lens (Poly.sum n f) = Poly.sum n fun i => transform zeta lens (f i) := by
  induction n with
  | zero => exact transform_zero zeta lens hl
  | succ n ih => rw [Poly.sum, Poly.sum, transform_add zeta lens hl, ih]

/-- What a product of residues must be: linear in the first factor, with X where the first factor has it, and with 1 for its unit. -/
structure Multiplies (zeta : Nat → Field q) (len : Nat) (M : Poly q → Poly q → Poly q) : Prop where
  add (a b c : Poly q) : M (a.add b) c = (M a c).add (M b c)
  scale (x : Field q) (a c : Poly q) : M (a.scale x) c = (M a c).scale x
  step (a c : Poly q) : M (step zeta len a) c = step zeta len (M a c)
  one (c : Poly q) : M (Vector.ofFn fun j => if j.val % len = 0 then 1 else 0) c = c

/-- **The transform of a product in R_q is the product of the residues** (FIPS 203, (4.9); FIPS 204, 2.5; spec 063 FR7). -/
theorem transform_mul {zeta : Nat → Field q} {lens : List Nat} (hl : ∀ len ∈ lens, len ∈ lengths) {len : Nat} (hlen : len ∈ lengths)
    (powers : Powers zeta len) (residues : ∀ f, Residues zeta f len (transform zeta lens f)) {M : Poly q → Poly q → Poly q}
    (hM : Multiplies zeta len M) (f g : Poly q) : transform zeta lens (f.mul g) = M (transform zeta lens f) (transform zeta lens g) := by
  have shift (h : Poly q) : transform zeta lens h.shift = step zeta len (transform zeta lens h) :=
    residues_shift hlen powers (residues h) (residues h.shift)
  have one : transform zeta lens .one = Vector.ofFn fun j => if j.val % len = 0 then 1 else 0 := by
    refine Poly.ext_at fun j hj => ?_
    have pos : 0 < 256 / len ∧ 0 < len := by
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hlen
      rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [residues .one j hj, residue, Poly.at_ofFn _ _ hj]
    generalize root zeta len (j / len) = x
    -- Only the term for t = 0 can have the coefficient 1.
    rw [total_congr (G := fun t => (x ^ t * if j % len = 0 then 1 else 0) * if 0 = t then 1 else 0) fun t ht => ?_, total_single,
      ite_eq_left pos.1, Field.pow_zero]
    · grind
    · have inside : t * len + j % len < 256 := by
        have := Nat.mul_le_mul_right len (show t + 1 ≤ 256 / len by omega)
        have := Nat.div_mul_le_self 256 len
        have := Nat.mod_lt j pos.2
        rw [Nat.add_mul] at *
        omega
      rw [Poly.at_one _ inside]
      by_cases first : t = 0
      · subst first
        simp only [Nat.zero_mul, Nat.zero_add, Field.pow_zero, ite_true]; grind
      · have : t * len + j % len ≠ 0 := by have := Nat.mul_pos (Nat.pos_of_ne_zero first) pos.2; omega
        rw [ite_eq_right this, ite_eq_right (Ne.symm first)]; grind
  have zero (c : Poly q) : M .zero c = .zero := by
    have none_ (f : Poly q) : f.scale 0 = .zero := Poly.ext_at fun j hj => by rw [Poly.at_scale _ _ _ hj, Poly.at_zero]; grind
    have := hM.scale 0 .zero c
    rwa [none_, none_] at this
  -- Both sides are Σ f[i] · (X^i g), as residues.
  have shifts (i : Nat) : M (transform zeta lens (Poly.one.shifts i)) (transform zeta lens g) = transform zeta lens (g.shifts i) := by
    induction i with
    | zero => simp only [Poly.shifts]; rw [one, hM.one]
    | succ i ih => simp only [Poly.shifts]; rw [shift, hM.step, ih, shift]
  have sums (n : Nat) : M (Poly.sum n fun i => (transform zeta lens (Poly.one.shifts i)).scale (f.at i)) (transform zeta lens g) =
      Poly.sum n fun i => (transform zeta lens (g.shifts i)).scale (f.at i) := by
    induction n with
    | zero => exact zero _
    | succ n ih => rw [Poly.sum, Poly.sum, hM.add, ih, hM.scale, shifts]
  have whole (h : Poly q) : transform zeta lens (f.mul h) = Poly.sum 256 fun i => (transform zeta lens (h.shifts i)).scale (f.at i) := by
    rw [Poly.mul, transform_sum zeta lens hl]
    exact Poly.sum_congr fun i => transform_scale zeta lens hl _ _
  rw [whole g, ← sums, ← whole, Poly.mul_one]

end Crypto.Lattice
