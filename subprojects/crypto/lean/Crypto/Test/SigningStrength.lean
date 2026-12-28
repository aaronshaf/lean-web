import Crypto.Lattice.Signing
import Crypto.Test.MlDsa

/-!
# What the theorems about ML-DSA's rounding, encodings and signatures refuse

As `Test/DsaStrength.lean` does for the transform and sampling (spec 005 FR13).
-/

namespace Crypto.Test.SigningStrength

open Crypto Crypto.MlDsa

/-! ## Hints -/

/-- What `MlDsa.useHint_makeHint` says of UseHint: with the hint for z and r, it gives HighBits(r + z), for every r and every z of size up
to γ₂. -/
def UsesHint (U : Nat → Bool → Field q → Nat) : Prop :=
  ∀ {g r} {n : Int}, IsGamma2 g → n.natAbs ≤ g → U g (makeHint g (n : Field q) r) r = highBits g (r + (n : Field q))

/-- spec 063 FR7: ours does. -/
theorem usesHint_spec : UsesHint useHint := fun hg hn => useHint_makeHint hg hn

/-- UseHint without going around: r₁ + 1 and r₁ - 1 not modulo m (Algorithm 40, steps 3 and 4). -/
def noWrap (gamma2 : Nat) (h : Bool) (r : Field q) : Nat :=
  let (r1, r0) := decompose gamma2 r
  if h ∧ 0 < r0 then (r1 + 1).toNat else if h ∧ r0 ≤ 0 then (r1 - 1).toNat else r1.toNat

/-- spec 063 FR7: it is refused at the top, where r₁ = 43 and the sum goes around to 0. -/
theorem no_wrap_is_refused : ¬ UsesHint noWrap := fun h => by
  have := h (g := 95232) (r := 8285184) (n := 95232) (Or.inl rfl) (by decide)
  exact absurd this (by decide +kernel)

/-- What `MlDsa.highBits_add` says of HighBits: a small number does not change it, when the low bits are far enough from their ends. -/
def Stable (H : Nat → Field q → Nat) : Prop :=
  ∀ {g b r} {n : Int}, IsGamma2 g → n.natAbs ≤ b → (lowBits g r).natAbs < g - b → H g (r + (n : Field q)) = H g r

/-- spec 063 FR7: ours does. -/
theorem stable_spec : Stable highBits := fun hg hn hl => highBits_add hg hn hl

/-- HighBits without the special case of Algorithm 36, steps 3 to 5: r₁ = (q - 1) / (2 γ₂) at the top. -/
def noSpecialCase (gamma2 : Nat) (r : Field q) : Nat := ((r.val - modPm r.val (2 * gamma2)) / (2 * gamma2)).toNat

/-- spec 063 FR7: it is refused: q - 2 and q - 2 + 3, which is 1, have the high bits 0, and it gives 44 for q - 2, which is not even below
(q - 1) / (2 γ₂). -/
theorem no_special_case_is_refused : ¬ Stable noSpecialCase := fun h => by
  have := h (g := 95232) (b := 3) (r := 8380415) (n := 3) (Or.inl rfl) (by decide) (by decide +kernel)
  exact absurd this (by decide +kernel)

/-! ## Encodings -/

/-- What `MlDsa.hintUnpack_hintPack` and `MlDsa.hintPack_hintUnpack` say of the encoding of hints: what is written is read back, and what is
read is what was written. -/
def HintsOnce (unpack : (k omega : Nat) → ByteArray → Option (Hint k)) : Prop :=
  (∀ {k omega} (h : Hint k), omega < 256 → ones h ≤ omega → unpack k omega (hintPack omega h) = some h) ∧
    ∀ {k omega y h}, omega < 256 → y.size = omega + k → unpack k omega y = some h → hintPack omega h = y

/-- spec 063 FR7: ours does. -/
theorem hints_once_spec : HintsOnce hintUnpack :=
  ⟨fun h ho few => hintUnpack_hintPack ho h few, fun ho hy read => hintPack_hintUnpack ho hy read⟩

/-- HintBitUnpack without the check that the bytes after the last place are 0 (Algorithm 21, steps 16 and 17). -/
def noTrailingCheck (k omega : Nat) (y : ByteArray) : Option (Hint k) := do
  let (lists, _) ← hintUnpackFrom omega y ((List.range k).map fun i => (y.get! (omega + i)).toNat) 0
  return Vector.ofFn fun i => let here := lists.getD i.val []; Vector.ofFn fun j => here.contains j.val

/-- With one polynomial and ω = 1: the bytes 1 and 0, a place that is left out and an end of 0. -/
def stray : ByteArray := (ByteArray.empty.push 1).push 0

set_option maxRecDepth 100000 in
/-- It reads them as the hint of zeros, which is written as two zeros. -/
theorem stray_read : (noTrailingCheck 1 1 stray).map (hintPack 1) = some (zeros 2) := by decide +kernel

/-- spec 063 FR7: it is refused: the hint that it reads is written otherwise. -/
theorem no_trailing_check_is_refused : ¬ HintsOnce noTrailingCheck := fun h => by
  obtain ⟨hint, read⟩ : ∃ x, noTrailingCheck 1 1 stray = some x := Option.isSome_iff_exists.mp (by
    have := stray_read
    cases e : noTrailingCheck 1 1 stray <;> simp_all)
  have packed := stray_read
  rw [read, Option.map_some, Option.some.injEq] at packed
  have back := h.2 (by decide) (by decide +kernel) read
  rw [packed] at back
  exact absurd back (by decide +kernel)

/-- spec 063 FR7: HintBitUnpack that reads nothing passes `MlDsa.hintPack_hintUnpack`, and is refused by `MlDsa.hintUnpack_hintPack`. -/
theorem reading_nothing_is_refused : ¬ HintsOnce fun _ _ _ => none := fun h => by
  have := h.1 (k := 0) (omega := 0) #v[] (by decide) (by decide)
  simp at this

/-- What `MlDsa.bitUnpack_bitPack` says of BitUnpack: what BitPack writes is read back, for coefficients in their range. -/
def Unpacks (U : Nat → Nat → ByteArray → Poly) : Prop := ∀ {a b w}, InRange a b w → U a b (bitPack a b w) = w

/-- spec 063 FR7: ours does. -/
theorem unpacks_spec : Unpacks bitUnpack := fun h => bitUnpack_bitPack h

/-- BitUnpack that reads b + x where BitPack wrote b - x. -/
def plusInstead (a b : Nat) (v : ByteArray) : Poly :=
  let top : Field q := b
  (Lattice.unpack (bitlen (a + b)) v).map fun (x : Nat) => top + (x : Field q)

/-- spec 063 FR7: it is refused by the polynomial 0, with a = 0 and b = 1: it reads 2. -/
theorem plus_instead_is_refused : ¬ Unpacks plusInstead := fun h => by
  have zero_in : InRange 0 1 (.zero : Poly) := fun i hi => by rw [Lattice.Poly.at_zero]; decide
  have same := congrArg (Lattice.Poly.at · 0) (h zero_in)
  simp only [plusInstead, bitPack] at same
  rw [Lattice.unpack_pack (bitPack_small zero_in), ← Lattice.Poly.getElem_nat _ (by decide), ← Lattice.Poly.getElem_nat _ (by decide),
    Vector.getElem_map, Vector.getElem_map] at same
  exact absurd same (by decide +kernel)

end Crypto.Test.SigningStrength
