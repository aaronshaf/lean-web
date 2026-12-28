import Ecma.Notation.Utf16

/-!
# The code units of a packed sequence

What `Ecma.Utf16` holds, as a list, and the operations on packed sequences (§6.1.4). They are a few
operations on natural numbers each.
-/

namespace Ecma.Utf16

/-- The first `n` units of a packed number, the first first. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, bits => Nat.mod bits 65536 :: unpack n (Nat.div bits 65536)

/-- The code units, in order. -/
def units (s : Utf16) : List Nat := unpack s.length s.bits

theorem length_unpack : ∀ n bits, (unpack n bits).length = n
  | 0, _ => rfl
  | n + 1, bits => by simp [unpack, length_unpack n]

theorem length_units (s : Utf16) : s.units.length = s.length := length_unpack ..

theorem unpack_lt : ∀ n bits, ∀ u ∈ unpack n bits, u < 65536
  | 0, _, _, h => by simp [unpack] at h
  | n + 1, bits, u, h => by
    simp only [unpack, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact unpack_lt n _ u h

theorem units_lt (s : Utf16) : ∀ u ∈ s.units, u < 65536 := unpack_lt s.length s.bits

theorem unpack_packBits : ∀ us : List Nat, (∀ u ∈ us, u < 65536) →
    unpack us.length (packBits us) = us
  | [], _ => rfl
  | u :: us, h => by
    have hu : u < 65536 := h u (by simp)
    have ih := unpack_packBits us fun v hv => h v (by simp [hv])
    have h1 : (u % 65536 + 65536 * packBits us) % 65536 = u := by omega
    have h2 : (u % 65536 + 65536 * packBits us) / 65536 = packBits us := by omega
    show Nat.mod _ _ :: unpack us.length (Nat.div _ _) = u :: us
    simp only [packBits]
    rw [show Nat.mod (u % 65536 + 65536 * packBits us) 65536 = u from h1,
      show Nat.div (u % 65536 + 65536 * packBits us) 65536 = packBits us from h2, ih]

theorem units_ofUnits (us : List Nat) (h : ∀ u ∈ us, u < 65536) : (ofUnits us).units = us :=
  unpack_packBits us h

theorem packBits_unpack : ∀ n bits, bits < 2 ^ (16 * n) → packBits (unpack n bits) = bits
  | 0, bits, h => by simp at h; simp [unpack, packBits, h]
  | n + 1, bits, h => by
    have hd : bits / 65536 < 2 ^ (16 * n) := by
      rw [Nat.mul_succ, Nat.pow_add] at h
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    show (bits % 65536) % 65536 + 65536 * packBits (unpack n (bits / 65536)) = bits
    rw [packBits_unpack n _ hd]
    omega

/-- Equal units make equal sequences: the packed form has one representation per sequence. -/
theorem ext_units {s t : Utf16} (h : s.units = t.units) : s = t := by
  have hl : s.length = t.length := by rw [← length_units s, h, length_units]
  have hs := packBits_unpack s.length s.bits (by simpa [Nat.blt_eq] using s.valid)
  have ht := packBits_unpack t.length t.bits (by simpa [Nat.blt_eq] using t.valid)
  have hb : s.bits = t.bits := by
    rw [← hs, ← ht]; exact congrArg packBits h
  cases s; cases t; simp_all

theorem units_inj {s t : Utf16} : s.units = t.units ↔ s = t := ⟨ext_units, congrArg _⟩

end Ecma.Utf16
