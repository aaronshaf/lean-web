import Wasm.Gen.BinaryValues

/-!
# UTF-8

`$utf8single` of the source says of which bytes a character is the number, and not how to find them. Lean's encoder finds them, and
there are no others.
-/

namespace Wasm

/-- The number in a continuation byte. -/
theorem Spec.cont_eq_some {b : Byte} {n : Nat} : Spec.cont b = some n ↔ b.toNat = 128 + n ∧ n < 64 := by
  unfold Spec.cont
  split
  · rw [Option.some.injEq]; omega
  · simp only [reduceCtorEq, false_iff]; omega

/-- A byte that is given by its number. -/
theorem toNat_ofNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by simpa using Nat.mod_eq_of_lt h

/-- spec 016 FR1: the bytes of a character satisfy the clauses of the source, and no others do. -/
theorem Spec.utf8single_iff {ch : Char} {bs : List Byte} : Spec.utf8single_clauses ch bs ↔ bs = Spec.utf8single ch := by
  have valid : ch.toNat < 0xD800 ∨ 0xDFFF < ch.toNat ∧ ch.toNat < 0x110000 := ch.valid
  have number : ch.val.toNat = ch.toNat := rfl
  unfold Spec.utf8single String.utf8EncodeChar
  simp only [number]
  constructor
  · intro h
    cases h with
    | clause_1 small is =>
      rw [Byte.mk?_eq_some] at is
      rw [ite_eq_left (by omega), ← is, UInt8.ofNat_toNat]
    | clause_2 least most c2 is =>
      rw [Spec.cont_eq_some] at c2
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      · exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
      congr 1
      exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
    | clause_3 range c2 c3 is =>
      rw [Spec.cont_eq_some] at c2 c3
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      · exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
      congr 1
      · exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
      congr 1
      exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
    | clause_4 least most c2 c3 c4 is =>
      rw [Spec.cont_eq_some] at c2 c3 c4
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
      · exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
      congr 1
      · exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
      congr 1
      · exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
      congr 1
      exact UInt8.toNat_inj.mp (by rw [toNat_ofNat (by omega)]; omega)
  · rintro rfl
    have continuation {n : Nat} (h : n < 64) : Spec.cont (UInt8.ofNat (n + 128)) = some n :=
      Spec.cont_eq_some.mpr ⟨by rw [toNat_ofNat (by omega)]; omega, h⟩
    split
    · exact .clause_1 (by omega) (Byte.mk?_eq_some.mpr (toNat_ofNat (by omega)))
    split
    · exact .clause_2 (by omega) (by omega) (continuation (by omega)) (by rw [toNat_ofNat (by omega)]; omega)
    split
    · exact .clause_3 (by omega) (continuation (by omega)) (continuation (by omega)) (by rw [toNat_ofNat (by omega)]; omega)
    · exact .clause_4 (by omega) (by omega) (continuation (by omega)) (continuation (by omega)) (continuation (by omega))
        (by rw [toNat_ofNat (by omega)]; omega)

end Wasm
