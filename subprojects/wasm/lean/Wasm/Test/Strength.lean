import Wasm.Utf8

/-!
# What the theorems refuse

A theorem can be true and say too little. So each statement here is a predicate of what it is about, which ours satisfies, and
something wrong is shown not to (spec 005 FR13).
-/

namespace Wasm.Test

/-! ## The function that is written by hand -/

/-- What `Spec.utf8single_iff` says of an encoder: the clauses of `$utf8single` hold of its bytes, and of no others. -/
def Encodes (encode : Char → List Byte) : Prop := ∀ ch bs, Spec.utf8single_clauses ch bs ↔ bs = encode ch

/-- spec 016 FR1: ours does. -/
theorem utf8_spec : Encodes Spec.utf8single := fun _ _ => Spec.utf8single_iff

/-- spec 016 FR1: an encoder that gives one byte for each character is refused, though it is right for the first 128. -/
theorem one_byte_is_refused : ¬Encodes fun ch => [UInt8.ofNat ch.toNat] := fun h => by
  have := (h 'é' _).mpr rfl
  exact absurd ((utf8_spec 'é' _).mp this) (by decide +kernel)

/-- spec 016 FR1: and so is one that gives a character more bytes than it needs: 0 as C0 80. -/
theorem overlong_is_refused : ¬Encodes fun ch => if ch.toNat = 0 then [0xC0, 0x80] else Spec.utf8single ch := fun h => by
  have := (h (Char.ofNat 0) _).mpr rfl
  exact absurd ((utf8_spec _ _).mp this) (by decide +kernel)

end Wasm.Test
