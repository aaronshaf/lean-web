import Wasm.Test.BinarySentences

/-!
# What the theorems about the binary format refuse

As in `Wasm.Test.Strength`: each statement is a predicate of what it is about, which ours satisfies, and something wrong is shown not to (spec 005 FR13).
-/

namespace Wasm.Test.BinaryStrength

open Binary Sentences

/-! ## The decoder -/

/-- What `Binary.decode_iff` says of a decoder: it gives a module exactly if the grammar derives it from the bytes, and it is one of release 3.0. -/
def Decodes (read : ByteArray → Except Binary.Error Module) : Prop := ∀ a m, read a = .ok m ↔ Spec.Bmodule a.data.toList m ∧ m.IsRelease

/-- spec 016 FR2, FR16: ours does. -/
theorem decodes : Decodes fun a => decode a := fun _ _ => decode_iff

/-- What decides whether bytes are a module, as a value that can be calculated. -/
theorem Decodes.agrees {read : ByteArray → Except Binary.Error Module} (h : Decodes read) (a : ByteArray) : (read a).isOk = (decode a).isOk := by
  cases e : decode a with
  | ok m => rw [(h a m).mpr (decode_iff.mp e)]
  | error => cases e' : read a with
    | ok m => rw [decode_iff.mpr ((h a m).mp e')] at e; cases e
    | error => rfl

/-- The module without anything. -/
def nothing : ByteArray := after []

/-- spec 016 FR16: a decoder that refuses everything is refused, though what it accepts is right. -/
theorem refusing_everything_is_refused : ¬Decodes fun _ => .error .tooManyLocals := fun h => absurd (h.agrees nothing) (by decide +kernel)

/-- spec 016 FR16: so is one that does not look at what follows the last section. -/
theorem taking_more_is_refused : ¬Decodes fun a => decode (a.extract 0 (a.size - 1)) := fun h => absurd (h.agrees (after [0x00])) (by decide +kernel)

/-- spec 016 FR16, FR13: so is one with a limit that nobody asked for: a function has two locals here. -/
theorem a_limit_is_refused : ¬Decodes fun a => decode a { locals := some 1 } := fun h =>
  absurd (h.agrees (after [0x01, 0x04, 0x01, 0x60, 0x00, 0x00, 0x03, 0x02, 0x01, 0x00, 0x0A, 0x06, 0x01, 0x04, 0x01, 0x02, 0x7F, 0x0B])) (by decide +kernel)

/-- spec 016 FR16: and one that gives another module: the same without its custom sections is right, and without its start function is not. -/
theorem another_module_is_refused : ¬Decodes fun a => (decode a).map fun m => { m with start? := none } := fun h => by
  obtain ⟨m, g⟩ := errorOf_none.mp (show errorOf (after [0x08, 0x01, 0x00]) = none by decide +kernel)
  have none_left : (decode _).map (fun m => { m with start? := none }) = .ok m := (h _ m).mpr g
  rw [decode_iff.mpr g] at none_left
  have start : (decode (after [0x08, 0x01, 0x00])).toOption.map (·.start?.isSome) = some true := by decide +kernel
  rw [decode_iff.mpr g] at start
  have same : ({ m with start? := none } : Module) = m := Except.ok.inj none_left
  rw [← same] at start
  cases start

/-! ## Numbers -/

/-- What `Sentences.unsigned_format` says of which bytes are which number. -/
def Unsigned (derives : (N : Nat) → List Byte → uN N → Prop) : Prop :=
  ∀ N bs v, 0 < N → (derives N bs v ↔ Chain bs ∧ v.toNat = ofGroups bs ∧ bs.length ≤ (N + 6) / 7)

/-- spec 016 FR2: ours are those. -/
theorem unsigned : Unsigned Spec.BuN := fun _ _ _ h => unsigned_format h

/-- spec 016 FR2: a format that has only the shortest way to write a number is refused. -/
theorem only_the_shortest_is_refused : ¬Unsigned fun N bs v => Spec.BuN N bs v ∧ (bs.length = 1 ∨ bs.getLast? ≠ some 0) := fun h => by
  have := ((h 8 [0x83, 0x00] 3 (by decide)).mpr ((unsigned_format (by decide)).mp trailing_zeros_are_allowed.1.2)).2
  revert this; decide

/-- What `Sentences.signed_format` says of which bytes are which number. -/
def Signed (derives : (N : Nat) → List Byte → sN N → Prop) : Prop :=
  ∀ N bs v, 0 < N → (derives N bs v ↔ Chain bs ∧ v.toInt = twosComplement (7 * bs.length) (ofGroups bs) ∧ bs.length ≤ (N + 6) / 7)

/-- spec 016 FR2: ours are those. -/
theorem signed : Signed Spec.BsN := fun _ _ _ h => signed_format h

/-- spec 016 FR2: numbers without a sign are refused in their place. -/
theorem numbers_without_a_sign_are_refused : ¬Signed fun N bs v => Spec.BuN N bs v := fun h => by
  have := ((h 16 [0x7E] (-2) (by decide)).mpr ((signed_format (by decide)).mp trailing_zeros_are_allowed.2.1))
  have := ((unsigned_format (by decide)).mp this).2.1
  revert this; decide

end Wasm.Test.BinaryStrength
