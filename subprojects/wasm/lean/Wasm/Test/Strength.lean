import Wasm.Undefined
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

/-! ## From clause to clause -/

/-- What `Wasm.Undefined` says of a way to read clauses: on every lane of a vector it gives what the generated functions do. -/
def Reads (read : {α : Type} → List (Tried α) → Option α) : Prop :=
  ∀ (lt : LaneType) (sx : Sx) (i_1 i_2 : iN (Spec.lsizenn lt)),
    read (Spec.iabs__tried _ i_1) = Spec.iabs_ _ i_1 ∧ read (Spec.imin__tried _ sx i_1 i_2) = Spec.imin_ _ sx i_1 i_2 ∧
      read (Spec.imax__tried _ sx i_1 i_2) = Spec.imax_ _ sx i_1 i_2

/-- spec 016 FR1: both of the official readings do. -/
theorem both_readings : Reads firstTaken ∧ Reads firstStrict :=
  ⟨fun _ _ _ _ => ⟨(Spec.iabs__eq_first ..).symm, (Spec.imin__eq_first ..).symm, (Spec.imax__eq_first ..).symm⟩,
    fun lt _ _ _ => ⟨iabs_strict (lanes_have_a_width lt) _, imin_strict (lanes_have_a_width lt) _ _ _, imax_strict (lanes_have_a_width lt) _ _ _⟩⟩

/-- spec 016 FR1: one that tries the clauses from the last on is refused: the absolute value of 1 would be -1. -/
theorem from_the_last_is_refused : ¬Reads fun clauses => firstTaken clauses.reverse := fun h =>
  absurd (h .I8 .S 1 0).1 (by decide +kernel)

/-- spec 016 FR1: and so is one that only tries the first clause. -/
theorem only_the_first_is_refused : ¬Reads fun clauses => firstTaken (clauses.take 1) := fun h =>
  absurd (h .I8 .S 255 0).1 (by decide +kernel)

/-! ## What the reading of undefined premises is about -/

/-- What `functions_with_undefined_premises` and `uses_that_matter` say of the list that the generator writes. -/
def IsKnown (all : List (String × List String)) : Prop :=
  all.map (·.1) = ["iabs_", "idiv_", "imax_", "imin_", "inv_signed_", "irelaxed_swizzle_lane_", "sat_s_", "signed_"] ∧
    all.filter (·.1 ∈ ["iabs_", "imax_", "imin_", "sat_s_"]) =
      [("iabs_", ["vunop_"]), ("imax_", ["vbinop_"]), ("imin_", ["vbinop_"]), ("sat_s_", ["iadd_sat_", "isub_sat_"])]

/-- spec 016 FR1: this version's is known. -/
theorem is_known : IsKnown Spec.withUndefinedPremises := ⟨functions_with_undefined_premises, uses_that_matter⟩

/-- spec 016 FR1: one more function in it is refused, and so is one more use of a function where the reading matters. -/
theorem something_new_is_refused : ¬IsKnown (Spec.withUndefinedPremises ++ [("new", [])]) ∧
    ¬IsKnown (Spec.withUndefinedPremises.map fun (f, users) => (f, if f = "iabs_" then "unop_" :: users else users)) := by
  constructor <;> intro h
  · exact absurd h.1 (by decide +kernel)
  · exact absurd h.2 (by decide +kernel)

/-- What `readings_differ_at_zero` says of the strict reading, and what `saturating_sums` says of it. -/
def DiffersAtZero (read : {α : Type} → List (Tried α) → Option α) : Prop :=
  read (Spec.sat_s__tried 0 5) = none ∧ Spec.sat_s_ 0 5 = 5 ∧ read (Spec.iabs__tried 0 0) = none ∧ Spec.iabs_ 0 0 = some 0 ∧
    read (Spec.imin__tried 0 .S 0 0) = none ∧ Spec.imin_ 0 .S 0 0 = some 0 ∧ read (Spec.imax__tried 0 .S 0 0) = none ∧ Spec.imax_ 0 .S 0 0 = some 0
def Saturates (read : {α : Type} → List (Tried α) → Option α) : Prop := ∀ (N : Nat) (i_1 i_2 : iN N),
  (do let n ← Spec.signed_ N i_1.toNat
      let m ← Spec.signed_ N i_2.toNat
      let k ← read (Spec.sat_s__tried N (n + m))
      uN.mk? N (← Spec.inv_signed_ N k)) = Spec.iadd_sat_ N .S i_1 i_2 ∧
    (do let n ← Spec.signed_ N i_1.toNat
        let m ← Spec.signed_ N i_2.toNat
        let k ← read (Spec.sat_s__tried N (n - m))
        uN.mk? N (← Spec.inv_signed_ N k)) = Spec.isub_sat_ N .S i_1 i_2

/-- spec 016 FR1: the strict reading has both. -/
theorem strict_differs_and_saturates : DiffersAtZero firstStrict ∧ Saturates firstStrict := ⟨readings_differ_at_zero, saturating_sums⟩

/-- spec 016 FR1: at the width 0 the other reading is refused, which is the one that is generated: so the two are not the same. -/
theorem the_other_reading_is_refused : ¬DiffersAtZero firstTaken := fun h => absurd h.1 (by decide +kernel)

/-- spec 016 FR1: a sum whose clauses are tried from the last on is refused: 127 + 1 would have no result with 8 bits, and not 127. -/
theorem a_sum_from_the_last_is_refused : ¬Saturates fun clauses => firstTaken clauses.reverse := fun h =>
  absurd (h 8 127 1).1 (by decide +kernel)

/-- What `lanes_have_a_width` says of the widths of lanes. -/
def HaveWidths (width : LaneType → Nat) : Prop := ∀ lt, 1 ≤ width lt

/-- spec 016 FR1: this version's are. -/
theorem widths : HaveWidths Spec.lsizenn := lanes_have_a_width

/-- spec 016 FR1: a lane without bits is refused. -/
theorem no_bits_are_refused : ¬HaveWidths fun lt => Spec.lsizenn lt - 8 := fun h => absurd (h .I8) (by decide)

end Wasm.Test
