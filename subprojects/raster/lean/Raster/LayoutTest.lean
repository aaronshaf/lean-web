import Raster.Layout

/-!
# Tests of layouts

`Layout.of_iff` says for every layout that it reads what it writes and nothing else. What it does not say is which bytes those are.
-/

namespace Raster.LayoutTest

/-- spec 066 FR18: a number of three bytes in both orders, up to the largest one, and never beyond the end. -/
theorem numbers_have_two_orders :
    let bytes : ByteArray := ⟨#[1, 2, 3]⟩
    (Layout.number 3).of bytes = some 0x010203 ∧ (Layout.little 3).of bytes = some 0x030201 ∧
    (Layout.number 3).write 0x010203 = bytes ∧ (Layout.little 3).write 0x030201 = bytes ∧
    (Layout.number 3).fits 0xFFFFFF ∧ ¬(Layout.number 3).fits 0x1000000 ∧ ¬(Layout.little 3).fits 0x1000000 ∧
    (Layout.number 4).of bytes = none ∧ (Layout.number 2).of bytes = none ∧ (Layout.number 2).read bytes 1 3 = some (0x0203, 3) ∧
    (Layout.number 2).read bytes 1 2 = none := by
  decide +kernel

/-- GIF's packed fields of a logical screen (GIF89a §18): a flag, three bits, a flag and three bits. -/
def packed : Layout .own (Bool × Nat × Bool × Nat) :=
  .bigBits (.pair .flag <| .pair (.number 3) <| .pair .flag (.number 3))

/-- spec 066 FR18: fields inside of a byte, the first one in the highest bits, and numbers with a sign. -/
theorem fields_stand_inside_of_bytes :
    packed.of ⟨#[0b1_011_0_110]⟩ = some (true, 3, false, 6) ∧ packed.write (true, 3, false, 6) = ⟨#[0b1_011_0_110]⟩ ∧
    ¬packed.fits (true, 8, false, 6) ∧
    (Layout.bigBits (.pair (.signed 4) (.signed 4))).of ⟨#[0xF7]⟩ = some (-1, 7) ∧
    (Layout.bigBits (.pair (.signed 4) (.signed 4))).write (-8, 0) = ⟨#[0x80]⟩ ∧
    -- Over the bounds of bytes, and in the other order of them.
    (Layout.bigBits (.pair (.number 4) (.number 12))).of ⟨#[0x12, 0x34]⟩ = some (1, 0x234) ∧
    (Layout.littleBits (.pair (.number 4) (.number 12))).of ⟨#[0x12, 0x34]⟩ = some (3, 0x412) := by
  decide +kernel

/-- A part of so many bytes whose length stands before it, as boxes and chunks have it: a kind, and what is left of it. -/
def part : Layout .own (Nat × ByteArray) :=
  .counted (.number 1) (fun length => .sized length (.pair (.number 1) .rest)) (fun x => x.2.size + 1)
    (by
      intro n x h
      have h := of_decide_eq_true (Bool.and_eq_true_iff.1 h).2
      change (bigEndianBytes 1 x.1 ++ x.2).size = n at h
      rw [ByteArray.size_append, size_bigEndianBytes] at h
      omega)

/-- spec 066 FR18: what goes to the end of a part stops there, and what follows it is read. -/
theorem parts_have_their_length :
    (Layout.many part).of ⟨#[3, 7, 8, 9, 1, 5, 2, 0, 0]⟩ = some #[(7, ⟨#[8, 9]⟩), (5, .empty), (0, ⟨#[0]⟩)] ∧
    (Layout.many part).of ⟨#[3, 7, 8]⟩ = none ∧ (Layout.many part).of ⟨#[0]⟩ = none ∧ part.write (7, ⟨#[8, 9]⟩) = ⟨#[3, 7, 8, 9]⟩ := by
  decide +kernel

/-- spec 066 FR18: a number of values that stands before them, texts, bytes that have to be there, and what is not known. -/
theorem fields_follow_one_another :
    let pairs : Layout .own (Array Nat) := .counted (.little 1) (fun n => .array n (.little 2)) (·.size)
      (fun _ _ h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).1)
    pairs.of ⟨#[2, 1, 0, 0, 1]⟩ = some #[1, 256] ∧ pairs.of ⟨#[2, 1, 0, 0]⟩ = none ∧ pairs.write #[1, 256] = ⟨#[2, 1, 0, 0, 1]⟩ ∧
    (Layout.pair (.exactly ⟨#[1, 2]⟩) .rest).of ⟨#[1, 2, 3]⟩ = some ((), ⟨#[3]⟩) ∧
    (Layout.pair (.exactly ⟨#[1, 2]⟩) .rest).of ⟨#[1, 3, 3]⟩ = none ∧
    (Layout.pair (.text 1 (some 2)) .rest).of ⟨#[65, 0, 0]⟩ = some (⟨#[65]⟩, ⟨#[0]⟩) ∧ (Layout.text 1 (some 2)).of ⟨#[0]⟩ = none ∧
    (Layout.text 1 (some 2)).of ⟨#[1, 1, 1, 0]⟩ = none ∧ (Layout.text 0 none).of ⟨#[1, 1]⟩ = none ∧
    (Layout.never : Layout .own Nat).of ⟨#[]⟩ = none ∧ (Layout.many (.bytes 0)).of ⟨#[1]⟩ = none ∧ (Layout.many (.number 1)).of .empty = some #[] := by
  decide +kernel

/-- Records behind their number and the size of each, as profiles of colors and boxes have them. -/
def records : Layout .own (Array Nat) :=
  .counted (.pair (.number 1) (.exactly ⟨#[2]⟩)) (fun head => .array head.1 (.number 2)) (fun x => (x.size, ()))
    fun _ _ h => Prod.ext (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1) rfl

/-- spec 066 FR18: what says how the rest stands can have several parts. -/
theorem heads_have_several_parts :
    records.of ⟨#[2, 2, 0, 7, 1, 0]⟩ = some #[7, 256] ∧ records.write #[7, 256] = ⟨#[2, 2, 0, 7, 1, 0]⟩ ∧
    records.of ⟨#[2, 3, 0, 7, 1, 0]⟩ = none ∧ records.of ⟨#[3, 2, 0, 7, 1, 0]⟩ = none := by
  decide +kernel

/-- spec 066 FR18: what a file names is read where it stands, and a place that is not whole inside of the file has nothing, whatever the
layout is. -/
theorem places_are_inside_of_the_file :
    let data : ByteArray := ⟨#[1, 2, 3]⟩
    (Layout.number 2).readAt data 1 3 = some (0x0203, 3) ∧ (Layout.number 2).readAt data 2 3 = none ∧ (Layout.number 2).readAt data 2 4 = none ∧
    (Layout.bytes 9).readAt data 0 9 = none ∧ Layout.rest.readAt data 1 9 = none ∧ Layout.rest.readAt data 1 2 = some (⟨#[2]⟩, 2) ∧
    (Layout.text 0 none).readAt data 0 9 = none ∧ (Layout.array 9 (.number 1)).readAt data 0 9 = none ∧ Layout.rest.readAt data 4 3 = none ∧
    Layout.nothing.readAt data 3 3 = some ((), 3) := by
  decide +kernel

end Raster.LayoutTest
