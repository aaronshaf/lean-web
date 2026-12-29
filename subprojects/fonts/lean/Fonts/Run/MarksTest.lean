import Fonts.Run.Tables

/-!
# How `fonts/tables` counts the bytes of a table, in the kernel

The suite says that a table is read whole by what `Fonts.Run.Marks` counts. What it passes over, no font of the corpus would show.
-/

namespace Fonts.Run.MarksTest

/-- The marks of a table of six bytes at 100 after numbers of these sizes were read at these places, with how many share bytes and how many
are not in the table. -/
def after (numbers : List (Nat × Nat)) : List UInt8 × Nat × Nat :=
  let m := numbers.foldl (init := { start := 100, bytes := ⟨.replicate 6 0⟩ : Marks }) fun m (position, size) => m.read position size
  (m.bytes.data.toList, m.shared, m.outside)

/-- spec 064 FR1: the same number twice is one, and two that have only some of their bytes in common are counted, wherever one begins in the
other. Numbers beside each other are not. -/
theorem numbers_that_share_bytes :
    after [(100, 2), (100, 2)] = ([1, 2, 0, 0, 0, 0], 0, 0) ∧ after [(100, 2), (101, 2)] = ([1, 2, 0, 0, 0, 0], 1, 0) ∧
    after [(100, 2), (100, 1)] = ([1, 2, 0, 0, 0, 0], 1, 0) ∧ after [(100, 1), (100, 2)] = ([1, 0, 0, 0, 0, 0], 1, 0) ∧
    after [(100, 4), (102, 2)] = ([1, 2, 2, 2, 0, 0], 1, 0) ∧ after [(101, 1), (100, 2)] = ([0, 1, 0, 0, 0, 0], 1, 0) ∧
    after [(100, 4), (104, 1), (105, 1)] = ([1, 2, 2, 2, 1, 1], 0, 0) := by
  decide +kernel

/-- spec 064 FR1: a number that is not in the table is counted, also when only its first or its last byte is outside. -/
theorem numbers_outside_of_a_table :
    after [(104, 2)] = ([0, 0, 0, 0, 1, 2], 0, 0) ∧ after [(105, 2)] = ([0, 0, 0, 0, 0, 0], 0, 1) ∧
    after [(106, 1)] = ([0, 0, 0, 0, 0, 0], 0, 1) ∧ after [(99, 2)] = ([0, 0, 0, 0, 0, 0], 0, 1) ∧
    after [(0, 1), (200, 4)] = ([0, 0, 0, 0, 0, 0], 0, 2) := by
  decide +kernel

/-- spec 064 FR1: what nothing reads is given by ranges, and a range has only zeros when each of its bytes in the file is 0. -/
theorem ranges_that_nothing_reads :
    let unread (numbers : List (Nat × Nat)) (bytes : List Nat) :=
      let m := numbers.foldl (init := { start := 100, bytes := ⟨.replicate 6 0⟩ : Marks }) fun m (position, size) => m.read position size
      (m.unread (bytes[·]?.getD 0)).toList
    unread [(101, 2)] [0, 7, 7, 0, 0, 0] = [(0, 1, true), (3, 3, true)] ∧
    unread [(101, 2)] [9, 7, 7, 0, 5, 0] = [(0, 1, false), (3, 3, false)] ∧
    unread [(101, 2)] [0, 7, 7, 5, 0, 0] = [(0, 1, true), (3, 3, false)] ∧ unread [(100, 4), (104, 2)] [] = [] := by
  decide +kernel

end Fonts.Run.MarksTest
