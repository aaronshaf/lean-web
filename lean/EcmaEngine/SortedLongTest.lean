import EcmaEngine.SortedStepsTest

/-!
# Longer Lists come out in order

Examples of Lists that are long enough for the steps that find runs and merge them (`EcmaEngine.SortedStepsTest`).
-/

namespace EcmaEngine.SortedTest

open Ecma

/-- Whether the steps put as many integers as there are ranks in order. -/
def sorts (ranks : List Nat) : Bool := (sorted n%"Array" ranks.length fun _ => answer ranks).any (isInOrder ranks)

/-- `n` integers from `a` on. -/
def up (a n : Nat) : List Nat := (List.range n).map (a + ·)

/-- `n` integers down to `a` + 1. -/
def down (a n : Nat) : List Nat := (List.range n).map (a + n - ·)

/-- spec 012 FR8 (§23.1.3.30.1): a List of eight equal values is one run, as it stands. -/
theorem equal_values_stay : sorts (List.replicate 8 0) = true := by decide +kernel
/-- spec 012 FR8 (§23.1.3.30.1): one in the opposite order is one run, turned round. -/
theorem a_list_in_the_opposite_order : sorts (down 0 9) = true := by decide +kernel
/-- spec 012 FR8 (§23.1.3.30.1): from 64 values on there are several runs, which are merged from the right here, … -/
theorem two_runs_from_the_right : sorts (up 184 29 ++ down 167 36) = true := by decide +kernel
/-- … and from the left here, with values that are equal in both. -/
theorem two_runs_from_the_left : sorts (up 0 23 ++ [0, 1] ++ List.replicate 11 0 ++ (List.range 32).map (· / 9 + 1)) = true := by decide +kernel
/-- spec 012 FR8 (§23.1.3.30.1): one value behind a run that is in order already. -/
theorem one_value_behind_a_run : sorts (up 0 64 ++ [5]) = true := by decide +kernel
/-- spec 012 FR8 (§23.1.3.30.1): three runs, of which the two that are short are merged first. -/
theorem three_runs : sorts (up 100 40 ++ up 60 33 ++ up 0 55) = true := by decide +kernel

end EcmaEngine.SortedTest
