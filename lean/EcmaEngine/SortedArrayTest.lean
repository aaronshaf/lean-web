import EcmaEngine.SortedStepsTest

/-!
# Five values of an array come out in order

The kernel runs the steps of a sort for all 541 orders of five values (`EcmaEngine.SortedStepsTest`). Each part of these is a theorem of its own, for the kernel keeps what it has worked out until one ends (spec 003 FR17).
-/

namespace EcmaEngine.SortedTest

theorem array_5_0 : allSorted n%"Array" 5 (part 5 0) = true := by decide +kernel
theorem array_5_1 : allSorted n%"Array" 5 (part 5 1) = true := by decide +kernel
theorem array_5_2 : allSorted n%"Array" 5 (part 5 2) = true := by decide +kernel
theorem array_5_3 : allSorted n%"Array" 5 (part 5 3) = true := by decide +kernel
theorem array_5_4 : allSorted n%"Array" 5 (part 5 4) = true := by decide +kernel
theorem array_5_5 : allSorted n%"Array" 5 (part 5 5) = true := by decide +kernel
theorem array_5_6 : allSorted n%"Array" 5 (part 5 6) = true := by decide +kernel
theorem array_5_7 : allSorted n%"Array" 5 (part 5 7) = true := by decide +kernel
theorem array_5_8 : allSorted n%"Array" 5 (part 5 8) = true := by decide +kernel

/-- spec 012 FR8 (§23.1.3.30.1): the steps put five values in order, whatever their order is. -/
theorem array_5 {ranks : List Nat} : ranks ∈ orders 5 → ∃ os, ranks ∈ os ∧ allSorted n%"Array" 5 os = true := of_parts fun
  | 0, _ => array_5_0
  | 1, _ => array_5_1
  | 2, _ => array_5_2
  | 3, _ => array_5_3
  | 4, _ => array_5_4
  | 5, _ => array_5_5
  | 6, _ => array_5_6
  | 7, _ => array_5_7
  | 8, _ => array_5_8

end EcmaEngine.SortedTest
