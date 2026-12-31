import EcmaEngine.SortedTyped1Test
import EcmaEngine.SortedTyped2Test

/-!
# Five values of a TypedArray come out in order

The kernel runs the steps of a sort for all 541 orders of five values (`EcmaEngine.SortedStepsTest`). Each part of these is a theorem of its own, for the kernel keeps what it has worked out until one ends (spec 003 FR17).
-/

namespace EcmaEngine.SortedTest

/-- spec 012 FR8 (§23.1.3.30.1): the steps put five values in order, those of a TypedArray, whatever their order is. -/
theorem typed_5 {ranks : List Nat} : ranks ∈ orders 5 → ∃ os, ranks ∈ os ∧ allSorted n%"Typed" 5 os = true := of_parts fun
  | 0, _ => typed_5_0
  | 1, _ => typed_5_1
  | 2, _ => typed_5_2
  | 3, _ => typed_5_3
  | 4, _ => typed_5_4
  | 5, _ => typed_5_5
  | 6, _ => typed_5_6
  | 7, _ => typed_5_7
  | 8, _ => typed_5_8

end EcmaEngine.SortedTest
