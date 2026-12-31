import EcmaEngine.SortedStepsTest

/-!
# Five values of a TypedArray come out in order: the last four parts

The others are in `SortedTyped1Test` (spec 003 FR17). -/

namespace EcmaEngine.SortedTest

theorem typed_5_5 : allSorted n%"Typed" 5 (part 5 5) = true := by decide +kernel
theorem typed_5_6 : allSorted n%"Typed" 5 (part 5 6) = true := by decide +kernel
theorem typed_5_7 : allSorted n%"Typed" 5 (part 5 7) = true := by decide +kernel
theorem typed_5_8 : allSorted n%"Typed" 5 (part 5 8) = true := by decide +kernel

end EcmaEngine.SortedTest
