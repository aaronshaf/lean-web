import EcmaEngine.SortedStepsTest

/-!
# Five values of a TypedArray come out in order: the first five parts

The others are in `SortedTyped2Test`, so that nobody waits for all nine of them one after the other (spec 003 FR17). -/

namespace EcmaEngine.SortedTest

theorem typed_5_0 : allSorted n%"Typed" 5 (part 5 0) = true := by decide +kernel
theorem typed_5_1 : allSorted n%"Typed" 5 (part 5 1) = true := by decide +kernel
theorem typed_5_2 : allSorted n%"Typed" 5 (part 5 2) = true := by decide +kernel
theorem typed_5_3 : allSorted n%"Typed" 5 (part 5 3) = true := by decide +kernel
theorem typed_5_4 : allSorted n%"Typed" 5 (part 5 4) = true := by decide +kernel

end EcmaEngine.SortedTest
