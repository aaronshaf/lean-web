import EcmaEngine.SortedStepsTest

/-!
# Five values of an array come out in order: the last four parts

The others are in `SortedArray1Test` (spec 003 FR17). -/

namespace EcmaEngine.SortedTest

theorem array_5_5 : allSorted n%"Array" 5 (part 5 5) = true := by decide +kernel
theorem array_5_6 : allSorted n%"Array" 5 (part 5 6) = true := by decide +kernel
theorem array_5_7 : allSorted n%"Array" 5 (part 5 7) = true := by decide +kernel
theorem array_5_8 : allSorted n%"Array" 5 (part 5 8) = true := by decide +kernel

end EcmaEngine.SortedTest
