import EcmaEngine.SortedStepsTest

/-!
# Five values of an array come out in order: the first five parts

The others are in `SortedArray2Test`, so that nobody waits for all nine of them one after the other (spec 003 FR17). -/

namespace EcmaEngine.SortedTest

theorem array_5_0 : allSorted n%"Array" 5 (part 5 0) = true := by decide +kernel
theorem array_5_1 : allSorted n%"Array" 5 (part 5 1) = true := by decide +kernel
theorem array_5_2 : allSorted n%"Array" 5 (part 5 2) = true := by decide +kernel
theorem array_5_3 : allSorted n%"Array" 5 (part 5 3) = true := by decide +kernel
theorem array_5_4 : allSorted n%"Array" 5 (part 5 4) = true := by decide +kernel

end EcmaEngine.SortedTest
