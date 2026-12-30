import Run.TemporalRoundedTest

/-!
# The next three rounding modes of Temporal

Each rounds as its name says (`TemporalRoundingTest`). -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

theorem rounded3 : isRoundedSo 3 = true := by decide +kernel
theorem rounded4 : isRoundedSo 4 = true := by decide +kernel
theorem rounded5 : isRoundedSo 5 = true := by decide +kernel

end Run.TemporalTest
