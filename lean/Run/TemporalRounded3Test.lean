import Run.TemporalRoundedTest

/-!
# The last three rounding modes of Temporal

Each rounds as its name says (`TemporalRoundingTest`). -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

theorem rounded6 : isRoundedSo 6 = true := by decide +kernel
theorem rounded7 : isRoundedSo 7 = true := by decide +kernel
theorem rounded8 : isRoundedSo 8 = true := by decide +kernel

end Run.TemporalTest
