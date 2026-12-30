import Run.TemporalRoundedTest

/-!
# The first three rounding modes of Temporal

Each rounds as its name says (`TemporalRoundingTest`). -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

theorem rounded0 : isRoundedSo 0 = true := by decide +kernel
theorem rounded1 : isRoundedSo 1 = true := by decide +kernel
theorem rounded2 : isRoundedSo 2 = true := by decide +kernel

end Run.TemporalTest
