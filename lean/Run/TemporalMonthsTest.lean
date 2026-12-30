import Run.TemporalRunsTest

/-!
# Temporal's months

How EpochTimeToMonthInYear counts the months, for the first and the last millisecond of each month of two years. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- What is between the first month and the last one of two years, of which the second is a leap year: the first and the last millisecond of each
month. -/
def firstAndLast : List (Int × Nat) :=
  let day : Int := 86400000
  let year (start : Int) (days : List Int) : List (Int × Nat) := (days.zip (days.drop 1)).zipIdx.flatMap fun ((a, b), i) =>
    [(start + a * day, i), (start + b * day - 1, i)]
  year 0 [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365] ++ year (730 * day) [0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335, 366]

/-- spec 010 FR10, FR12 (Temporal, `sec-date-equations`): EpochTimeToMonthInYear counts the months from 0: it is that of January at the epoch, and at
the start and the end of each month of 1970 and 1972. -/
theorem months_count_from_zero : integerOf (.call n%"EpochTimeToMonthInYear" [math 0]) = some 0 ∧
    firstAndLast.length = 48 ∧
      firstAndLast.all (fun (time, month) => integerOf (.call n%"EpochTimeToMonthInYear" [math time]) == some (month : Int)) = true := by
  decide +kernel

end Run.TemporalTest
