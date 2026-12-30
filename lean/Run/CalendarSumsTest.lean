import Run.CalendarRunsTest

/-!
# Sums of dates in other calendars

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of what is added to a
date, and of what is between two. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- A Date Duration Record. -/
def lasting (y m w d : Int) : Expr := .mustBeNormal (.call n%"CreateDateDurationRecord" [math y, math m, math w, math d])

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisodateadd`): 30 Adar I 5784 with a year is 29 Adar 5785, or a *RangeError* with ~reject~. -/
theorem adding_in_a_calendar :
    [n%"constrain", n%"reject"].map (fun overflow =>
      dateOf (.call n%"NonISODateAdd" [str u%"hebrew", isoDate 2024 3 10, lasting 1 0 0 0, enum overflow])) =
      [isDate 2025 3 29, .throws .rangeError] := by decide +kernel

end Run.OtherCalendarsTest
