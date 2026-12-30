import Run.TemporalRunsTest

/-!
# Temporal's units

Sentences of Temporal on the units that its operations take, against the table of them. Months are in `TemporalMonthsTest`, their codes and the calendars in
`TemporalMonthCodesTest`. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-units`): what an operation takes as a unit are the ten values in the first column of the table;
IsCalendarUnit is *true* for three of them, and the column "Category" says for which it is ~date~ and for which ~time~, as TemporalUnitCategory does.
-/
theorem units :
    enumsOf (typeOf n%"IsCalendarUnit" n%"unit") = column n%"table-temporal-units:Value" ∧
    enumsOf (typeOf n%"TemporalUnitCategory" n%"unit") = column n%"table-temporal-units:Value" ∧
    (column n%"table-temporal-units:Value").length = 10 ∧
    (column n%"table-temporal-units:Value").filter (fun x => boolOf (.call n%"IsCalendarUnit" [enum x]) == some true) =
      [n%"year", n%"month", n%"week"] ∧
    (column n%"table-temporal-units:Value").map (fun x => enumOf (.call n%"TemporalUnitCategory" [enum x])) =
      List.replicate 4 (some n%"date") ++ List.replicate 6 (some n%"time") := by decide +kernel

end Run.TemporalTest
