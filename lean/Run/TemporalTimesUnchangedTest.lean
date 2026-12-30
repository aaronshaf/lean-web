import Run.TemporalSettersTest

/-!
# No step changes the time of a Record

The fields of a time are only set of the Records that a program's fields go to, of durations, and of objects; and two operations set a field by a computed name (`TemporalRecordsTest`). -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

theorem times_unchanged : onlyOthers [n%"Days", n%"Hour", n%"Minute", n%"Second", n%"Millisecond", n%"Microsecond", n%"Nanosecond"]
    [n%"Calendar Fields Record", n%"TemporalTimeLike Record", n%"partial Duration Record", n%"Date Duration Record", n%"Object"] = true := by decide +kernel

theorem setters_by_computed_names :
    (settersOfAny == [n%"CalendarMergeFields", n%"PrepareCalendarFields"] || settersOfAny == [n%"PrepareCalendarFields", n%"CalendarMergeFields"]) = true := by
  decide +kernel

end Run.TemporalTest
