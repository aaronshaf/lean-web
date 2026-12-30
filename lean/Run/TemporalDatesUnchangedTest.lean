import Run.TemporalSettersTest

/-!
# No step changes the date of a Record

The fields of a date are only set of Calendar Fields Records, and the fields of a time zone and of the parts of a date and time of these and of objects (`TemporalRecordsTest`). -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

theorem dates_unchanged : onlyOthers [n%"Year", n%"Month", n%"Day"] [n%"Calendar Fields Record"] = true := by decide +kernel
theorem parts_unchanged : onlyOthers [n%"ISODate", n%"Time", n%"TimeZone"] [n%"Calendar Fields Record", n%"Object"] = true := by decide +kernel

end Run.TemporalTest
