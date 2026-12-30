import Run.CalendarRunsTest

/-!
# Temporal at the ends of time

Dates and times reach a day further than points in time, at both ends, so that every point in time has a date and a time in every time zone
(`sec-temporal-isodatetimewithinlimits`). An operation that adds to a date in a time zone can come to one that has no point in time. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest OtherCalendarsTest

/-- The last point in time and the first one, in nanoseconds. -/
def lastPoint : Int := 8640000000000000000000

/-- How AddZonedDateTime ends for some days and some nanoseconds in a time zone, in the calendar of ISO 8601. -/
def addsTo (point : Int) (zone : Utf16) (days : Int) (time : Int := 0) : End :=
  ends [.let_ 1 n%"date" (.returnIfAbrupt (.call n%"CreateDateDurationRecord" [math 0, math 0, math 0, math days])),
      .let_ 2 n%"duration" (.record n%"Internal Duration Record" [n%"Date", n%"Time"] [var n%"date", math time]),
      .let_ 3 n%"end" (.returnIfAbrupt (.call n%"AddZonedDateTime"
        [.lit (.bigint point), str zone, str u%"iso8601", var n%"duration", enum n%"constrain"]))]
    (.prim .toMath [var n%"end"])

/-- spec 010 FR10 (Temporal, `sec-temporal-addzoneddatetime`, step 6; docs/spec-issues/temporal-end-of-time.md): a day behind the last point in time,
in a time zone behind UTC, and a day before the first one, in a time zone ahead of it, are dates and times that there are, and no points in time: they
throw a *RangeError*, also when the time that is added next would lead back. In the other direction a day is a day. -/
theorem a_day_at_the_end_of_time :
    addsTo lastPoint u%"-05:00" 1 = .throws .rangeError ∧ addsTo (-lastPoint) u%"+05:00" (-1) = .throws .rangeError ∧
    addsTo lastPoint u%"-05:00" 1 (-99 * 3600000000000) = .throws .rangeError ∧
    addsTo lastPoint u%"UTC" 1 = .throws .rangeError ∧
    addsTo lastPoint u%"-05:00" (-1) = .returns (.integer (lastPoint - 86400000000000)) ∧
    addsTo (-lastPoint) u%"+05:00" 1 = .returns (.integer (86400000000000 - lastPoint)) := by decide +kernel

end Run.TemporalTest
