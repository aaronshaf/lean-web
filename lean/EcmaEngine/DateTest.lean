import EcmaEngine.Binary64.Bits
import EcmaEngine.PrimResult

/-!
# Tests of dates

The calendar, the standard's format, and V8's reading of other formats (§21.4). The kernel runs them; what they expect is what
V8 answers in UTC.
-/

namespace EcmaEngine.DateTest

open Ecma Ecma.Machine EcmaEngine.PrimResult

/-- The time that the standard's format describes (§21.4.1.32), and the offset that it names. -/
def standard (s : Utf16) : Option (Int × Option Int) := (Calendar.parse s.units).map fun d => (d.time, d.offset)

/-- spec 011 FR2 (§21.4.1.32): dates alone, an expanded year, the end of a day, an offset, local time; and what is not in the
format: a month 13, the year -000000, a space. -/
theorem dates_of_the_standard :
    standard u%"2020-02-29" = some (1582934400000, some 0) ∧ standard u%"2020" = some (1577836800000, some 0) ∧
    standard u%"+275760-09-13T00:00:00.000Z" = some (8640000000000000, some 0) ∧
    standard u%"1970-01-01T24:00Z" = some (86400000, some 0) ∧
    standard u%"1970-01-01T01:00+01:30" = some (3600000, some 5400000) ∧
    standard u%"1970-01-01T01:00" = some (3600000, none) ∧ standard u%"2020-13-01" = none ∧
    standard u%"-000000-01-01T00:00Z" = none ∧ standard u%"2020-02-29 12:30" = none := by
  decide +kernel

/-- The time in UTC that V8 reads in a text where local time is UTC, *none* where it reads no date. -/
def v8 (s : Utf16) : Option Int := (V8.dateOf Unicode.database.spaceSeparators s.units).map fun d => d.time - d.offset.getD 0

/-- spec 012 FR8 (§21.4.3.2): formats that are not the standard's, in V8: names of months, two digits for a year, `PM`, a time
zone; a day that its month does not have; and a text without a date. -/
theorem dates_of_v8 :
    v8 u%"Jan 5 2020" = some 1578182400000 ∧ v8 u%"Tue, 05 Jan 2021 10:00:00 GMT" = some 1609840800000 ∧
    v8 u%"5 March 1999 5:30 PM EST" = some 920673000000 ∧ v8 u%"1/2/70" = some 86400000 ∧
    v8 u%"2020-02-30" = some 1583020800000 ∧ v8 u%"x" = none ∧ v8 u%"" = none := by
  decide +kernel

/-- What a primitive gives for Numbers, in a profile. -/
def dated (p : Notation.Prim) (ns : List Int) (profile : Profile := .v8) : Given (model profile) :=
  given p (ns.map fun n => .val (.num (Binary64.ofMath (.int n))))
def number (n : Int) (profile : Profile := .v8) : Given (model profile) := .value (.num (Binary64.ofMath (.int n)))

/-- spec 011 FR2, spec 012 FR8 (§21.4.1.8, §21.4.1.28, §21.4.4.36): the year of a time, on both sides of 1970 and in a leap year;
the first day of a month; and no day for a year that V8 finds out of range, which the standard's text has. -/
theorem days_of_the_calendar :
    dated .yearOfTime [0] = number 1970 ∧ dated .yearOfTime [-1] = number 1969 ∧ dated .yearOfTime [951782400000] = number 2000 ∧
    dated .monthStart [2000, 2, 2000, 2, 1] = number 951868800000 ∧
    dated .monthStart [1000001, 0, 1000001, 0, 1] = .value (.enum n%"empty") ∧
    dated .monthStart [1000001, 0, 1000001, 0, 1] .test262 = number 31494816403200000 .test262 ∧
    given (M := model .v8) .dateTimeString [.val (.num (Binary64.ofMath (.int (-62167219200001))))] =
      .value (.str ((model .v8).strLit u%"-000001-12-31T23:59:59.999Z")) := by
  decide +kernel

end EcmaEngine.DateTest
