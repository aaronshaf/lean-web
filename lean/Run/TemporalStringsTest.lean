import Run.TemporalRunsTest

/-!
# Temporal's grammar for ISO 8601

Sentences of Temporal on which Strings are dates, times and durations, asked of the parser with its grammar. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- Whether all of these are texts of a goal symbol. -/
def all (goal : Name) (texts : List Utf16) (args : Nat := 0) : Bool := texts.all fun s => isText goal args s.units
def none (goal : Name) (texts : List Utf16) (args : Nat := 0) : Bool := texts.all fun s => isNone goal args s.units

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso8601grammar`): a fraction has from one to nine digits, behind a point or a comma. -/
theorem fractions_have_nine_digits :
    all n%"TemporalTimeString" [u%"01:02:03.4", u%"01:02:03,4", u%"01:02:03.123456789", u%"010203.123456789"] = true ∧
    all n%"TemporalDurationString" [u%"PT1.5H", u%"PT1,00H", u%"PT1,5M", u%"PT1.123456789S"] = true ∧
    none n%"TemporalTimeString" [u%"01:02:03.", u%"01:02:03.1234567890", u%"01:02.5", u%"01:02:03;4"] = true ∧
    none n%"TemporalDurationString" [u%"PT1.H", u%"PT1.1234567890S", u%"P1.5D"] = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, the same section): a space can stand between a date and a time, and not in a duration. -/
theorem spaces_only_before_a_time :
    all n%"TemporalInstantString" [u%"1970-01-01 00:00Z", u%"1970-01-01T00:00Z"] = true ∧
    none n%"TemporalDurationString" [u%"P1D 1H", u%"P1D T1H", u%"P 1D", u%" P1D"] = true ∧ all n%"TemporalDurationString" [u%"P1DT1H"] = true ∧
    none n%"TemporalInstantString" [u%"1970-01-01  00:00Z", u%"1970-01-01 T00:00Z", u%"1970 -01-01T00:00Z", u%"1970-01-01T00:00 Z"] = true :=
      by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, the same section): the letters that name a part can be small ones. -/
theorem designators_of_either_case :
    all n%"TemporalInstantString" [u%"1970-01-01t00:00Z", u%"1970-01-01T00:00z", u%"1970-01-01t00:00z"] = true ∧
      all n%"TemporalTimeString" [u%"T01", u%"t01"] = true ∧
    all n%"TemporalDurationString" [u%"P1Y2M3W4DT5H6M7S", u%"p1y2m3w4dt5h6m7s", u%"pT1m", u%"P1yT2h"] = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, the same section): the offset from UTC of a date with a time can have seconds, with up to nine digits behind them;
that of a time zone can't. -/
theorem offsets_with_seconds :
    all n%"TemporalInstantString" [u%"1970-01-01T00:00:00+00:00:00.123456789", u%"1970-01-01T00:00+01:02:03", u%"1970-01-01T00:00+010203,5",
      u%"1970-01-01T00:00-01"] = true ∧
    none n%"TemporalInstantString" [u%"1970-01-01T00:00+00:00:00.1234567890", u%"1970-01-01T00:00+01:02:60", u%"1970-01-01T00:00+01:02.5"] = true ∧
    all n%"UTCOffset" [u%"+01:02:03"] 1 = true ∧ none n%"UTCOffset" [u%"+01:02:03"] 0 = true ∧
      all n%"UTCOffset" [u%"+01:02", u%"-0102", u%"+01"] 0 = true := by decide +kernel

set_option exponentiation.threshold 1024 in
/-- spec 010 FR10, FR12 (Temporal, the same section): the date, the time and the offset each have separators or have none, whatever the others have.
-/
theorem parts_with_and_without_separators :
    let dates := [u%"1970-01-01", u%"19700101"]
    let times := [u%"01:23:45", u%"012345"]
    let offsets := [u%"+01:02", u%"+0102"]
    let texts := dates.flatMap fun d => times.flatMap fun t => offsets.map fun o => Utf16.ofUnits (d.units ++ [0x54] ++ t.units ++ o.units)
    texts.length = 8 ∧ all n%"TemporalInstantString" texts = true ∧
    all n%"TemporalDateTimeString" [u%"1970-01-01T012345", u%"19700101T01:23:45"] = true ∧
    none n%"TemporalDateTimeString" [u%"1970-0101T012345", u%"197001-01", u%"1970-01-01T0123:45", u%"1970-01-01T01:2345"] = true ∧
    none n%"TemporalInstantString" [u%"1970-01-01T00:00+01:0203", u%"1970-01-01T00:00+0102:03"] = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, the same section): the text of a PlainMonthDay can do without the year, or have two hyphens in its place; that of a
PlainDate can't. -/
theorem month_days_without_a_year :
    all n%"TemporalMonthDayString" [u%"01-02", u%"0102", u%"--01-02", u%"--0102", u%"1970-01-02", u%"01-02[u-ca=iso8601]"] = true ∧
    none n%"TemporalMonthDayString" [u%"-01-02", u%"1-2", u%"01-", u%"---01-02"] = true ∧
      none n%"TemporalDateTimeString" [u%"01-02", u%"--01-02"] = true := by decide +kernel

end Run.TemporalTest
