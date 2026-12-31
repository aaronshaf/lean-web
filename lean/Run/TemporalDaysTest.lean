import Run.TemporalZonesTest

/-!
# Temporal where the days between two times are out of order

A whole script, with what V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 print, each something else. It has a module of its own, for a realm of each profile takes half a minute to
make when stock Lean runs it. -/

namespace Run.TemporalZonesTest

/-- Alaska, where the clocks went back by a whole day in 1867: an hour after it seen from ten hours before it, and it seen from thirteen hours later, both in days; and a day of Samoa, 24 hours after one that
the clocks left out. -/
def alaskaAndSamoa : String := "
  const say = (f) => { try { return String(f()); } catch (error) { return error.name; } };
  const day = { largestUnit: 'day', smallestUnit: 'day' };
  const change = Temporal.ZonedDateTime.from('1867-10-18T15:33:32-08:58[America/Juneau]');
  const before = change.subtract({ hours: 10 }), noon = Temporal.ZonedDateTime.from('2012-01-01T12:00[Pacific/Apia]');
  print(say(() => before.until(change.add({ hours: 1 }), day)));
  print(say(() => change.add({ hours: 13 }).until(change, day)));
  print(say(() => Temporal.Duration.from({ days: -1 }).total({ unit: 'day', relativeTo: noon })));"

/-- spec 012 FR8 (Temporal, `sec-temporal-differencezoneddatetime`, step 12, `sec-temporal-combinedateandtimeduration`, step 3, and `sec-temporal-nudgetocalendarunit`, step 13): where these
assertions do not hold, the profile of each engine does what its engine does, and with that of test262 a run stops (docs/spec-issues/temporal-days-out-of-order.md). -/
def eachItsOwn : IO Bool := do
  return (← prints [alaskaAndSamoa] .v8) == ["RangeError", "Error", "Error"] &&
    (← prints [alaskaAndSamoa] .spidermonkey) == ["-P2D", "RangeError", "0"] &&
    (← prints [alaskaAndSamoa] .javascriptcore) == ["-P1D", "PT0S", "RangeError"] &&
    (← prints [alaskaAndSamoa]) == ["assert-failed", "CombineDateAndTimeDuration, step 3"]

/-- info: true -/
#guard_msgs in #eval eachItsOwn

end Run.TemporalZonesTest
