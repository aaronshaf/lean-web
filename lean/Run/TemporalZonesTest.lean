import Run.Later

/-!
# Temporal where clocks change

Whole scripts, with what V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 print, the same in all three. In Antarctica/Casey the clocks went from two in the morning of March 5 2010
back to eleven at night of March 4 (docs/spec-issues/temporal-midnight-twice.md), and time ends on September 13 of the year 275760 (docs/spec-issues/temporal-end-of-time.md). -/

namespace Run.TemporalZonesTest

open Test262 EcmaEngine

/-- What scripts print one after the other in a realm with a profile, or how one ends in any other way. A realm takes most of the time, so the scripts of a profile share one. -/
def prints (sources : List String) (p : Profile := .test262) : IO (List String) := do
  let l : Limits (M p) := { budget := 2000000, dropping := {} }
  let ran : Run (List String) := do
    let P ← match Later.program? p with
      | .ok P => pure P
      | .error why => throw { completion := why, steps := 0 }
    let (context, r) ← newRealm (p := p) P l
    let r ← sources.foldlM (fun r source => runScript P { l with held := [context] } context "a.js" (unitsOf source) r) r
    return Host.Test.printed r.state.ledger
  match ← ran.run with
  | .ok lines => return lines
  | .error a => return [a.completion, (a.error.map (·.2)).getD ""]

/-- Three times of that night, each rounded to days in three ways: March 4 for the second time, a quarter to one on March 5 for the second time, and March 4 for the first time. -/
def casey : String := "
  const show = (z) => z.toString({ timeZoneName: 'never' });
  for (const text of ['2010-03-04T23:10+08:00', '2010-03-05T00:45+08:00', '2010-03-04T23:10+11:00']) {
    const z = Temporal.ZonedDateTime.from(`${text}[Antarctica/Casey]`);
    print(['floor', 'halfExpand', 'ceil'].map((roundingMode) => show(z.round({ smallestUnit: 'day', roundingMode }))).join(' '));
  }"

/-- spec 010 FR7 (Temporal, `sec-temporal.zoneddatetime.prototype.round`, step 19.f): a time that comes after the start of the next day, and is on the day before once more, is rounded as the end of its own
day: down to the start of March 4, and up to that of March 5 and never to one behind it. -/
def midnightTwice : List String := [
  "2010-03-04T00:00:00+11:00 2010-03-05T00:00:00+11:00 2010-03-05T00:00:00+11:00",
  "2010-03-05T00:00:00+11:00 2010-03-05T00:00:00+11:00 2010-03-06T00:00:00+08:00",
  "2010-03-04T00:00:00+11:00 2010-03-05T00:00:00+11:00 2010-03-05T00:00:00+11:00"]

/-- Local times that clocks leave out, in three zones: behind the last point in time, with each way to choose; a day that begins at one in the morning there; and the last of both before it. -/
def gaps : String := "
  const say = (f) => { try { return f().toString({ timeZoneName: 'never' }); } catch (error) { return error.name; } };
  const from = (text, options) => say(() => Temporal.ZonedDateTime.from(text, options));
  print(['compatible', 'earlier', 'later', 'reject'].map((disambiguation) => from('+275760-10-05T02:30[Australia/Sydney]', { disambiguation })).join(' '));
  print(from('+275761-04-24[Africa/Cairo]'));
  print(from('+275760-09-07T00:30[America/Santiago]') + ' ' + from('+275760-09-07[America/Santiago]'));"

/-- spec 010 FR7 (Temporal, `sec-temporal-disambiguatepossibleepochnanoseconds`, step 6, and `sec-temporal-getstartofday`, step 5): what clocks leave out behind the end of time throws a *RangeError*, though
the text has `!` there, and before it they go on where the jump ends. -/
def behindTheEnd : List String := [
  "RangeError RangeError RangeError RangeError",
  "RangeError",
  "+275760-09-07T01:30:00-03:00 +275760-09-07T01:00:00-03:00"]

/-- The scripts of the two print these lines, and no others. -/
def asInAllThree : IO Bool := do
  return (← prints [casey, gaps]) == midnightTwice ++ behindTheEnd

/-- info: true -/
#guard_msgs in #eval asInAllThree

end Run.TemporalZonesTest
