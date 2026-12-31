# Rounding to the day where midnight comes twice

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal.zoneddatetime.prototype.round`, step 19.f.

**What the text says.** To round to days, `round` takes the start of the day on the clock and the start of the next one, and asserts that the point in time is between them. Then it looks how far the day has come, and rounds that to nothing or to the whole day.

**The problem.** Where clocks go back over midnight, the next day starts twice, and GetStartOfDay takes the first time. A point in time behind it can still be on the day before. In Antarctica/Casey the clocks went from two in the morning of March 5 2010 back to eleven at night of March 4. Ten minutes later it was March 4, 23:10, and two hours and ten minutes since March 5 had begun. The assertion doesn't hold. Without it the day would be at 109 percent, and rounded up it would become two.

**A program.**

```js
const show = (z) => z.toString({ timeZoneName: "never" });
const twice = Temporal.ZonedDateTime.from("2010-03-04T23:10+08:00[Antarctica/Casey]");
print(show(twice.startOfDay()), twice.hoursInDay, show(twice.startOfDay().add({ days: 1 })));
print(show(twice.round({ smallestUnit: "day" })), show(twice.round({ smallestUnit: "day", roundingMode: "floor" })), show(twice.round({ smallestUnit: "day", roundingMode: "ceil" })));
```

**What the transcription does.** The transcription has the step as it is. Run as written, the second line stops at the assertion. In the generated Lean such a point in time counts as the last nanosecond before the next day (`corrections.txt` of Temporal, `temporal-midnight-twice`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `2010-03-04T00:00:00+11:00 24 2010-03-05T00:00:00+11:00`, and then the start of March 5, of March 4 and of March 5: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run. test262 asks for it (`intl402/Temporal/ZonedDateTime/prototype/round/same-date-starts-twice.js`).

**Known elsewhere.** Reported as [tc39/proposal-temporal#3312](https://github.com/tc39/proposal-temporal/issues/3312). TC39 took the same repair in May 2026 ([#3315](https://github.com/tc39/proposal-temporal/pull/3315)), as [Mozilla's bug 2029756](https://bugzilla.mozilla.org/show_bug.cgi?id=2029756) says. The page of Dec 21 doesn't have it.
