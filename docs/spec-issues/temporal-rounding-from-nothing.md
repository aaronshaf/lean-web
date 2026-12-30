# A whole number of months, rounded up to a week more

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-computenudgewindow`, step 7; `sec-temporal-nudgetocalendarunit`.

**What the text says.** To round a duration to a unit, ComputeNudgeWindow gives the two instants that the end is between: the start of the duration with the unit rounded towards zero, and the same with one more. When the rounded unit is zero, step 7 takes the instant where the whole duration starts for the first.

**The problem.** The larger units need not be zero. From January 1 to February 1 it is one month and no weeks, so the first instant is that of February 1, and step 7 takes January 1. The end is then not at the start of the window, where nothing is to be rounded, but far inside it. With `roundingMode: "ceil"` a week too many comes out, and `halfExpand` rounds up as well.

**A program.**

```js
const start = Temporal.PlainDate.from("2012-01-01");
print(start.until("2012-02-01", { smallestUnit: "weeks", largestUnit: "months", roundingMode: "ceil" }).toString());
print(start.until("2013-01-01", { smallestUnit: "months", largestUnit: "years", roundingMode: "ceil" }).toString());
print(start.until("2012-02-02", { smallestUnit: "weeks", largestUnit: "months", roundingMode: "ceil" }).toString());
```

**What the transcription does.** The transcription has the step as it is. Run as written, the first two lines print `P1M1W` and `P1Y1M`. The generated Lean takes the start of the whole duration only when all of its units are zero (`corrections.txt` of Temporal, `temporal-rounding-from-nothing`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `P1M`, `P1Y` and `P1M1W`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** Reported as [tc39/proposal-temporal#3316](https://github.com/tc39/proposal-temporal/issues/3316), with a fix in [#3319](https://github.com/tc39/proposal-temporal/pull/3319). TC39 agreed on it in May 2026, as [Mozilla's bug 2042239](https://bugzilla.mozilla.org/show_bug.cgi?id=2042239) says, and test262 has its tests, `exact-multiple-of-larger-unit.js` among them. The text of Dec 21 2026 does not have it yet.
