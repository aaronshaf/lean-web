# A day added at the end of time

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-addzoneddatetime`, step 6.

**What the text says.** To add a duration to a date with a time zone, AddZonedDateTime adds its date units to the date and the time of the clock there. Step 5 throws a RangeError when these are not in the range of all dates and times. Step 6 then asks GetEpochNanosecondsFor for the point in time that they are, with a `!`: it can't fail.

**The problem.** It can. The range of dates and times is a day longer at each end than that of points in time, so that every point in time has a date and a time in every time zone. GetPossibleEpochNanoseconds throws a RangeError for a point outside of its range. In a time zone that is five hours behind, the last point in time is seven in the evening of September 12 in the year 275760. One day later is a date and a time that there is, and no point in time. DifferenceZonedDateTime asks the same with a `?`.

**A program.**

```js
const last = Temporal.Instant.fromEpochMilliseconds(8.64e15).toZonedDateTimeISO("-05:00");
const first = Temporal.Instant.fromEpochMilliseconds(-8.64e15).toZonedDateTimeISO("+05:00");
const name = (run) => { try { return run().toString(); } catch (e) { return e.name; } };
print(name(() => last.add({ days: 1 })), name(() => first.subtract({ days: 1 })), name(() => last.add({ days: 1, hours: -99 })));
print(name(() => last.subtract({ days: 1 })));
```

**What the transcription does.** The transcription has the step as it is. Run as written, the first line stops at an assertion that does not hold. The generated Lean has a `?` in the place of the `!` (`corrections.txt` of Temporal, `temporal-end-of-time`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `RangeError RangeError RangeError` and `+275760-09-11T19:00:00-05:00[-05:00]`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about the step on Dec 30 2026.
