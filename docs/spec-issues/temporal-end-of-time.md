# Dates and times behind the last point in time

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-addzoneddatetime`, step 6; `sec-temporal-disambiguatepossibleepochnanoseconds`, steps 6, 7, 8 and 10; `sec-temporal-getstartofday`, step 5.

**What the text says.** To add a duration to a date with a time zone, AddZonedDateTime adds its date units to the date and the time of the clock there. Step 5 throws a RangeError when these are not in the range of all dates and times. Step 6 then asks GetEpochNanosecondsFor for the point in time that they are, with a `!`: it can't fail. For a time that clocks leave out, DisambiguatePossibleEpochNanoseconds takes the last time before it that they show and the first one after it, and asks GetPossibleEpochNanoseconds about both with a `!`, too. GetStartOfDay takes the first time after a midnight that is left out, asks GetNamedTimeZoneEpochNanoseconds for it, which knows no range, and returns what comes; whoever makes an object of that asserts that it is a point in time.

**The problem.** The first two can, and the third returns what is no point in time. The range of dates and times is a day longer at each end than that of points in time, so that every point in time has a date and a time in every time zone. GetPossibleEpochNanoseconds throws a RangeError for a point outside of its range. In a time zone that is five hours behind, the last point in time is seven in the evening of September 12 in the year 275760. One day later is a date and a time that there is, and no point in time. DifferenceZonedDateTime asks the same with a `?`. And a string can have a date that is later still: by the rules of Sydney clocks leave an hour out on October 5 of that year, and by those of Cairo April 24 of the year after begins at one in the morning. Neither time is a point in time, nor are those around it.

**A program.**

```js
const last = Temporal.Instant.fromEpochMilliseconds(8.64e15).toZonedDateTimeISO("-05:00");
const first = Temporal.Instant.fromEpochMilliseconds(-8.64e15).toZonedDateTimeISO("+05:00");
const name = (run) => { try { return run().toString(); } catch (e) { return e.name; } };
print(name(() => last.add({ days: 1 })), name(() => first.subtract({ days: 1 })), name(() => last.add({ days: 1, hours: -99 })));
print(name(() => last.subtract({ days: 1 })));
print(name(() => Temporal.ZonedDateTime.from("+275760-10-05T02:30[Australia/Sydney]")), name(() => Temporal.ZonedDateTime.from("+275761-04-24[Africa/Cairo]")));
```

**What the transcription does.** The transcription has the steps as they are. Run as written, the first line stops at an assertion that does not hold, and so does the last one. The generated Lean has a `?` in the place of the `!`, and GetStartOfDay asks GetPossibleEpochNanoseconds, as it does for midnight itself (`corrections.txt` of Temporal, `temporal-end-of-time`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `RangeError RangeError RangeError`, `+275760-09-11T19:00:00-05:00[-05:00]` and `RangeError RangeError`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about the first step on Dec 30 2026. test262 has eight tests for the second one, `argument-string-dst-gap-out-of-range.js` and `relativeto-string-dst-gap-out-of-range.js`, and none that we know for the third.
