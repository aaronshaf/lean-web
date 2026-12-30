# The larger of two units, when the table has neither

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-largeroftwotemporalunits`, step 1.

**What the text says.** The operation goes through the table of the units, from the largest to the smallest, and returns the first that is one of its two arguments.

**The problem.** There is no step after the loop, so nothing says what happens when neither argument is in the table. That does not come up: both are always units.

**A program.**

```js
print(Temporal.PlainTime.from("10:00").until("12:30", { smallestUnit: "minutes" }).toString());
```

**What the transcription does.** The transcription has the step as it is. An algorithm that returns something has to do so wherever its steps end, and `gen` refuses one that does not (spec 010 FR3). The generated Lean has an assertion after the loop that it is never reached (`corrections.txt` of Temporal, `temporal-larger-unit`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. No program can see the difference.

**What engines do.** All three print `PT2H30M`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about it on Dec 29 2026.
