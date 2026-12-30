# The fields that `Temporal.PlainTime.prototype.with` leaves as they are

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal.plaintime.prototype.with`, steps 5, 7, 9, 11, 13 and 15; `sec-temporal-totemporaltimerecord`.

**What the text says.** `with` makes a time from another one and an object that has some of the fields, and reads the object with ToTemporalTimeRecord. That operation puts ~unset~ into a field for which the object has nothing. Then `with` looks at each of the six fields: is it *undefined*, the old time's stays.

**The problem.** No field is ever *undefined*: a missing one is ~unset~. So the old time's fields are never taken, and the new time is made from ~unset~ where the object has nothing.

**A program.**

```js
print(new Temporal.PlainTime(1, 2, 3).with({ minute: 45 }).toString());
print(new Temporal.PlainTime(1, 2, 3).with({ nanosecond: 5, hour: 7 }).toString());
```

**What the transcription does.** The transcription has the steps as they are. Run as written, each line stops in RegulateTime, which has no way to compare ~unset~ with a number. The generated Lean asks for ~unset~ in the six steps (`corrections.txt` of Temporal, `temporal-unset-fields`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `01:45:03` and `07:02:03.000000005`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about these steps on Dec 29 2026.
