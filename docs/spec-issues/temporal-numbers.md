# Numbers, BigInts and mathematical values in Temporal

**Clauses**: Temporal, the proposal of Dec 21 2026, by the ids of its sections:

| Section | Operation | Steps | What is mixed |
|---|---|---|---|
| `sec-temporal-getisopartsfromepoch` | GetISOPartsFromEpoch | 4, 5, 6 | an instant in milliseconds is a Number, and is given to functions that are defined for mathematical values |
| `sec-temporal-getroundingincrementoption` | GetRoundingIncrementOption | 2 | without the option, the operation returns a Number, and its heading says an integer |
| `sec-temporal-preparecalendarfields` | PrepareCalendarFields | 9.c.iii.2, 9.c.iv.2 | what a property was converted to, an integer, is made a Number again, and the table of the Record says an integer |
| `sec-temporal-interpretisodatetimeoffset` | InterpretISODateTimeOffset | 10.a | the difference of two BigInts is rounded, and compared with an integer |
| `sec-temporal-nudgetocalendarunit` | NudgeToCalendarUnit | 14 | how far an instant is between two others is a fraction, and is calculated as a quotient of BigInts |
| `sec-temporal-differencezoneddatetime` | DifferenceZonedDateTime | 5 | the difference of two BigInts is compared with an integer |
| `sec-temporal-bubblerelativeduration` | BubbleRelativeDuration | 6.b.viii | the sign of the difference of two BigInts is asked of an operation on mathematical values |

That is ten steps. An equation has the same in words, and is transcribed as an integer from the start, so no correction is about it: EpochTimeToEpochYear in `sec-date-equations` gives an integral Number, and the equations that use it calculate with mathematical values.

**What the text says.** ECMA-262, which these sections add to, has three kinds of numbers, and says of them: “Conversions between mathematical values and Numbers or BigInts are always explicit in this document” (§5.2.6). In these steps the conversion is missing.

**The problem.** A BigInt is not equal to any integer, and the quotient of two BigInts is a BigInt again, rounded towards zero (§6.1.6.2.5). So read as they stand, these steps have no value, or in the case of the quotient a wrong one: 0 for every instant between two others.

**A program.** Each line goes through one of the sections.

```js
print(Temporal.Instant.from("2020-02-03T04:05Z").toString());
print(Temporal.PlainTime.from("12:34").round("hour").toString());
print(Temporal.PlainDate.from({ year: 2020, month: 1, day: 31 }).toString());
print(Temporal.ZonedDateTime.from("2020-01-01T00:00+01:00[+01:00]").toString());
print(Temporal.Duration.from("P1M15D").total({ unit: "months", relativeTo: "2020-01-01" }));
print(Temporal.ZonedDateTime.from("2020-01-01T00:00[UTC]").until("2020-03-01T12:00[UTC]", { largestUnit: "months" }).toString());
print(Temporal.Duration.from("P1M25D").round({ largestUnit: "years", smallestUnit: "months", relativeTo: "2020-01-01" }).toString());
```

**What the transcription does.** The transcription has the steps as they are, and a run stops at each of them. The generated Lean has the conversion in each (`corrections.txt` of Temporal, `temporal-numbers`), and leaves out the two that make a Number of an integer; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `2020-02-03T04:05:00Z`, `13:00:00`, `2020-01-31`, `2020-01-01T00:00:00+01:00[+01:00]`, `1.5172413793103448`, `P2MT12H` and `P2M`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about these steps on Dec 29 2026.
