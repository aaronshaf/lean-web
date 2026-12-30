# Temporal's amendments to an older ECMA-402

**Clause**: Temporal, the proposal of Dec 21 2026, its chapter `sec-temporal-intl`, which changes ECMA-402; the places are in the table.

The chapter was written for ECMA-402 as it was at the commit [537afda7](https://github.com/tc39/ecma402/commit/537afda7be28a443b79b3fd7e6c836a16ce4f75f), and says so. The 13th edition is a later one. Where the chapter repeats a step of the older text, what the step names can be gone. The words of both are not here (spec 003 FR14), so a place is the id of a clause with the number of the step.

**What the older text had, and the 13th edition has in another way.** The clauses that the chapter replaces are compared with those of the edition, before its changes: `about.txt` has a line `differs` for each that is not the same.

| Place | What the step names | What there is |
|---|---|---|
| `sec-createdatetimeformat`, step 30; `sec-tolocaltime`, step 1 | IsTimeZoneOffsetString | The proposal itself puts IsOffsetTimeZoneIdentifier in its place (`sec-isoffsettimezoneidentifier`), and ECMA-402 calls the old one by its old name |
| `sec-computefractionaldigits`, step 3.1; `sec-partitiondurationformatpattern`, steps 4.2 and 4.3 | columns with a slot for the style and one for the display of each unit | §13.5.15 has one slot for each unit, with a Record of both |
| `sec-formatnumericunits`, steps 4, 6 and 9 | slots with the display of hours, minutes and seconds | the same Records (§13.5.6.1) |
| `sec-partitiondatetimerangepattern`, step 16.4.4.1 | a slot of the formatter with the number of digits of a second's fraction | no formatter has such a slot. §11.5.9 asks the format, and is [corrected itself](intl-range-of-equal-digits.md): all three digits count, which is also what the chapter's next step does without a number |

**What the chapter's own steps leave out or do twice.**

| Place | What the step does | What follows | What is generated |
|---|---|---|---|
| `sec-partitiondatetimerangepattern`, steps 6 and 7 | takes the local time of both ends in the time zone of the formatter, also of plain ones, whose instant is made without a time zone | two times of one day can be on two days there, and then the range has both dates | the offset `+00:00` for plain ones, as `sec-formatdatetimepattern` has it |
| `sec-partitiondurationformatpattern`, steps 4.5.1 to 4.5.3 | appends the numeric parts, and then appends them again | each number would be there twice | they are appended once |
| `sec-createdatetimeformat`, step 26 | sets the hour cycle of every formatter, and strikes the sentence that says that it is only used with an hour | `resolvedOptions`, which the chapter does not mention, would give an hour cycle for a formatter of years | §11.3.2 leaves it out where the format has no hour |
| nothing | §16.5.3 calls GetUnsignedRoundingMode with a String, as ECMA-402 has it, and the chapter strikes that operation for Temporal's, which takes one of nine enums | no number could be formatted | §16.5.3 asks Temporal's table for the enum of the String |

**Descriptions that the steps do not keep.** A run does what the steps say.

| Place | What it says | What the steps do |
|---|---|---|
| `sec-createdatetimeformat` | The time zone of a zoned date takes the place of the formatter's | Only when the options have none: with one there is a TypeError |
| `sec-getdatetimeformat` | It selects a format | It gives *null* where the options have fields, and none of them is one of the kind that is asked for |
| `sec-adjustdatetimestyleformat` | The format that it finds has allowed fields only | Those are what it looks for. The one that comes closest can have others, too, for §11.5.3 takes 20 points for a field too much, and 120 for one that is missing |
| `sec-todatetimeformattable`, `sec-temporal-istemporalobject` | What they let through can be formatted | A Temporal.ZonedDateTime cannot: `sec-temporal-handledatetimevalue` throws a TypeError for it. Nor can *NaN* |
| `sec-temporal-sametemporaltype` | It says whether two values are of the same type of Temporal | Two Temporal.Duration are, and the answer is *false*. No step asks for them |
| `sec-temporal-handledatetimevalue` | It gives each value to the operation for its type | There is none for a Temporal.ZonedDateTime |
| `sec-temporal-handledatetimeothers` | It throws for a Number that is no finite time value | It takes 1.5, too, which is no time value: TimeClip makes 1 of it |

**A program.** Its first line that prints is about the first row of the first table. The second one goes through the next two rows there and through the one about the numeric parts, and the third is about the last row there. The other three are for the rest of the second table: ranges, hour cycles and rounding modes. The last line is about the descriptions.

```js
const where = { dateStyle: "short", timeStyle: "short", timeZone: "America/Los_Angeles" };
const [one, two] = [1, 23].map((hour) => new Temporal.PlainDateTime(2020, 1, 2, hour));
const offset = new Intl.DateTimeFormat("en", { hour: "numeric", minute: "numeric", timeZone: "+0130" });
print(offset.resolvedOptions().timeZone, offset.format(0));
print(new Intl.DurationFormat("en", { style: "digital", fractionalDigits: 2 }).format({ hours: 1, seconds: 3, milliseconds: 456 }));
print(new Intl.DateTimeFormat("en", { second: "numeric", fractionalSecondDigits: 1, timeZone: "UTC" }).formatRange(110, 140));
print(new Intl.DateTimeFormat("en", where).formatRange(one, two));
print(new Intl.DateTimeFormat("en", { month: "long" }).resolvedOptions().hourCycle);
print(new Intl.NumberFormat("en", { maximumFractionDigits: 0, roundingMode: "floor" }).format(-1.5));
const attempt = (run) => { try { return run(); } catch (error) { return error.name; } };
const hour = new Intl.DateTimeFormat("en", { hour: "numeric", timeZone: "UTC" });
const zoned = new Temporal.ZonedDateTime(0n, "UTC");
print(attempt(() => zoned.toLocaleString("en", { timeZone: "UTC" })), attempt(() => hour.format(zoned)), attempt(() => hour.format(new Temporal.PlainDate(2020, 1, 2))), hour.format(1.5));
```

**What the transcription does.** It has the chapter's steps as they are, and what is generated has the last columns (`spec-data/ecma262/temporal-intl/corrections.txt`). Corrections of ECMA-402 that are about a clause that the chapter replaces are there once more, for its steps: [intl-slips](intl-slips.md), [intl-leap-month-as-a-number](intl-leap-month-as-a-number.md), [intl-decimal-of-seconds](intl-decimal-of-seconds.md), [intl-range-of-equal-digits](intl-range-of-equal-digits.md) and [intl-hour-of-a-cycle](intl-hour-of-a-cycle.md). [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**What engines do.** All three print `+01:30 1:30 AM`, `1:00:03.45`, `0.1 – 0.1`, `1/2/20, 1:00 AM – 11:00 PM`, `undefined`, `-2` and `TypeError TypeError TypeError 12 AM`, with spaces of other kinds in some places: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026.

**Known elsewhere.** SpiderMonkey's [bug 2013864](https://bugzilla.mozilla.org/show_bug.cgi?id=2013864) says that [tc39/proposal-temporal#3246](https://github.com/tc39/proposal-temporal/pull/3246) made the instant of a plain time one without a time zone, and that it formats single ones and ranges at the offset 0 for it. We have not seen that pull request itself. That the steps for ranges still have the formatter's time zone, and of the other rows, a search of the web by keyword found nothing on Dec 30 2026.
