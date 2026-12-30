# The days between two dates of one month

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-isodatesurpasses`, step 5; `sec-temporal-calendardateuntil`.

**What the text says.** CalendarDateUntil finds how many years, months, weeks and days are between two dates by trying: it adds one more of a unit as long as ISODateSurpasses says that this does not go past the second date. ISODateSurpasses compares the years first, then the months, then the weeks and the days. Its step 5 ends it when no months are to be added: the date is not past the other.

**The problem.** Weeks and days can be to be added all the same. For every difference with zero months ISODateSurpasses says *false* then, however many days are added, and the loop over the days never ends. That is every `until` and `since` in days or weeks.

**A program.**

```js
const a = Temporal.PlainDate.from("2020-01-31");
print(a.until("2020-02-03").toString());
print(a.since("2020-01-01").toString());
print(a.until("2020-03-01", { largestUnit: "weeks" }).toString());
```

**What the transcription does.** The transcription has the step as it is. Run as written, the program never gets past its second line. The generated Lean ends the operation there only when no weeks and no days are to be added either (`corrections.txt` of Temporal, `temporal-days-without-months`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `P3D`, `P30D` and `P4W2D`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about the step on Dec 29 2026.
