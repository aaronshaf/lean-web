# The days between two times in V8, where a day comes twice or is left out

**Clause**: Temporal, the proposal of Dec 21 2026: `sec-temporal-differencezoneddatetime`, step 15; `sec-temporal-nudgetocalendarunit`, steps 5.a.iii, 6.a.iii and 12.

**What the text says.** The assertions of these operations say that the days and the time of a difference have the same sign, that a point in time is between the two dates that it is rounded to, and that these are not the same instant. None of it has to hold ([temporal-days-out-of-order](temporal-days-out-of-order.md)).

**The problem.** V8 throws where the other two engines give an answer.

**A program.**

```js
const show = (f) => { try { return String(f()); } catch (error) { return error.name; } };
const at = (text) => Temporal.ZonedDateTime.from(text);
const change = at("1867-10-18T15:33:32-08:58[America/Juneau]");
const early = change.subtract({ hours: 10 }), late = change.add({ hours: 1 }), behind = change.add({ hours: 13 });
print(show(() => early.until(late, { largestUnit: "day" })), show(() => early.until(late).total({ unit: "year", relativeTo: early })));
print(show(() => behind.until(change, { largestUnit: "day" })), show(() => behind.until(change, { smallestUnit: "day", largestUnit: "day" })), show(() => behind.until(change).total({ unit: "year", relativeTo: behind })));
const noon = at("2012-01-01T12:00[Pacific/Apia]");
print(show(() => Temporal.Duration.from({ days: -1 }).total({ unit: "day", relativeTo: noon })), show(() => Temporal.Duration.from({ days: -1 }).total({ unit: "month", relativeTo: noon })));
```

**What engines do.** In V8 a difference is a *RangeError* where its days and its time have different signs, also when it is rounded or asked for a total. Where the point in time is not between the two dates, or the two are the same instant, it throws an *Error*, which is none of the errors that Temporal's text throws. Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run:

| V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|
| `RangeError RangeError` | `RangeError 0.0012557077625570776` | `RangeError 0.001248864668483197` |
| `PT11H Error Error` | `RangeError RangeError RangeError` | `PT11H PT0S 0.001248864668483197` |
| `Error -0.03333333333333333` | `0 -0.03333333333333333` | `RangeError -0.03333333333333333` |

**What the transcription does.** With the profile `v8`, the generated steps throw the same errors (`corrections.txt` of Temporal, `temporal-days-in-v8`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** What is known about the text is on [temporal-days-out-of-order](temporal-days-out-of-order.md). A search of the web by keyword found nothing about what V8 does here on Dec 31 2026.
