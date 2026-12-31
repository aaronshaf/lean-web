# The days between two times in JavaScriptCore, where a day comes twice or is left out

**Clause**: Temporal, the proposal of Dec 21 2026: `sec-temporal-nudgetocalendarunit`, step 4; `sec-temporal-totalrelativeduration`, step 1.a.

**What the text says.** `total` and the rounding of `until`, `since` and `round` are one operation: it takes two dates, one unit apart, in the direction of the difference, and asserts that the point in time is between them and that they are not the same instant. Neither has to hold ([temporal-days-out-of-order](temporal-days-out-of-order.md)).

**The problem.** JavaScriptCore finds a total in another way than a rounded difference, so the two can disagree about the direction.

**A program.**

```js
const show = (f) => { try { return String(f()); } catch (error) { return error.name; } };
const at = (text) => Temporal.ZonedDateTime.from(text);
const change = at("1867-10-18T15:33:32-08:58[America/Juneau]");
const early = change.subtract({ hours: 10 }), late = change.add({ hours: 1 }), behind = change.add({ hours: 13 });
print(show(() => early.until(late, { smallestUnit: "day", largestUnit: "day" })), show(() => early.until(late).total({ unit: "day", relativeTo: early })), show(() => early.until(late).total({ unit: "month", relativeTo: early })));
print(show(() => behind.until(change, { smallestUnit: "month", largestUnit: "month" })), show(() => behind.until(change).total({ unit: "month", relativeTo: behind })));
const noon = at("2012-01-01T12:00[Pacific/Apia]");
print(show(() => Temporal.Duration.from({ days: -1 }).round({ smallestUnit: "day", relativeTo: noon })), show(() => Temporal.Duration.from({ days: -1 }).total({ unit: "day", relativeTo: noon })));
```

**What engines do.** JavaScriptCore throws a *RangeError* where the two dates are the same instant, also when the next two would do. Its `total` differs from the text in these ways:

- It looks at the next two dates for every unit, where the text does so for months and years only.
- For weeks the direction is that of the two instants, and for days it is backwards as soon as either the days or the instants are.
- For months and years, where the days go in another direction than the instants, it counts forwards from the date and the time of the first one, taken as a new instant. Where these come twice that is the earlier one, a day before the instant that was asked about. So the total of an earlier time can be positive.

Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run:

| V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|
| `RangeError RangeError RangeError` | `-P2D 0.4583333333333333 -0.01747311827956989` | `-P1D 0.4583333333333333 0.014322916666666666` |
| `Error Error` | `RangeError RangeError` | `P1M 0.014322916666666666` |
| `Error Error` | `-P2D 0` | `RangeError RangeError` |

**What the transcription does.** With the profile `javascriptcore`, the generated steps have two operations of their own for a total (`corrections.txt` of Temporal, `temporal-days-in-javascriptcore`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** What is known about the text is on [temporal-days-out-of-order](temporal-days-out-of-order.md). A search of the web by keyword found nothing about what JavaScriptCore does here on Dec 31 2026.
