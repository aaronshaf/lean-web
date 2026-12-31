# The days between two times in SpiderMonkey, where a day comes twice or is left out

**Clause**: Temporal, the proposal of Dec 21 2026: `sec-temporal-differencezoneddatetime`, step 13; `sec-temporal-computenudgewindow`, steps 3.f, 3.g, 4.c and 4.d; `sec-temporal-nudgetocalendarunit`, steps 14 and 15.

**What the text says.** One of three dates does for the days between two points in time. To round to a unit there are two dates, one unit apart, and for months and years also the next two if the point in time is not between the first ones. The two dates are never the same instant ([temporal-days-out-of-order](temporal-days-out-of-order.md)).

**The problem.** Each of these can fail, and SpiderMonkey goes on in a way of its own.

**A program.**

```js
const show = (f) => { try { return String(f()); } catch (error) { return error.name; } };
const at = (text) => Temporal.ZonedDateTime.from(text);
const change = at("1867-10-18T15:33:32-08:58[America/Juneau]");
const early = change.subtract({ hours: 10 }), late = change.add({ hours: 1 }), behind = change.add({ hours: 13 });
print(show(() => behind.until(change, { largestUnit: "day" })), show(() => behind.until(change).total({ unit: "month", relativeTo: behind })));
print(show(() => early.until(late, { smallestUnit: "day", largestUnit: "day" })), show(() => early.until(late).total({ unit: "day", relativeTo: early })), show(() => early.until(late, { smallestUnit: "week", largestUnit: "week" })));
const noon = at("2012-01-01T12:00[Pacific/Apia]");
print(show(() => Temporal.Duration.from({ days: -1 }).round({ smallestUnit: "day", relativeTo: noon })), show(() => Temporal.Duration.from({ days: -1 }).total({ unit: "day", relativeTo: noon })));
```

**What engines do.** SpiderMonkey throws a *RangeError* where none of the three dates does. For days and weeks it looks at the next two dates as well, and only once, whether or not the point in time is between them. Two dates at the same instant are the second one when it rounds, and the total is 0. Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run:

| V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|
| `PT11H Error` | `RangeError RangeError` | `PT11H 0.014322916666666666` |
| `RangeError RangeError RangeError` | `-P2D 0.4583333333333333 -P1W` | `-P1D 0.4583333333333333 PT0S` |
| `Error Error` | `-P2D 0` | `RangeError RangeError` |

**What the transcription does.** With the profile `spidermonkey`, the generated steps do this too (`corrections.txt` of Temporal, `temporal-days-in-spidermonkey`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** [Mozilla's bug 2029455](https://bugzilla.mozilla.org/show_bug.cgi?id=2029455) says of the last line that the total should be -1. More is on [temporal-days-out-of-order](temporal-days-out-of-order.md).
