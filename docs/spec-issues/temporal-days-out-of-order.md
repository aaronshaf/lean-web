# Days between two times where a day comes twice, or is left out

**Clause**: Temporal, the proposal of Dec 21 2026: `sec-temporal-differencezoneddatetime`, step 12; `sec-temporal-combinedateandtimeduration`, step 3; `sec-temporal-nudgetocalendarunit`, steps 5.a.ii, 6.a.ii, 13, 17, 20 and 21.a; `sec-applyunsignedroundingmode`, step 2; `sec-temporal-nudgetozonedtime`, step 8; `sec-temporal-differencetemporalzoneddatetime`, step 10.

**What the text says.** To find the days between two points in time, DifferenceZonedDateTime tries up to three dates for the last one, and asserts that one of them does. What is left then is a time in the same direction. To round to a unit, NudgeToCalendarUnit takes the two dates around the second point in time, one unit apart, and asserts that it is between them and that they are not the same instant. NudgeToZonedTime asserts that the day whose hours it rounds goes in the direction of the difference.

**The problem.** All of this rests on a later date being a later instant. In 1867 the clocks of Alaska went back by a whole day, and October 18 came twice: 5:33 on the 19th is eleven hours before 16:33 on the 18th. Then none of the three dates does, or the days go in one direction and the time in the other. In 2011 Samoa had no December 30, so that noon of that day and noon of the next are the same instant. Where clocks go back by an hour the second point in time can be behind both dates as well, by minutes.

**A program.**

```js
const show = (f) => { try { return String(f()); } catch (error) { return error.name; } };
const at = (text) => Temporal.ZonedDateTime.from(text);
const days = { largestUnit: "day", smallestUnit: "day" }, hours = { largestUnit: "day", smallestUnit: "hour" };
const early = at("1867-10-19T05:33:32+15:02[America/Juneau]"), late = at("1867-10-18T16:33:32-08:58[America/Juneau]");
print(show(() => early.until(late)), show(() => early.until(late, days)));
const change = at("1867-10-18T15:33:32-08:58[America/Juneau]");
print(show(() => change.add({ hours: 13 }).until(change, hours)), show(() => change.add({ hours: 13 }).until(change, days)));
const january = at("2012-01-01T12:00[Pacific/Apia]"), december = at("2011-12-31T06:30[Pacific/Apia]");
print(show(() => january.until(december, hours)), show(() => january.until(december, days)));
```

**What engines do.** None of them stops, and no two do the same. Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run:

| V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|
| `PT11H RangeError` | `PT11H -P2D` | `PT11H -P1D` |
| `PT11H Error` | `RangeError RangeError` | `PT11H PT0S` |
| `-P2DT5H Error` | `-P2DT5H -P2D` | `-P2DT5H RangeError` |

They have this in common: hours are rounded as if the day went the right way, with the same answer in all three, and a result whose days and time have different signs is a *RangeError*. SpiderMonkey and JavaScriptCore round a point in time that is behind the second date to that date. What each does besides is in [temporal-days-in-v8](temporal-days-in-v8.md), [temporal-days-in-spidermonkey](temporal-days-in-spidermonkey.md) and [temporal-days-in-javascriptcore](temporal-days-in-javascriptcore.md).

It was measured from outside, and nobody has read it in the source: `until` and `total` in days, weeks, months and years, with seven rounding modes and increments from 1 to 3, on 130,240 pairs of points in time around changes of the clocks in sixteen time zones, by up to a day. The rules on these pages give what each engine gave for all of them.

**What the transcription does.** The transcription has the assertions as they are, and with the profile `test262` a run stops there by name. With the profiles of the engines the generated steps go on (`corrections.txt` of Temporal, `temporal-days-out-of-order`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The two dates at one instant are reported as [tc39/proposal-temporal#3310](https://github.com/tc39/proposal-temporal/issues/3310), as [Mozilla's bug 2029455](https://bugzilla.mozilla.org/show_bug.cgi?id=2029455) says. Mozilla has two more, [2028872](https://bugzilla.mozilla.org/show_bug.cgi?id=2028872) about the days and the time in Alaska, and [2042737](https://bugzilla.mozilla.org/show_bug.cgi?id=2042737) about the hours of a day that was left out, and calls each a mistake of the text; we found no issue of TC39 for these two. test262 asks for none of these answers, as far as its tests ran here.
