# Descriptions of Temporal that its steps don't keep

**Clause**: Temporal, the proposal of Dec 21 2026, the sentences that say what an object or an operation is, by row below.

**What the text says.** A sentence stands in front of the steps of an operation, beside a field, or at the start of the chapter of an object. For these, the steps say something else, or the sentence leaves out a case. In our own words:

| Where | What the sentence says | What the steps do |
|---|---|---|
| CompareTimeRecord, `sec-temporal-comparetimerecord` | -1 when the second time is the earlier one, 1 when the first one is | The other way round |
| DifferencePlainDateTimeWithRounding and DifferencePlainDateTimeWithTotal, `sec-temporal-differenceplaindatetimewithrounding`, `sec-temporal-differenceplaindatetimewithtotal` | A RangeError when one of the two date-times is out of the range | Not when both are the same, which is asked first |
| TemporalZonedDateTimeToString, `sec-temporal-temporalzoneddatetimetostring` | The String has the time zone and the calendar in brackets | Only when the options ask for them, and the ISO calendar only when it is asked for |
| NudgeToCalendarUnit, `sec-temporal-nudgetocalendarunit` | Which end it takes depends on which one is closer | On the rounding mode; how close they are counts only for those that begin with `half` |
| NudgeToDayOrTime, `sec-temporal-nudgetodayortime` | It rounds to units of time | To days as well, of 24 hours |
| DisambiguatePossibleEpochNanoseconds, `sec-temporal-disambiguatepossibleepochnanoseconds` | It takes one out of a List | The List can be empty, where a clock is put forward. Then it computes another time, or throws |
| TimeZoneEquals, `sec-temporal-timezoneequals` | *true* for one and the same identifier | Also for two identifiers of one zone |
| GetTemporalCalendarIdentifierWithISODefault, `sec-temporal-gettemporalcalendarslotvaluewithisodefault` | It looks for the property | Not on an object of Temporal with a calendar, whose slot it takes |
| GetTemporalRelativeToOption, `sec-temporal-gettemporalrelativetooption` | A RangeError for a value that can't be converted | A TypeError where a property is missing |
| MaximumTemporalDurationRoundingIncrement, `sec-temporal-maximumtemporaldurationroundingincrement` | It is given a String | A unit, which is an enum |
| ParseTemporalTimeZoneString, `sec-temporal-parsetemporaltimezonestring` | Whatever offset the String has becomes the zone | One with seconds is a RangeError |
| AddDurationToDate, `sec-temporal-adddurationtodate`, and those for the other objects with the same sentence | What is added leads forward, and what is subtracted back | A duration can be negative, and a time of the day begins again at midnight |
| Temporal.PlainDate and Temporal.ZonedDateTime, `sec-temporal-plaindate-objects`, `sec-temporal-zoneddatetime-objects` | The calendar, and the time zone, are Objects | Strings |
| Temporal.Duration, `sec-temporal-duration-objects` | Two methods make all of them | So do the constructor, `from`, and `with`, `negated`, `abs`, `add`, `subtract` and `round` |
| [[Era]] of a Calendar Fields Record, `sec-temporal-calendar-fields-records` | It has small letters only | Any String that the program gives |
| [[OffsetString]] there | Hours and minutes with a colon | Whatever ParseDateTimeUTCOffset takes, `+01` and `+0100` as well |
| Calendar Date Records and Calendar Fields Records, `sec-temporal-calendar-date-records`, `sec-temporal-calendar-fields-records` | They are for calendars other than that of ISO 8601 | They are made and used for that one, too |
| Internal Duration Records, `sec-temporal-internal-duration-records` | RoundTimeDuration is one of the operations that use them | It takes and returns a time duration, which is an integer |
| The getter `era` of Temporal.PlainDateTime, `sec-get-temporal.plaindatetime.prototype.era` | It is the property of Temporal.PlainDate.prototype | It is that of Temporal.PlainDateTime.prototype, which its heading names |
| AddTimeDuration and Add24HourDaysToTimeDuration, `sec-temporal-addtimeduration`, `sec-temporal-add24hourdaystonormalizedtimeduration` | They throw when the sum is greater than the longest time duration | Also when it is less than the longest negative one |
| TimeDurationFromEpochNanosecondsDifference, `sec-temporal-timedurationfromepochnanosecondsdifference` | The difference is not greater than the longest time duration | Nor is it less than the longest negative one: the assertion is about its absolute value |
| ParseMonthCode and ToOffsetString, `sec-temporal-parsemonthcode`, `sec-temporal-tooffsetstring` | A TypeError when the argument can't be converted to a String | When a method of the argument throws, that exception reaches the program |
| DefaultTemporalLargestUnit, `sec-temporal-defaulttemporallargestunit` | `round` takes the largest unit that is not zero when no `largestUnit` is given | It takes the larger one of that and of `smallestUnit`; and a duration of zero has ~nanosecond~ |
| The guideline for other calendars, `sec-temporal-nonisocalendardatetoiso` | For a month that the year doesn't have, the closest date in that year | The proposal "Intl era and monthCode", which has the steps for them, takes the same day of the last month: the first day of the fifteenth month of 2001 is 2001-12-01, and not 2001-12-31 |
| The instances of the eight constructors, `sec-properties-of-temporal-*-instances` | Each inherits from the prototype of its constructor | From that of the constructor that `new.target` is: `Reflect.construct(Temporal.PlainDate, [2020, 1, 1], Map)` inherits from `Map.prototype`. The same is so of ES2026's own instances |
| The eight constructors, `sec-temporal-*-constructor` | A constructor of a subclass must have a super call | None has to: a class can have no constructor of its own, or one that returns what `Reflect.construct` makes with its `new.target` |
| GetOption, `sec-getoption` | It gives the default when the value is *undefined* | When the default is ~required~ it throws a RangeError then |
| IsPartialTemporalObject, `sec-temporal-ispartialtemporalobject` | An object with a property `calendar` or `timeZone` is not what it asks for | It is, when the value of that property is *undefined* |

**A program** in which those can be seen that a program reaches without another calendar:

```js
const attempt = (run) => { try { return String(run()); } catch (error) { return error.name; } };
const first = Temporal.PlainDate.from("-271821-04-19"), zoned = (zone) => Temporal.Instant.from("2020-01-01T00:00Z").toZonedDateTimeISO(zone);
const relativeTo = "2020-01-01", hidden = Object.defineProperty(Temporal.PlainDate.from(relativeTo), "calendar", { get() { throw new Error("read"); } });
print(Temporal.PlainTime.compare("01:00", "02:00"),
  attempt(() => Temporal.Duration.from("PT0S").round({ relativeTo: first, largestUnit: "day" })),
  attempt(() => Temporal.Duration.from("PT1S").round({ relativeTo: first, largestUnit: "day" })),
  zoned("UTC").toString({ timeZoneName: "never" }),
  Temporal.Duration.from("P1M1D").round({ relativeTo, smallestUnit: "month", roundingMode: "ceil" }).toString(),
  Temporal.Duration.from("PT25H").round({ smallestUnit: "day" }).toString(),
  attempt(() => Temporal.PlainDate.from(hidden)), attempt(() => Temporal.Duration.from("P1D").round({ relativeTo: {}, largestUnit: "month" })),
  attempt(() => Temporal.PlainDate.from(relativeTo).toZonedDateTime("2020-01-01T00:00+01:00")),
  attempt(() => Temporal.PlainDate.from(relativeTo).toZonedDateTime("2020-01-01T00:00+01:00:30")),
  Temporal.PlainDate.from(relativeTo).add("-P1D").toString(), Temporal.PlainTime.from("23:00").add("PT2H").toString(),
  typeof zoned("UTC").calendarId, new Temporal.Duration(1).toString(),
  attempt(() => Temporal.ZonedDateTime.from({ year: 2020, month: 1, day: 1, timeZone: "+01:00", offset: "+01" })),
  attempt(() => Temporal.PlainDate.from(relativeTo).with({ year: 2021, calendar: undefined })),
  attempt(() => new Temporal.Duration(0, 0, 0, 0, 0, 0, -9007199254740991).subtract({ seconds: 1 })),
  attempt(() => Temporal.PlainDate.from({ calendar: "gregory", year: 2001, month: 15, day: 1 })),
  Object.getPrototypeOf(Reflect.construct(Temporal.PlainDate, [2020, 1, 1], Map)) === Map.prototype,
  new (class extends Temporal.PlainDate { constructor() { return Reflect.construct(Temporal.PlainDate, [2020, 1, 1], new.target); } })().day,
  attempt(() => zoned("UTC").getTimeZoneTransition({})),
  attempt(() => Temporal.PlainDate.from({ year: 2020, monthCode: { toString() { throw new EvalError(); } }, day: 1 })),
  Temporal.Duration.from("PT90M").round({ smallestUnit: "hour" }).toString());
```

**What the transcription does.** It has the steps, and a run does what they say. The marks of these sentences name this page.

**What engines do.** All three do as the steps say, and print the same line: `-1 PT0S RangeError 2020-01-01T00:00:00+00:00 P2M P1D 2020-01-01 TypeError 2020-01-01T00:00:00+01:00[+01:00] RangeError 2019-12-31 01:00:00
string P1Y 2020-01-01T00:00:00+01:00[+01:00] 2021-01-01 RangeError 2001-12-01[u-ca=gregory] true 1 RangeError EvalError PT2H`. Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026.

**Known elsewhere.** A search of the web by keyword found nothing about these sentences on Dec 30 2026.
