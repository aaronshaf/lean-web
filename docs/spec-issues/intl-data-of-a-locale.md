# What no locale's data are like

**Clause**: ECMA-402, 13th edition, §11.2.3 and §16.2.3, about what the data of a locale have to be like.

**What the text says, and what the locales have.**

| Clause | What it asks for | What the locales have |
|---|---|---|
| §16.2.3, the rule about the three patterns by the sign | The pattern for what is negative has the place `{minusSign}` in it | With the option `currencySign: "accounting"` a negative amount stands in brackets, in 420 of the 928 locales that Node has, English among them, and there is no sign. §16.4 speaks of such brackets itself |
| §11.2.3, the sets of fields that every locale has a format for | Four of the sets have a period of the day beside the hour, whatever hours the format is for | A period of the day stands beside hours up to 12 alone. No locale has a pattern with one for hours up to 24 |
| §11.2.3.1, the row of `[[pattern12]]` | A pattern for twelve hours has `{ampm}` or `{dayPeriod}` in it | In the French of Cameroon one in the afternoon is `1:00`, and in the Spanish of Argentina `01:00:00` with seconds, and nothing says which half of the day it is |
| §11.2.3 | A set such as year, month and day, for every calendar | In all calendars but the Gregorian one, that of ISO 8601 and the two of China and Korea, a year is written with its era: 2026 is Reiwa 8 in the Japanese calendar |

**A program.**

```js
const money = new Intl.NumberFormat("en", { style: "currency", currency: "USD", currencySign: "accounting" });
print(money.format(-5), money.formatToParts(-5).map((part) => part.type).join());
const hour = (hourCycle) => new Intl.DateTimeFormat("en", { hour: "numeric", dayPeriod: "long", hourCycle, timeZone: "UTC" });
print(hour("h12").format(46800000), "|", hour("h23").format(46800000), "|", String(hour("h23").resolvedOptions().dayPeriod));
const day = new Intl.DateTimeFormat("en-u-ca-japanese", { year: "numeric", month: "numeric", day: "numeric", timeZone: "UTC" });
print(day.format(0), day.resolvedOptions().era);
const minutes = new Intl.DateTimeFormat("fr-CM", { hour: "numeric", minute: "numeric", hour12: true, timeZone: "UTC" });
print(minutes.format(46800000));
```

**What the transcription does.** These sentences have no steps. `Intl.Lawful` asks what they ask but for these four: a negative amount can have both brackets in the place of its sign, a format can have the fields of one of the four sets with a period of the day in its form for twelve hours alone, a pattern for twelve hours can be the one for twenty-four, and an era can stand beside a year (`areSignPatterns`, `isFor`, `isFormat` and `hasOnly` in `lean/Intl/Laws.lean`). The suite `locales` looks at every locale.

**What engines do.** All three print `($5.00) literal,currency,integer,decimal,fraction,literal`, `1 in the afternoon | 13 | undefined`, `1/1/45 S narrow` and `1:00`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026.

**Known elsewhere.** No report was looked for.
