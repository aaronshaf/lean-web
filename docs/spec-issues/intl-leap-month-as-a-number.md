# A leap month as a number

**Clause**: ECMA-402, 13th edition, §11.5.5, steps 15.6.8 and 15.6.11.

**What the text says.** A month in the forms *"numeric"* and *"2-digit"* is its number, formatted by a NumberFormat and nothing else. For the other forms the text leaves the string to the locale.

**The problem.** In the calendars of China and Korea a leap month has the number of the month before it. Two months of one year would be written the same, and the locales have a mark for the second: Unicode's locale data has a pattern for it, by locale and calendar, and engines use it. The text has no place for such a mark.

**A program.**

```js
const chinese = new Intl.DateTimeFormat("zh-u-ca-chinese", { month: "numeric", day: "numeric", timeZone: "UTC" });
print(chinese.format(Date.UTC(2023, 1, 25)));
print(chinese.format(Date.UTC(2023, 2, 25)));
```

**What the transcription does.** The transcription has the steps as they are. In what is generated, step 15.6.11 asks the implementation for the string of a leap month before it appends one (`spec-data/ecma402/13/corrections.txt`, `intl-leap-month-as-a-number`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `2-6` and `闰2-4`; the part of the second is `month` with the value `闰2`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026. In English it is `2bis`, and `윤2` in Korean.

**Known elsewhere.** A search of the web by keyword found nothing about the step on Dec 30 2026.
