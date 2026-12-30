# Three steps for calendars that can't run as they are written

**Clauses**: the proposal "Intl era and monthCode" of Mar 18 2026, by the ids of its sections:

| Section | Operation | Step | What is wrong |
|---|---|---|---|
| `sec-temporal-yearcontainsmonthcode` | YearContainsMonthCode | 2 | It asks what ParseMonthCode returns for a field [[IsLeap]]. In Temporal, which has that operation, the field is [[IsLeapMonth]] |
| `sec-temporal-monthcodetoordinal` | MonthCodeToOrdinal | 5 | It takes the calendar's row in the table of additional month codes, and step 6 looks at a column of it. Nine of the fifteen calendars have no additional month, and so no row |
| `sup-temporal-nonisocalendardatetoiso` | NonISOCalendarDateToISO | 6 | Steps 4 and 5 have put the month into the year, and this one asks for the days of the month that was given: the fifteenth month of 2001 has none |

The words of the text are not here (spec 003 FR14).

**A program.** Each line goes through one of the steps.

```js
const from = (fields, options) => { try { return Temporal.PlainDate.from(fields, options).toString(); } catch (error) { return error.name; } };
print(from({ calendar: "hebrew", year: 5782, monthCode: "M05L", day: 3 }), from({ calendar: "hebrew", year: 5783, monthCode: "M05L", day: 3 }));
print(from({ calendar: "gregory", year: 2001, monthCode: "M05", day: 3 }));
print(from({ calendar: "gregory", year: 2001, month: 15, day: 31 }), from({ calendar: "gregory", year: 2001, month: 15, day: 31 }, { overflow: "reject" }));
```

**What the transcription does.** It has the steps as they are. The generated Lean has the three as the engines run them (`corrections.txt` of the proposal), and each follows a step of the
text that is there:

- YearContainsMonthCode asks for [[IsLeapMonth]], the field that ParseMonthCode returns by its own steps in Temporal.
- MonthCodeToOrdinal gives the number in the month code for a calendar without a row. That is what its step 6 gives for a row that has nothing in the column of leap months.
- NonISOCalendarDateToISO asks for the days of the month that its own steps 4 and 5 have chosen, and not of the one that was given.

A fourth line there changes nothing that runs: the text asserts that the loop of MonthCodeToOrdinal ends with a result, and the Lean has that assertion behind the loop.

**What engines do.** All three print `2022-02-04[u-ca=hebrew] 2023-02-24[u-ca=hebrew]`, `2001-05-03[u-ca=gregory]` and `2001-12-31[u-ca=gregory] RangeError`: Node 26.15.1 (V8 14.6), SpiderMonkey
162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026.

**Beside the steps**, two sentences say more than the tables that they are about. By `sec-ecma402-calendar-types` implementations have the calendars that CLDR has. CLDR has two more than the
table: `islamic`, of which it only says that it is a Hijri calendar, and `islamic-rgsa`, by what is seen in Saudi Arabia. Temporal refuses both, in all three engines and here (`tests/profiles/temporal-calendars.js`). And by
`sec-temporal-calendarsupportsera` the table of eras has all that are known, after CLDR's data. CLDR 48 has 232 more of Japan, before Meiji, and one for China and one for Korea, all without a
code and so without a name that a program could use. The engines have the eras of the table.

**Known elsewhere.** A search of the web by keyword found nothing about these steps on Dec 30 2026.
