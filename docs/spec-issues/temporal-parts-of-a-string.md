# Which part of a string a number is read from

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-parsetemporaldurationstring`, steps 12.c and 14.c, and `sec-temporal-parseisodatetime`, step 7; the grammar in `sec-temporal-iso8601grammar`.

**What the text says.** Both operations parse a string and then take the numbers from the tree, each time as the text of a nonterminal that is somewhere below a node.

- In a duration, the fraction of the hours is the fraction that the part with the hours contains, and likewise for the minutes.
- In a date and time, the hour, the minute, the second and its fraction are those that the whole string contains.

**The problem.** There can be another one below that node.

- In the grammar, the part with the hours contains the part with the minutes, and that one the part with the seconds. So `PT1H2.25M` has its fraction in the part with the hours, too, and an hour with a fraction may have nothing after it, which the operation asserts. In `PT1M2.25S` the minutes have the fraction of the seconds in the same way.
- The offset from UTC has an hour, a minute, a second and a fraction as well. A time that is only an hour, `T12+05:30`, has the minutes of its offset then, and a time without a second those of an offset with seconds.

**A program.**

```js
print(Temporal.Duration.from("PT1H2.25M").toString());
print(Temporal.Duration.from("PT1M2.25S").toString());
print(Temporal.PlainDateTime.from("2020-01-01T12+05:30").toString());
print(String(Temporal.Instant.from("1970-01-01T00:00-00:00:00.999999999").epochNanoseconds));
```

**What the transcription does.** The transcription has the steps as they are. Run as written, the first two lines stop at such an assertion, the third prints `2020-01-01T12:30:00`, and the fourth `1999999998`, twice the offset. The generated Lean looks for the fraction among the direct children of the part, and for the time in |Time| only (`corrections.txt` of Temporal, `temporal-parts-of-a-string`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `PT1H2M15S`, `PT1M2.25S`, `2020-01-01T12:00:00` and `999999999`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about these steps on Dec 29 2026.
