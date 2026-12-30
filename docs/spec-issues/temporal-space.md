# The space between a date and a time

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-iso8601grammar`, the production of `DateTimeSeparator`.

**What the text says.** Between a date and a time stands a `T`, a `t`, or a space, for which the production has an abbreviation, `<SP>`.

**The problem.** The abbreviations of ECMA-262 come from its tables of white space and of line terminators (§12.2, §12.3), and `<SP>` is not among them; the proposal does not define it either. A table of an earlier edition had it for U+0020.

**A program.**

```js
print(Temporal.PlainDateTime.from("2020-01-01 12:30").toString());
```

**What the transcription does.** The transcription has the production as it is, and `gen` refuses an abbreviation that no table has. The generated Lean has the character U+0020 in its place (`corrections.txt` of Temporal, `temporal-space`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `2020-01-01T12:30:00`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run. They refuse a tab and a no-break space there.

**Known elsewhere.** A search of the web by keyword found nothing about it on Dec 29 2026.
