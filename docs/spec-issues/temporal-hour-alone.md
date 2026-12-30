# A time that is only an hour has two trees

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal-iso8601grammar`, the production of `TimeSpec`.

**What the text says.** A time is written with colons between its parts, `12:30`, or without, `1230`. The grammar has a parameter for that, `Extended`, and a time is one of the two. The first alternative of `TimeSpec` is an hour with nothing after it.

**The problem.** That alternative is there with the parameter and without, so `12` is a time in both ways: the grammar gives two trees for one string, and ParseText (ECMA-262 §11.1.6) returns “a Parse Node”, one. Both trees have the same hour, and no step asks which it is.

**A program.**

```js
print(Temporal.PlainTime.from("12").toString());
print(Temporal.PlainDateTime.from("2020-01-01T12").toString());
```

**What the transcription does.** The transcription has the production as it is. Our parser says so when a text has two trees, and doesn't choose. The generated Lean has the alternative with `[+Extended]` in front (`corrections.txt` of Temporal, `temporal-hour-alone`), which leaves one of the two; [DIFFERENCES.md](../../DIFFERENCES.md) lists it. No program can see the difference.

**What engines do.** All three print `12:00:00` and `2020-01-01T12:00:00`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** A search of the web by keyword found nothing about it on Dec 29 2026.
