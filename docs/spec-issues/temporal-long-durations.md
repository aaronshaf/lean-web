# A negative duration that has one day too many

**Clause**: Temporal, the proposal of Dec 21 2026, `sec-temporal.duration.prototype.round`, step 28.d, and `sec-temporal.duration.prototype.total`, step 13.d; `sec-isvalidduration`, `sec-temporal-addtime`.

**What the text says.** Relative to a date without a time zone, `round` and `total` add the hours, minutes and seconds of the duration to midnight. That gives a time and a number of days, and the days go into a Record with AdjustDateDurationRecord. The two steps call it with `!`: it never throws there.

**The problem.** It can. The days are rounded down, so a negative duration that isn't a whole number of days gets one more. A duration can be up to 2<sup>53</sup> - 1 seconds long. That is 104,249,991,374 days and some hours, and 104,249,991,375 days are longer than any duration may be, so AdjustDateDurationRecord throws a *RangeError*.

**A program.**

```js
const long = Temporal.Duration.from({ seconds: Number.MIN_SAFE_INTEGER });
const relativeTo = "2020-01-01";
for (const f of [() => long.round({ smallestUnit: "year", relativeTo }), () => long.total({ unit: "year", relativeTo })]) {
  try { print(f()); } catch (e) { print(e.name); }
}
```

**What the transcription does.** The transcription has the steps as they are. Run as written, the program stops there, since `!` asserts what isn't so. The generated Lean has `?` in both steps (`corrections.txt` of Temporal, `temporal-long-durations`), so that the error reaches the program; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `RangeError` twice: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** test262 has a test for each of the two, `relativeto-plaindate-large-time-component-out-of-range.js` in the folders of `round` and `total`, from 2026. It asks for a *RangeError*, and the step that it quotes has `?`, so somebody has seen it; the text of Dec 21 2026 still has `!`. A search of the web by keyword found nothing more on Dec 29 2026.
