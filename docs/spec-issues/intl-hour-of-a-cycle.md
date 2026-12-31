# The width of an hour depends on its cycle

**Clause**: ECMA-402, 13th edition, §11.2.3.1 and §11.1.2, steps 32 and 33.

**What the text says.** A format of a locale has one [[hour]], *"numeric"* or *"2-digit"*, and two patterns, one for twelve hours and one for twenty-four.

**The problem.** The locales write the two with different widths. In English one o'clock is `1:00 AM` and `01:00`, both for an hour that a program asked for as *"numeric"*, and `resolvedOptions` says which one it is. A format with one [[hour]] can only have one of them.

**A program.**

```js
for (const hourCycle of ["h12", "h23"]) {
  const format = new Intl.DateTimeFormat("en", { hour: "numeric", minute: "2-digit", hourCycle, timeZone: "UTC" });
  print(format.format(3600000), format.resolvedOptions().hour);
}
```

**What the transcription does.** The transcription has the steps as they are. In what is generated, step 32 takes the format that goes with twelve hours where the format that was found has one, and leaves the data of the locale as they are, which other formatters share (`spec-data/ecma402/13/corrections.txt`, `intl-hour-of-a-cycle`). A format that is put together from a date and a time (§11.5.1, step 4) has such a one, too, with the fields of the date. With Temporal's chapter the format of a style is chosen by the cycle before the formats for Temporal's objects are made from it, since these ask for its fields again. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `1:00 AM numeric` and `01:00 2-digit`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026.

With a style, `timeStyle` alone or beside `dateStyle`, they were run on Dec 31 2026 in the 245 languages that all three have. By the steps as they are, an hour of twelve has as many digits as one of twenty-four in each of them. In 56 languages, English, Hindi and Korean among them, all three write one digit for twelve hours and two for twenty-four, and so do we with the correction. In 20 it is one digit for both. In the other 169 it is two for both, by the steps and here, and in V8 and JavaScriptCore; SpiderMonkey writes one digit for twelve hours in 164 of them, `1:00 AM` in French, which is a departure of its own (`twelve-hours-of-a-style` in [disagreements.md](../disagreements.md)).

**Known elsewhere.** A search of the web by keyword found nothing about it on Dec 30 2026.
