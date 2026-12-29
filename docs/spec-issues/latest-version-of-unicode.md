# The latest version of Unicode is not that of any engine

**Clause**: ES2026 §2 Conformance, second paragraph.

**What the text says.**

> A conforming implementation of ECMAScript must interpret source text input in conformance with the latest version of the Unicode Standard and ISO/IEC 10646.

**The problem.** On the day a version of Unicode is published, the implementations that conform by this sentence are those that change on that day. The text names no version (its list of normative references has the address of the latest one, §3), and Unicode 18.0.0 is the latest today. An engine brings its data with it, and has the next version with a later release.

**A program.** U+0558 is a letter since 18.0.0, and U+10940 since 17.0.0:

```js
print(/\p{L}/u.test("\u{10940}"), /\p{L}/u.test("\u0558"));
```

**What the transcription does.** The text has no step for it: identifiers, white space, case and the properties of patterns come from Unicode's files. Every profile has those of 17.0.0, as [DIFFERENCES.md](../../DIFFERENCES.md) says under “Unicode's version, by profile”. By the sentence it would be `true true` today.

**What engines do.** All three print `true false`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run. test262 is written for 17.0.0 too.

**Known elsewhere.** The draft of Dec 23 2026 has the same sentence.
