# Contractions behind blocked marks

**Clause**: UTS #10, versions 17.0.0 and 18.0.0, §3.5, the paragraph behind UTS10-D35, beside §7.2, S2.1.1 to S2.1.3.

**What the text says.** S2.1.1 asks to process each non-starter that follows a match, and S2.1.2 to look for a longer match with it if it is not blocked. §3.5 describes the same search and says that it ends at the first non-starter that is blocked.

**The problem.** The two are not the same where a mark is blocked and one behind it is not. The marks of `<0438, 0327, 0327, 0306>` are two cedillas and a breve. The second cedilla has the combining class of the first one and is blocked by it. The breve has a higher class than both, so nothing blocks it, and `<0438, 0306>` is a contraction of the default table: the letter U+0439, which has another primary weight than U+0438. By S2.1.1 the text begins with this letter, and by §3.5 with the other one.

**A program.**

```js
new Intl.Collator("ru", { sensitivity: "base" }).compare("\u0438\u0327\u0327\u0306", "\u0439")
```

This is `0` by the steps, and `-1` by §3.5.

**What the transcription does.** It follows the steps (`Unicode.Collation.ElementTable.extended`; `Unicode.CollationTest.blocked_marks_end_no_search`). The conformance tests of both versions have no text that tells the two apart: all 862,062 lines pass either way.

**What engines do.** All three give `0`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/contractions-behind-blocked-marks.js` holds them to it.

**Known elsewhere.** We found nothing about it, with a search by keyword on Dec 30 2026.
