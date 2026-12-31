# Buffer boundaries were written for an older grammar

**Clause**: RegExp Buffer Boundaries of Jul 10 2026, `sec-patterns` and `sec-regular-expressions-patterns`.

**What the text says.** |Assertion| has three more alternatives behind `$`: `\A`, `\z` and `\Z`, each with `[+UnicodeMode]`. The rest of the grammar that it shows is that of an edition without sets and without modifiers.

**The problem.** Taken as it stands, the proposal's |Assertion| would replace that of ES2026 (§22.2.1, §B.1.2), which has the parameter [UnicodeSetsMode].

**A program.**

```js
/\A[\p{L}--a]\z/v.test("b");
```

**What engines do.** SpiderMonkey, which has the proposal, has it beside sets.

**What the transcription does.** The three alternatives stand behind `$` in the two productions of ES2026, and all else of these stays (`corrections.txt` of `regexp-buffer-boundaries`, `buffer-boundaries-in-an-older-grammar`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is the age of the text, and no mistake.
