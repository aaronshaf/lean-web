# Source phase imports, by engine

**Clause**: Source Phase Imports of Mar 25 2026, `sec-imports` and `sec-left-hand-side-expressions`.

**What the text says.** `import source s from "m"` and `import.source("m")` are new syntax.

**The problem.** Not every engine ships the proposal, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
() => import.source("m");
```

**What engines do.** Chromium 159, whose V8 is the one of the profile `v8`, and JavaScriptCore throw a *SyntaxError* for both. SpiderMonkey has them. So has Node, whose V8 has them turned on. Chromium 159 was asked on Dec 30 2026, and Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The transcription has both. With the profiles `v8` and `javascriptcore` two more early errors refuse them (`corrections.txt` of `source-phase-imports`, `no-source-phase-imports`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text.
