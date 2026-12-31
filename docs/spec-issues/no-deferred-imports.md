# Deferred imports, by engine

**Clause**: Deferred Imports Evaluation of Dec 7 2026, `sec-imports` and `sec-left-hand-side-expressions`.

**What the text says.** `import defer * as ns from "m"` and `import.defer("m")` are new syntax.

**The problem.** Not every engine ships the proposal, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
() => import.defer("m");
```

**What engines do.** V8 and SpiderMonkey throw a *SyntaxError* for both, and JavaScriptCore has them. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The transcription has both. With the profiles `v8` and `spidermonkey` two more early errors refuse them (`corrections.txt` of `defer-import-eval`, `no-deferred-imports`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text.
