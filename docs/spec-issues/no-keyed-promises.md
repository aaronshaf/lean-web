# `Promise.allKeyed`, by engine

**Clause**: Await Dictionary of Oct 27 2026, `sec-promise.allkeyed` and `sec-promise.allsettledkeyed`.

**What the text says.** Promise has two more functions, `allKeyed` and `allSettledKeyed`.

**The problem.** Not every engine ships the proposal, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
typeof Promise.allKeyed;
```

**What engines do.** V8 and JavaScriptCore have neither, and SpiderMonkey has both. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The transcription has both. A realm of the profiles `v8` and `javascriptcore` does not get them (`corrections.txt` of `await-dictionary`, `no-keyed-promises`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text.
