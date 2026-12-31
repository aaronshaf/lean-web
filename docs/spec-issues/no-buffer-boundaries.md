# `\A`, `\z` and `\Z`, by engine

**Clause**: RegExp Buffer Boundaries of Jul 10 2026, `sec-patterns`.

**What the text says.** With the flag `u` or `v`, `\A` is the start of the input, `\z` its end, and `\Z` its end or the line terminator before it.

**The problem.** Not every engine ships the proposal, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
/\Aa\z/u.test("a");
```

**What engines do.** V8 and JavaScriptCore throw a *SyntaxError*, and SpiderMonkey has them. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The transcription has them. With the profiles `v8` and `javascriptcore` an early error refuses them (`corrections.txt` of `regexp-buffer-boundaries`, `no-buffer-boundaries`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text.
