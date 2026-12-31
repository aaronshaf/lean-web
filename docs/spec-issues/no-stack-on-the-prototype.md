# `Error.prototype.stack`, by engine

**Clause**: The Error Stack Accessor of May 21 2026, `sec-get-error.prototype-stack`.

**What the text says.** `Error.prototype` has an accessor property *"stack"*.

**The problem.** Not every engine ships the proposal, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
Object.getOwnPropertyDescriptor(Error.prototype, "stack");
```

**What engines do.** V8 and JavaScriptCore have none there: each error has a property of its own. SpiderMonkey has it. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The transcription has it. A realm of the profiles `v8` and `javascriptcore` does not get it (`corrections.txt` of `error-stack-accessor`, `no-stack-on-the-prototype`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text.
