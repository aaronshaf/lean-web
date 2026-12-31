# The length of `Error.captureStackTrace`

**Clause**: Error.captureStackTrace of Mar 26 2026, `sec-error.capturestacktrace`.

**What the text says.** The heading is "Error.captureStackTrace ( _error_ [ , _limitFunction_ ] )", so the *"length"* of the function is 1 (§18).

**The problem.** No engine has it so.

**A program.**

```js
Error.captureStackTrace.length;
```

**What engines do.** It is 2 in V8 and SpiderMonkey, and 0 in JavaScriptCore ([capture-stack-trace-takes-none](capture-stack-trace-takes-none.md)). Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** InitializeHostDefinedRealm gives it the 2 with the profiles `v8` and `spidermonkey` (`corrections.txt` of `error-capturestacktrace`, `capture-stack-trace-takes-two`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-error-capturestacktrace were not searched for this.
