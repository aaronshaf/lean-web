# The length of `Error.captureStackTrace` in JavaScriptCore

**Clause**: Error.captureStackTrace of Mar 26 2026, `sec-error.capturestacktrace`.

**What the text says.** The heading is "Error.captureStackTrace ( _error_ [ , _limitFunction_ ] )", so the *"length"* of the function is 1 (§18).

**The problem.** No engine has it so.

**A program.**

```js
Error.captureStackTrace.length;
```

**What engines do.** It is 0 in JavaScriptCore, and 2 in the other two ([capture-stack-trace-takes-two](capture-stack-trace-takes-two.md)). Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** InitializeHostDefinedRealm gives it the 0 with the profile `javascriptcore` (`corrections.txt` of `error-capturestacktrace`, `capture-stack-trace-takes-none`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-error-capturestacktrace were not searched for this.
