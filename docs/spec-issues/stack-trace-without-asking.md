# JavaScriptCore puts a captured stack there without asking

**Clause**: Error.captureStackTrace of Mar 26 2026, `sec-error.capturestacktrace`, step 6.a.

**What the text says.** The property is defined with "? DefinePropertyOrThrow", so an object that is frozen, or has a fixed *"stack"*, or a Proxy whose trap says no, ends the call with a *TypeError*.

**The problem.** JavaScriptCore never throws there.

**A program.**

```js
const o = Object.freeze({ stack: 1 });
Error.captureStackTrace(o);
o.stack;
```

**What engines do.** JavaScriptCore puts the property into the object, also into one that is frozen or not extensible, and leaves a Proxy as it is without calling a trap. The other two do as the text says. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** With the profile `javascriptcore` the step is as there (`corrections.txt` of `error-capturestacktrace`, `stack-trace-without-asking`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The bugs of WebKit were not searched for this.
