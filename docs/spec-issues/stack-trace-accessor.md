# V8 defines an accessor for a captured stack

**Clause**: Error.captureStackTrace of Mar 26 2026, `sec-code-realms`, `sec-error.capturestacktrace` and `sec-error.capturestacktrace-setter`.

**What the text says.** A field of the realm, [[ErrorCaptureStackTraceStrategy]], says whether *"stack"* is a data property or an accessor. No step gives it a value.

**The problem.** Each engine does one of the two, and V8 differs from the text in the details of its accessor.

**A program.**

```js
const o = {};
Error.captureStackTrace(o);
o.stack = 5;
Object.getOwnPropertyDescriptor(o, "stack").get.call(Object.create(o));
```

**What engines do.** V8 defines an accessor, whose two functions have no name; SpiderMonkey and JavaScriptCore define a data property. In V8 the property stays an accessor when it is set, and the getter gives the new value, where the text's setter defines a data property. Its two functions also look for the slot in the objects that the object inherits from, and take the global object for *undefined*; the text's look at the object alone. For a Proxy V8 throws a *TypeError*. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** InitializeHostDefinedRealm sets the field, and the other three things are as in V8 with the profile `v8` (`corrections.txt` of `error-capturestacktrace`, `stack-trace-accessor`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-error-capturestacktrace were not searched for this.
