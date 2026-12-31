# A slot for a stack that nothing fills

**Clause**: Error.captureStackTrace of Mar 26 2026, `sec-error.capturestacktrace`, step 7.c, and `sec-error.capturestacktrace-getter`, step 2.a.

**What the text says.** Where an engine has an accessor, the steps make a String for the stack, "define a new [[StackTrace]] internal slot on" the object, and define *"stack"* with a getter that returns what is in the slot.

**The problem.** No step puts the String into the slot, whose value is *undefined* then (§6.1.7.2). And ES2026 has no slots that come later: "internal slots are allocated as part of the process of creating an object and may not be dynamically added to an object" (§6.1.7.2).

**A program.**

```js
const o = {};
Error.captureStackTrace(o);
typeof o.stack;
```

**What engines do.** It is a String in all three. V8 is the one with an accessor.

**What the transcription does.** The slot is an entry in [[PrivateElements]] of the object, under a Private Name of the realm that no program can name, and it gets the String (`corrections.txt` of `error-capturestacktrace`, `stack-trace-in-its-slot`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-error-capturestacktrace were not searched for this.
