# The accessor `stack` in SpiderMonkey

**Clause**: the Error Stack Accessor of May 21 2026, `sec-get-error.prototype.stack`, step 3, and `sec-set-error.prototype.stack`, steps 3 and 4.

**What the text says.** The getter returns *undefined* for an object that is no error. The setter throws a *TypeError* for a value that is no String, and does nothing but throw for `Error.prototype` itself (SetterThatIgnoresPrototypeProperties).

**The problem.** SpiderMonkey, which alone has the accessor, does otherwise in all three.

**A program.**

```js
const { get, set } = Object.getOwnPropertyDescriptor(Error.prototype, "stack");
get.call({});
set.call({}, 1);
set.call(Error.prototype, "x");
```

**What engines do.** In SpiderMonkey the getter gives the empty String, the setter defines the property with the Number, and also on `Error.prototype`. It throws a *TypeError* only without an argument. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** With the profile `spidermonkey` the steps are as there (`corrections.txt` of `error-stack-accessor`, `stack-in-spidermonkey`), and `test262` follows the text; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The bugs of Firefox were not searched for this.
