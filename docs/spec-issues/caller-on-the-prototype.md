# `caller` and `arguments` of `Function.prototype`

**Clause**: Legacy reflection features for functions of Feb 28 2020, IsAllowedReceiverFunctionForCallerAndArguments, step 3, “get Function.prototype.caller” and “get Function.prototype.arguments”.

**What the text says.** `Function.prototype` has *"caller"* and *"arguments"* as accessor properties, whose set accessor functions are *undefined*. The getters answer for a function that is not strict, and throw for one of another realm. In ES2026 (§10.2.4) all four functions are %ThrowTypeError%.

**The problem.** The engines have setters as well, and answer for the functions of every realm.

**A program.**

```js
Object.getOwnPropertyDescriptor(Function.prototype, "caller").set.name;
(() => {}).caller;
```

**What engines do.** The name is `set caller` in all three, and `get caller`, `get arguments` and `set arguments` for the others. The getters have *"length"* 0 and the setters 1. The properties are configurable and not enumerable. A *TypeError* for a strict function, an arrow function, a method, a generator, an async function, a class, a built-in or a bound function, and for any other value; so in the second line. For a function that is not strict the getter answers, and the setter does nothing, whatever realm it is of. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run, last on Dec 31 2026.

**What the transcription does.** The text. The profiles of the three engines have the setters, and do not ask for the realm (`corrections.txt` of `legacy-function-reflection`, `caller-on-the-prototype`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. `test262` has the functions of ES2026 there ([own-caller-of-a-function](own-caller-of-a-function.md)).

**Known elsewhere.** test262 asserts ES2026, in `built-ins/ThrowTypeError/unique-per-realm-function-proto.js`. The issues of claudepache/es-legacy-function-reflection were not searched for this.
