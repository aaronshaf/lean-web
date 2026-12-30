# `caller` and `arguments` of `Function.prototype`

**Clause**: ES2026 §10.2.4 AddRestrictedFunctionProperties ( _F_, _realm_ ), step 1.

**What the text says.** `Function.prototype` has *"caller"* and *"arguments"* as accessor properties, and all four functions are %ThrowTypeError%.

**The problem.** The engines have other functions there, which answer for a function that is not strict ([caller-of-a-function](caller-of-a-function.md)).

**A program.**

```js
Object.getOwnPropertyDescriptor(Function.prototype, "caller").get.name;
(() => {}).caller;
```

**What engines do.** The name is `get caller` in all three, and `get arguments`, `set caller` and `set arguments` for the others. The getters have *"length"* 0 and the setters 1. The properties are configurable and not enumerable. A *TypeError* for a strict function, an arrow function, a method, a generator, an async function, a class, a built-in or a bound function, and for any other value; so in the second line. For a function that is not strict the getter answers, and the setter does nothing. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run.

**What the transcription does.** The transcription and the profiles `test262` and `strict-spec` follow the text. With the profiles of the three engines the generated steps make the four functions (`corrections.txt`, `caller-on-the-prototype`), and CreateIntrinsics adds none; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** test262 asserts the text, in `built-ins/ThrowTypeError/unique-per-realm-function-proto.js`. The issues of tc39/ecma262 were not searched for this.
