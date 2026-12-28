# What a built-in async function resolves with

**Clause**: ES2026 §10.3.3 BuiltinCallOrConstruct, step 10.b; §27.7.5.2 AsyncBlockStart, steps 2.f and 2.g; §23.1.2.2 Array.fromAsync.

**What the text says.** A built-in async function runs in an Abstract Closure, which gives what the function's steps give:

> 10.b. Let _resultsClosure_ be a new Abstract Closure with no parameters […] and performs the following steps when called:
>    i. Let _result_ be the Completion Record that is the result of evaluating _F_ in a manner that conforms to the specification of _F_. […]
>    iii. Return Completion(_result_).

The steps of Array.fromAsync end with “Return _A_”, which is a normal completion (§5.2.4.4). AsyncBlockStart gets it and resolves the promise:

> f. If _result_ is a normal completion, then
>    i. Perform ! Call(_promiseCapability_.[[Resolve]], *undefined*, « *undefined* »).
> g. Else if _result_ is a return completion, then
>    i. Perform ! Call(_promiseCapability_.[[Resolve]], *undefined*, « _result_.[[Value]] »).

**The problem.** A normal completion there means that the code of an async function ran to its end without a `return`. The steps of a built-in function have no other way to return, so the promise of every built-in async function is resolved with *undefined*. Array.fromAsync is the only one in ES2026.

**A program.**

```js
Array.fromAsync([1, 2]).then((v) => print(JSON.stringify(v)));
```

By the text this prints `undefined`.

**What the transcription does.** The transcription has the steps as they are. In the generated Lean, the closure makes a return completion of a normal one, as the text after ES2026 does (`corrections.txt`, `built-in-async-functions`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three print `[1,2]`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for the array in most of the tests in `built-ins/Array/fromAsync`.

**Known elsewhere.** Fixed after ES2026 by [tc39/ecma262#4074](https://github.com/tc39/ecma262/pull/4074), “Normative: Fix async built-in functions resolving to undefined”, merged on Nov 24 2026. It adds “If _result_ is a normal completion, return ReturnCompletion(_result_.[[Value]])” before step iii.
