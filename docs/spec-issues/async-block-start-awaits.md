# AsyncBlockStart's assertion is false after an await

**Clause**: ES2026 §27.7.5.2 AsyncBlockStart, step 7, and §27.7.5.3 Await, step 10.

**What the text says.** AsyncBlockStart starts the body of an async function and looks at what it gets back when the body first stops running:

> 5. Resume the suspended evaluation of _asyncContext_. Let _result_ be the value returned by the resumed computation.
> 7. Assert: _result_ is a normal completion with a value of ~unused~. The possible sources of this value are Await or, if the async function doesn't await anything, step 2.i above.

Await gives control back to the caller of the async function with another value:

> 10. Resume _callerContext_ passing ~empty~. If _asyncContext_ is ever resumed again, let _completion_ be the Completion Record with which it is resumed.

**The problem.** What reaches step 7 from Await is the value `empty`, which is neither a Completion Record nor `unused`, so the assertion is false for every async function that awaits something before it returns. Neither value is used for anything.

**A program.**

```js
async function f() { await 1; return 2; }
f().then((v) => print("value", v));
print("first");
```

**What the transcription does.** The transcription has both steps as they are. Run as written, `f()` stops the run at the assertion (spec 010 FR6), and so does every program with an async function that awaits. The generated Lean accepts `empty` in step 7 too (`corrections.txt`, `async-block-start-awaits`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three print `first`, then `value 2`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. An assertion has no effect a program could see.

**Known elsewhere.** Reported upstream: [tc39/ecma262#3435](https://github.com/tc39/ecma262/issues/3435), open; the open pull request [#2962](https://github.com/tc39/ecma262/pull/2962) rewrites these steps. The draft of Dec 23 2026 has other words and the same mismatch: Await gives `empty` through RunCallerContext, and AsyncBlockStart asserts `unused`. ecma-formal's list has it as [AsyncBlockStartAwaitResult](https://drcarney66.github.io/ecma-formal/errata.html#AsyncBlockStartAwaitResult).
