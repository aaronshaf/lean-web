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

**What the transcription does.** The transcription has both steps as they are, and the semantics runs them: `f()` stops the run at the assertion, which is reported with its clause (spec 010 FR6). So every program with an async function that awaits stops there.

**What engines do.** They print `first`, then `value 2`: Node 26.15.1 (V8 14.6) was run. An assertion has no effect a program could see.

**Known elsewhere.** [tc39/ecma262#3435](https://github.com/tc39/ecma262/issues/3435) reports the mismatch and is open. The draft of the next edition words both steps differently and has the same mismatch (read on Dec 28 2026). ecma-formal's list has it as [AsyncBlockStartAwaitResult](https://drcarney66.github.io/ecma-formal/errata.html#AsyncBlockStartAwaitResult).
