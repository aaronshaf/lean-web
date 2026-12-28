# `Promise.try` with a function that gives a promise

**Clause**: ES2026 §27.2.4.8 Promise.try ( _callback_, ..._args_ ), steps 3 to 7.

**What the text says.** The function makes a promise first, calls _callback_, and resolves or rejects the promise with what comes of it:

> 3. Let _promiseCapability_ be ? NewPromiseCapability(_C_).
> 4. Let _status_ be Completion(Call(_callback_, *undefined*, _args_)).

**The problem.** The text is clear. When _callback_ gives a promise, the one that `Promise.try` returns is another one and waits for it, which takes two more jobs. After ES2026 the standard calls _callback_ first and returns PromiseResolve(_C_, _value_), which is that promise itself when _C_ made it. test262 asks for that already.

**A program.**

```js
const promise = Promise.resolve();
Promise.try(() => promise) === promise;
```

**What the transcription does.** The transcription and the profile `v8` follow ES2026. With the profiles `spidermonkey`, `javascriptcore` and `test262` the generated steps are those of the later text (`corrections.txt`, `promise-try-without-a-wrap`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** SpiderMonkey and JavaScriptCore give `true`, and call _callback_ before the constructor of a subclass; V8 gives `false`, and calls the constructor first: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for the promise itself in `built-ins/Promise/try/avoids-wrap.js` and `avoids-wrap-for-subclass.js`.

**Known elsewhere.** Changed after ES2026 by [tc39/ecma262#3883](https://github.com/tc39/ecma262/pull/3883), “Normative: make Promise.try use PromiseResolve in non-error case”.
