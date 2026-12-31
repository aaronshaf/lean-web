# A source for `compileStreaming` that is no `Response`

**Clause**: WebAssembly Web API (Candidate Recommendation Draft of December 11 2026) §2 Streaming Module Compilation and Instantiation, “compile a potential WebAssembly response”, step 2; Web IDL §3.2.24.1, “react”.

**What the text says.** `compileStreaming` takes a `Promise<Response>`, and Web IDL makes a promise of any value that is none. The steps are

> 1. Let _returnValue_ be a new promise.
> 2. React to _source_:
>    - If _source_ was fulfilled with value _unwrappedSource_:
>      1. Let _response_ be _unwrappedSource_'s response. […]
>    - If _source_ was rejected with reason _reason_:
>      1. Reject _returnValue_ with _reason_.
> 3. Return _returnValue_.

**The problem.** A promise that is fulfilled with something else than a `Response` has its value converted when the reaction runs, by Web IDL, and that throws a `TypeError`. It is thrown inside of the reaction, where it rejects a promise that nobody has. _returnValue_ stays pending, so a program that waits for `compileStreaming(undefined)` waits for ever.

**A program**, in a page:

```js
WebAssembly.compileStreaming(undefined).catch((e) => console.log(e.name));
WebAssembly.compileStreaming(Promise.resolve(1)).catch((e) => console.log(e.name));
```

By the text this logs nothing.

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 reject the promise with a `TypeError`, for `compileStreaming` and `instantiateStreaming`, with `undefined`, an object and a promise of a number. They were run on Dec 31 2026. The suite asks for the same (`wasm/webapi/invalid-args.any.js`).

**What the transcription does.** Where the conversion throws, _returnValue_ is rejected with what it threw, and the steps end (`spec-data/wasm-web-api/20261211/corrections.txt`, `wasm-web-source-without-a-response`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
