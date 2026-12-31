# WebAssembly that waits for a promise

**Clause**: WebAssembly's proposal for JavaScript Promise Integration at its commit of Jun 23 2026 ([`5b247b10`](https://github.com/WebAssembly/js-promise-integration/tree/5b247b1026d2f438eefe51914a79f4218cbda9f9)), `document/js-api/index.bs`, and its overview and implementation guide, which are cited by section and place.

**The problem.** Some steps cannot do what they are for:

- **The promise.** “Let _promise_ be a new PromiseCapabilityRecord” makes a Record that nothing fills, and “Return _promise_” gives this Record to the program, which wants the promise in it.
- **An exception that leaves WebAssembly.** “Reject _promise_ with _result_” rejects with the core's exception, and not with the value that JavaScript has for it.
- **What a rejected promise throws.** Behind `Await`, and where `PromiseResolve` throws, the steps coerce “_ret_.[[Value]]”: what the function *returned*, the promise itself. What it was rejected with is in _awaitResult_.
- **What a fulfilled one gives.** “coerce a JavaScript return on _resultTypes_ and _awaitResult_” takes the Completion Record for the value. “create a host function”, which the proposal writes anew, has a _ret_ there that no step defines.
- **“Let _type_, _payload_ and _opaqueData_ be the result of coercing the JavaScript exception”.** Since release 3.0 an exception has an address, and the tag of what JavaScript throws has one parameter. By these steps the payload is empty.
- **Types that JavaScript has no value for.** “coerce WebAssembly arguments” refuses `v128`, and only among the parameters. A `v128` or an `exnref` among the results, and an exception among the parameters, end at an assertion.
- **The object of the constructor.** “Let _susp_ be the result of OrdinaryObjectCreate(_suspendingProto_, …)” makes a second object beside the one that Web IDL has made for the constructor (§3.7.1), and Web IDL returns its own.

The proposal is also made on an older state of the interface: `BufferSource` and `unsigned long` where the published text has buffers that can be shared and lengths of 64 bits, and older steps for memories, tables, globals, tags, exceptions and values.

The overview and the guide say other things than the document:

- Without `promising` a call traps (Core concepts, 16; the suspending function, 53 and 61). In the document it throws a `SuspendError`, which WebAssembly can catch.
- Only a promise is waited for (Core concepts, 3; the suspending function, 57 and 75; the guide, Suspending when Promised something, 4). The document waits for whatever the function returns.
- What comes back is converted to `externref` (the suspending function, 71). In the document it is converted to the types of the results.
- What `Suspending` gives is called a *marked* function (Core concepts, 9), and a *wrapped* one in the first example (19), which is the word for what it was given (Core concepts, 10).
- The application of the first example waits again while the text of the response is read (20 and 21). It waits once, for the one promise that the function returned.
- The module of that example (2) has a global without a value and a `global.set` without an index, so it is no text of a module.

**A program.** `f` calls an import that is `new WebAssembly.Suspending(() => Promise.reject('no'))`, and nothing catches. By the steps as written `WebAssembly.promising(f)()` is a Record, whose promise would be rejected with an address of the core that stands for the rejected promise.

**What engines do.** Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 have it without a flag. They were run on Dec 31 2026 and agree:

- The promise is fulfilled with the result: undefined for none, an array for several. It is rejected with *no* above, with a `RuntimeError` after a trap, and with the `Exception` object of an exception that WebAssembly threw.
- `try_table` with `WebAssembly.JSTag` catches *no*, what the function threw, and what the conversion of the value threw.
- A value that is no promise is waited for too: such a call takes one turn of the job queue more than one without an import.
- A call without `promising` is a `SuspendError`, also in a start function, and `catch_all` catches it.
- Two calls can wait at a time, and end in any order.

What one or two of them do otherwise is in [disagreements.md](../disagreements.md#webassembly-javascript-interface).

**What the transcription does** (`promise-integration.notation` and `corrections.txt` of `wasm-js-api`, `wasm-js-promise-integration`). The document's steps, with a promise from NewPromiseCapability that is given back, with the value that _awaitResult_ has, and with exceptions that have an address. `v128` and `exnref` are a `TypeError` before the call, as for every other function of the host. The constructor sets the slot of Web IDL's object. All else that the proposal writes anew is as the published text has it.

**Known elsewhere.** Not searched yet.
