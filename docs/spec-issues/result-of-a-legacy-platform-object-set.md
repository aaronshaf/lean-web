# `[[Set]]` of a legacy platform object returns nothing

**Clause**: Web IDL (Review Draft of September 2026) §3.9.2 [[Set]], step 3.

**What the text says.** The internal method ends with

> 3. Perform ? OrdinarySetWithOwnDescriptor(_O_, _P_, _V_, _Receiver_, _ownDesc_).

and has no step that returns.

**The problem.** An internal method [[Set]] returns a Boolean (ECMA-262 §10.1), and what calls it uses the answer: `Reflect.set` returns it, and an assignment in strict mode code throws a *TypeError* when it is *false*. The steps before this one return *true*. Read as written, any other assignment to such an object has no result at all.

**A program.** On a page with one `p` element, whose ID is `out`:

```js
const list = document.getElementsByTagName("p");
console.log(Reflect.set(list, "x", 1), Reflect.set(list, "out", 1), Reflect.set(list, "0", 1));
```

**What engines do.** Each returns a Boolean. Firefox 162.0.1 and WebKit 27.2 log `true false false`, which is what OrdinarySetWithOwnDescriptor returns there: `out` and `0` are properties that can not be written. Chromium 159.0.8154.112 logs `true true true`, and leaves the collection as it is. In strict mode code an assignment to `out` or to `0` throws a *TypeError* in all three. They were run on Dec 29 2026.

**What the transcription does.** The generated step returns the result, `return ? OrdinarySetWithOwnDescriptor(O, P, V, Receiver, ownDesc)` (`spec-data/webidl/2026-09/corrections.txt`, `result-of-a-legacy-platform-object-set`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text of the standard has the same step (read on Dec 29 2026). We found no issue about it; [whatwg/webidl#630](https://github.com/whatwg/webidl/issues/630) is about another part of the same algorithm.
