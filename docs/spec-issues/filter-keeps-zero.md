# What `filter` keeps of BigInts that are gone, in JavaScriptCore

**Clause**: ES2026 §23.2.3.10 %TypedArray%.prototype.filter ( _callback_ [ , _thisArg_ ] ), steps 8.d.i and 11.a.

**What the text says.** An element that _callback_ chooses is kept as it was read, and stored at the end:

> i. Append _kValue_ to _kept_.

**The problem.** When _callback_ makes the array shorter, the elements that are gone are read as *undefined*, and storing that in an array of BigInts throws a *TypeError* ([elements-that-are-gone](elements-that-are-gone.md)). JavaScriptCore does something else.

**A program.**

```js
const buffer = new ArrayBuffer(16, { maxByteLength: 16 });
const array = new BigInt64Array(buffer);
array.filter(() => { buffer.resize(8); return true; });
```

**What engines do.** V8 and SpiderMonkey throw the *TypeError*, after the last call of _callback_. JavaScriptCore calls _callback_ with *undefined* too, and gives an array with `0n` in the place of each such element, also when the constructor of the array gives another one, with other elements or a greater length: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. For arrays of Numbers all three store *NaN*. test262 asks for the *TypeError* in `built-ins/TypedArray/prototype/filter/BigInt/callbackfn-shrink-kept-undefined.js`.

**What the transcription does.** The transcription and the other profiles follow the text, with the correction in [elements-that-are-gone](elements-that-are-gone.md). With the profile `javascriptcore` the generated steps keep *0*ℤ for such an element (`corrections.txt`, `filter-keeps-zero`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported upstream, as far as we found.
