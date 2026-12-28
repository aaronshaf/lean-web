# An element that is only partly in its buffer, in Atomics

**Clause**: ES2026 §25.4.3.4 RevalidateAtomicAccess ( _typedArray_, _byteIndexInBuffer_ ), step 5.

**What the text says.** The functions of Atomics find the place of an element first and then convert their other arguments, which can run code of the program. Before they use the element they look at the buffer again:

> 5. If _byteIndexInBuffer_ ≥ _taRecord_.[[CachedBufferByteLength]], throw a *RangeError* exception.

**The problem.** The step asks for the first byte of the element only. When that code makes the buffer shorter, the element can start in the buffer and end behind it. The access then reaches an assertion that is false, “There are sufficient bytes in _arrayBuffer_ starting at _byteIndex_ to represent a value of _type_” (step 2 of GetValueFromBuffer, SetValueInBuffer and GetModifySetValueInBuffer), or takes bytes that are not there, in `Atomics.compareExchange`.

**A program.**

```js
const buffer = new ArrayBuffer(16, { maxByteLength: 16 });
const array = new Int32Array(buffer);
Atomics.add(array, 3, { valueOf() { buffer.resize(14); return 1; } });
```

The element has the bytes 12 to 15, and the buffer has 14.

**What the transcription does.** The transcription has the step as it is. The generated step adds the size of an element to the index and compares with >, so an element has to be in the buffer as a whole (`corrections.txt`, `atomics-after-a-resize`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. For an element that starts behind the end nothing changes.

**What engines do.** All three throw for each of the eight functions that change an element and for `Atomics.load`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. They differ in what they throw, as they do for an element that starts behind the end, where the text says *RangeError*: SpiderMonkey throws a *RangeError*, V8 and JavaScriptCore a *TypeError*. The profiles `v8` and `javascriptcore` do so too ([atomics-error-after-a-resize](atomics-error-after-a-resize.md)). test262 asks for a *RangeError* in `built-ins/Atomics/add/revalidate-range.js` and the tests of that name for the other functions.

**Known elsewhere.** Reported as [tc39/ecma262#3924](https://github.com/tc39/ecma262/issues/3924) and fixed after ES2026 by [#3926](https://github.com/tc39/ecma262/pull/3926), “Normative: Update RevalidateAtomicAccess to account for all bytes of a TypedArray element”, merged on Oct 9 2026.
