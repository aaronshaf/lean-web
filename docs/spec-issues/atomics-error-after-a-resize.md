# The error of Atomics for an element that is gone, by engine

**Clause**: ES2026 §25.4.3.4 RevalidateAtomicAccess ( _typedArray_, _byteIndexInBuffer_ ), steps 3 and 5.

**What the text says.** The functions of Atomics look at the buffer again after they have converted their arguments, because that can run code which makes it shorter. An array that is out of bounds as a whole is a *TypeError*, and an element that is gone from an array that follows the length of its buffer is a *RangeError*:

> 3. If IsTypedArrayOutOfBounds(_taRecord_) is *true*, throw a *TypeError* exception.
> 5. If _byteIndexInBuffer_ ≥ _taRecord_.[[CachedBufferByteLength]], throw a *RangeError* exception.

**The problem.** The text is clear here. Two of the engines do something else.

**A program.**

```js
const buffer = new ArrayBuffer(16, { maxByteLength: 16 });
const array = new Int32Array(buffer);
Atomics.add(array, 3, { valueOf() { buffer.resize(4); return 1; } });
```

**What engines do.** V8 and JavaScriptCore throw a *TypeError*, SpiderMonkey a *RangeError*: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with `add`, `and`, `compareExchange`, `exchange`, `load`, `or`, `store`, `sub` and `xor`, and for buffers of 0, 2, 4, 12 and 14 bytes. For an array of a fixed length all three throw a *TypeError*, as the text says. test262 asks for the *RangeError* in the tests called `revalidate-range.js`.

**What the transcription does.** The transcription and the profiles `spidermonkey` and `test262` follow the text, with the correction of step 5 in [atomics-after-a-resize](atomics-after-a-resize.md). With the profiles `v8` and `javascriptcore` the generated steps throw a *TypeError* (`corrections.txt`, `atomics-error-after-a-resize`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The discussion of [tc39/ecma262#3926](https://github.com/tc39/ecma262/pull/3926) names the *TypeError* of V8 and JavaScriptCore as something these engines have to change.
