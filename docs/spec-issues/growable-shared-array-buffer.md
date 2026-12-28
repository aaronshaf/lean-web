# The length of a growable SharedArrayBuffer

**Clause**: ES2026 §25.2.2.1 AllocateSharedArrayBuffer, step 9.c; §25.1.3.18 SetValueInBuffer.

**What the text says.** The length of a growable SharedArrayBuffer is kept in shared memory, so that every agent sees it grow. AllocateSharedArrayBuffer makes a block of eight bytes for it and writes the length there:

> b. Let _byteLengthBlock_ be ? CreateSharedByteDataBlock(8).
> c. Perform SetValueInBuffer(_byteLengthBlock_, 0, ~biguint64~, ℤ(_byteLength_), *true*, ~seq-cst~).

**The problem.** SetValueInBuffer takes a buffer, “an ArrayBuffer or a SharedArrayBuffer”, and _byteLengthBlock_ is a Shared Data Block. Its first step asks IsDetachedBuffer, which reads the [[ArrayBufferData]] of its argument, and a block has no such slot. The other places that read or write this length do it on the block, with GetRawBytesFromSharedBlock, NumericToRawBytes and events of shared memory.

**A program.**

```js
var buffer = new SharedArrayBuffer(1, { maxByteLength: 2 });
buffer.grow(2);
print(buffer.byteLength);
```

**What the transcription does.** The transcription has the step as it is. Run as written, the program stops there, like every other that makes a growable SharedArrayBuffer. The generated Lean passes a Record whose [[ArrayBufferData]] is the block (`corrections.txt`, `growable-shared-array-buffer`), so the eight bytes are written as those of a buffer are; [DIFFERENCES.md](../../DIFFERENCES.md) lists it. No program can see the difference to another way of writing them.

**What engines do.** All three print `2`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 has tests of such buffers in `built-ins/SharedArrayBuffer/`.

**Known elsewhere.** The pull request [tc39/ecma262#4023](https://github.com/tc39/ecma262/pull/4023), “Editorial: initialize shared byte-length data with a memory event”, writes the bytes with an event of shared memory. It was closed without being merged, and we found no other issue about the place on Dec 28 2026. The draft of Dec 23 2026 has the same step.
