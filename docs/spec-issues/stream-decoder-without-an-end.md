# A stream's decoder waits for ever at the end of its first chunk

**Section**: Encoding Standard (Review Draft of December 2026), §7.5, set up a text decoder stream, step 6, with “decode and enqueue a chunk” and “flush and enqueue”.

**What the text says.** Step 6: “Set _stream_'s I/O queue to a new I/O queue.” The steps for a chunk read the queue until they get end-of-queue: “If _item_ is end-of-queue: … Return.”

**The problem.** A new I/O queue is empty, and nothing in the text ever pushes end-of-queue to this one. So the last read of the first chunk is of an empty queue, and “To read an item from _ioQueue_: If _ioQueue_ is empty, then wait until its size is at least 1.” (§3) waits for ever. The queue of a `TextDecoder` is set to “the I/O queue of bytes « end-of-queue »” instead (§7.2, the `decode()` method, step 1), and a push puts an item in front of that end.

**A program.**

```js
const stream = new TextDecoderStream();
const writer = stream.writable.getWriter();
const reader = stream.readable.getReader();
writer.write(new Uint8Array([0x61, 0xC3]));
console.log((await reader.read()).value);
writer.write(new Uint8Array([0xA9, 0x62]));
console.log((await reader.read()).value);
writer.close();
console.log((await reader.read()).done);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `a`, `éb` and `true`. They were run on Dec 30 2026.

**What the transcription does.** The queue begins as « end-of-queue », like that of a `TextDecoder` (`spec-data/encoding/2026-12/corrections.txt`, `stream-decoder-without-an-end`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
