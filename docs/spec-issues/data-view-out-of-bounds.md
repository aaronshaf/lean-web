# The length of a DataView whose buffer is gone

**Clause**: ES2026 §25.3.4.2 get DataView.prototype.byteLength and §25.3.4.3 get DataView.prototype.byteOffset, step 5 of both.

**What the text says.** A DataView is out of bounds when its buffer is detached or has become too short for it:

> 5. If IsViewOutOfBounds(_viewRecord_) is *true*, throw a *TypeError* exception.

**The problem.** The text is clear. The standard changed it after ES2026, to *+0*𝔽 as for a TypedArray, and test262 asks for that already.

**A program.**

```js
const buffer = new ArrayBuffer(8);
const view = new DataView(buffer, 2, 4);
buffer.transfer();
view.byteLength;
```

**What the transcription does.** The transcription and the profiles `v8`, `spidermonkey` and `javascriptcore` follow ES2026. With the profile `test262` the generated steps return *+0*𝔽 (`corrections.txt`, `data-view-out-of-bounds`), because that profile does what test262 asserts; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three throw a *TypeError*, for a buffer that is detached and for one that is too short, whether the view has a length of its own or follows its buffer: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for `0` in `built-ins/DataView/prototype/byteLength/detached-buffer.js`, `resizable-array-buffer-auto.js` and `resizable-array-buffer-fixed.js`, and in those of `byteOffset`.

**Known elsewhere.** Changed after ES2026 by [tc39/ecma262#3972](https://github.com/tc39/ecma262/pull/3972), “Normative: make DataView.prototype.{byteLength,byteOffset} not throw when backed by detached buffer”, merged on Oct 31 2026.
