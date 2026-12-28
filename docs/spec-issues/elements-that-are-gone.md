# `with` and `filter` of an array of BigInts that becomes shorter

**Clause**: ES2026 §23.2.3.36 %TypedArray%.prototype.with ( _index_, _value_ ), step 12.d, and §23.2.3.10 %TypedArray%.prototype.filter ( _callback_ [ , _thisArg_ ] ), step 11.a.

**What the text says.** Both methods take the length of the array first and then run code of the program: `with` when it converts its arguments, and `filter` when it calls _callback_. They store as many elements as there were at the start, or as many as _callback_ chose:

> c. Else, let _fromValue_ be ! Get(_O_, _Pk_).
> d. Perform ! Set(_A_, _Pk_, _fromValue_, *true*).

**The problem.** When that code makes the array shorter, Get gives *undefined* for an element that is gone. Set converts what it stores: *undefined* becomes *NaN* in an array of Numbers, and in an array of BigInts ToBigInt throws a *TypeError*. The `!` in front of Set says that this can not happen.

**A program.**

```js
const buffer = new ArrayBuffer(16, { maxByteLength: 16 });
const array = new BigInt64Array(buffer);
array.with({ valueOf() { buffer.resize(8); return 0; } }, 7n);
```

**What the transcription does.** The transcription has the steps as they are. Read as written, the run stops at the assertion that `!` stands for. The generated steps have `?` there, as the text after ES2026 does (`corrections.txt`, `elements-that-are-gone`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. The other `! Set` steps of these methods get a value that the array has, or one that was converted before.

**What engines do.** For `with`, all three throw the *TypeError*, for an index and for a value that makes the array shorter. For `filter`, V8 and SpiderMonkey throw it after the last call of _callback_, and JavaScriptCore stores 0 ([filter-keeps-zero](filter-keeps-zero.md)): Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for the *TypeError* in `built-ins/TypedArray/prototype/with/BigInt/index-coercion-shrinks.js`, `value-coercion-shrinks.js`, and `built-ins/TypedArray/prototype/filter/BigInt/callbackfn-shrink-kept-undefined.js`.

**Known elsewhere.** Reported as [tc39/ecma262#3978](https://github.com/tc39/ecma262/issues/3978) and fixed after ES2026, for both methods, by [#3979](https://github.com/tc39/ecma262/pull/3979), “Editorial: fix incorrect assertion in TA.prototype.{filter,with}”, merged on Oct 16 2026.
