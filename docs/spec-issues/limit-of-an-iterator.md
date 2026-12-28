# A limit of `take` and `drop` that is too large

**Clause**: ES2026 §27.1.3.3.11 Iterator.prototype.take ( _limit_ ) and §27.1.3.3.2 Iterator.prototype.drop ( _limit_ ), step 7 of both.

**What the text says.** The limit is converted to a Number, and one that is *NaN*, or whose integer part is negative, is a *RangeError*. Any other becomes an integer or +∞, and the iterator counts down from it:

> 7. Let _integerLimit_ be ! ToIntegerOrInfinity(_numLimit_).

**The problem.** The text is clear, and asks for counting beyond 2<sup>53</sup> exactly, which no engine does with a Number. After ES2026 the standard makes a limit that is finite and larger than 2<sup>53</sup> - 1 a *RangeError*, and test262 asks for that already.

**A program.**

```js
[].values().take(2 ** 53);
```

**What the transcription does.** The transcription and the profile `v8` follow ES2026. With the profiles `spidermonkey`, `javascriptcore` and `test262` the generated steps have the test of the later text in front of step 7 (`corrections.txt`, `limit-of-an-iterator`): the iterator is closed and a *RangeError* thrown. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** SpiderMonkey and JavaScriptCore throw a *RangeError* for `2 ** 53`, `2 ** 60` and `1e300`, close the iterator and do not read its `next`, and accept `2 ** 53 - 1` and `Infinity`. V8 accepts all of them: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for the *RangeError* in `built-ins/Iterator/prototype/take/limit-rangeerror.js`, `argument-effect-order.js` and `argument-validation-failure-closes-underlying.js`, and in those of `drop`.

**Known elsewhere.** Changed after ES2026 by [tc39/ecma262#3776](https://github.com/tc39/ecma262/pull/3776), “Normative: use Numbers instead of reals as counters in Iterator builtins”.
