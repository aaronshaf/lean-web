# Splitting a String by the empty String

**Clause**: ES2026 §22.1.3.23 String.prototype.split ( _separator_, _limit_ ), step 10; §7.3.17 CreateArrayFromList ( _elements_ ).

**What the text says.** When the separator is the empty String:

> d. Let _codeUnits_ be a List consisting of the sequence of code units that are the elements of _head_.
> e. Return CreateArrayFromList(_codeUnits_).

**The problem.** CreateArrayFromList takes “a List of ECMAScript language values” and makes each of them the value of a property. A code unit is no language value: it is a 16-bit unsigned integer (§6.1.4), and not a String of length 1. The text has “the String value consisting of” a code unit in many other places, and not here.

**A program.**

```js
"abc".split("")
```

**What the transcription does.** The transcription has the steps as they are. Run as written, there is no value for the elements of the Array, so a run can not go on from there. In the generated Lean, the List has a String of one code unit for each of them (`corrections.txt`, `split-by-nothing`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three give an Array of Strings, `["a", "b", "c"]`, with a String of one code unit for each element, also for the two halves of a surrogate pair: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for it in `built-ins/String/prototype/split/separator-empty-string-instance-is-string.js` and other tests.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The steps came with [tc39/ecma262#2144](https://github.com/tc39/ecma262/pull/2144) in 2021, and the draft of Dec 23 2026 still has them. ecma-formal's list has it as [SplitCodeUnitStrings](https://drcarney66.github.io/ecma-formal/errata.html#SplitCodeUnitStrings).
