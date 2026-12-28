# Splitting a String by the empty String

**Clause**: ES2026 §22.1.3.23 String.prototype.split ( _separator_, _limit_ ), step 11; §7.3.17 CreateArrayFromList ( _elements_ ).

**What the text says.** When the separator is the empty String:

> d. Let _codeUnits_ be a List consisting of the sequence of code units that are the elements of _head_.
> e. Return CreateArrayFromList(_codeUnits_).

**The problem.** CreateArrayFromList takes “a List of ECMAScript language values” and makes each of them the value of a property. A code unit is no language value: it is a 16-bit unsigned integer (§6.1.4), and not a String of length 1. The text has “the String value consisting of” a code unit in many other places, and not here.

**A program.**

```js
"abc".split("")
```

**What the transcription does.** It hands the code units on, as the text says. There is no value for the elements of the Array then, so a run can not go on from there.

**What engines do.** Every engine gives an Array of Strings, `["a", "b", "c"]`, with a String of one code unit for each element, also for the two halves of a surrogate pair.

**Known elsewhere.** The steps came with [tc39/ecma262#2144](https://github.com/tc39/ecma262/pull/2144). The draft of December 2026 still has them, and we found no report there. ecma-formal's list has it as [SplitCodeUnitStrings](https://drcarney66.github.io/ecma-formal/errata.html#SplitCodeUnitStrings).
