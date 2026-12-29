# A `lastIndex` between the two halves of a surrogate pair

**Clause**: ES2026 §22.2.7.2 RegExpBuiltinExec ( _R_, _S_ ), step 13.b and the steps after the loop; §22.2.7.6 GetMatchString ( _S_, _match_ ), step 1.

**What the text says.** With the flag `u` or `v`, the pattern is matched against the code points of the String, and *"lastIndex"* counts code units:

> b. Let _inputIndex_ be the index into _input_ of the character that was obtained from element _lastIndex_ of _S_.

When that element is the second half of a surrogate pair, the character is the code point of the pair, so the match is tried from the first half. _lastIndex_ stays where it is, and it becomes the [[StartIndex]] of the Match Record. The [[EndIndex]] is counted from the code points.

**The problem.** The match then starts one code unit before the place that its Record names. An empty match even ends before it starts, and “Assert: _match_.[[StartIndex]] ≤ _match_.[[EndIndex]] ≤ the length of _S_” is false.

**A program.**

```js
const r = /(?:)/gu;
r.lastIndex = 1;
r.exec("\u{1F600}");
```

As ES2026 writes the steps, this run stops at the assertion, and `/./gu` in its place gives the second half of the pair as the match, with the index 1.

**What the transcription does.** The transcription has the steps as they are. In the generated steps, _lastIndex_ is set to GetStringIndex(_S_, _inputIndex_) once a match is found, as in the text after ES2026 (`corrections.txt`, `last-index-inside-a-pair`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. Every profile has the step, but with `javascriptcore` no match gets there from such a place.

**What engines do.** V8 and SpiderMonkey go back to the start of the pair: they give a match with the index 0 for both, the empty String and the whole pair, and test262 asks for that in `built-ins/RegExp/prototype/exec/u-lastindex-mid-surrogate.js` and three more files. JavaScriptCore begins at the second half, which is no character for it: it gives the empty String with the index 1 and finds the next character with `/./gu`. With `y` it finds none. Its profile does the same, for its own reason: it tries the place between the halves itself ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)). V8 does that too, after the whole pair ([pair-around-last-index](pair-around-last-index.md)). Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with 19 patterns, 17 sets of flags and every *"lastIndex"* of four Strings.

**Known elsewhere.** Fixed after ES2026 by [tc39/ecma262#4111](https://github.com/tc39/ecma262/pull/4111), “Normative: in `fullUnicode` mode, if `lastIndex` falls mid-surrogate, grab the pair”, merged on Dec 17 2026: once a match is found, _lastIndex_ is set to GetStringIndex(_S_, _inputIndex_), which is what V8 and SpiderMonkey do. [#128](https://github.com/tc39/ecma262/issues/128) had reported it, and [#2511](https://github.com/tc39/ecma262/issues/2511), about the same place, is still open. test262 has the tests since [tc39/test262#5206](https://github.com/tc39/test262/pull/5206). ecma-formal's list has it as [GetMatchStringStartAfterEnd](https://drcarney66.github.io/ecma-formal/errata.html#GetMatchStringStartAfterEnd).
