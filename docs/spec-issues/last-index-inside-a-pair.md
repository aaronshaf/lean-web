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

**What the transcription does.** It has the steps as they are: this run stops at the assertion, and `/./gu` in its place gives the second half of the pair as the match, with the index 1.

**What engines do.** Node 26.15.1 (V8 14.6) goes back to the start of the pair first. It gives a match with the index 0 for both: the empty String, and the whole pair.

**Known elsewhere.** [tc39/ecma262#128](https://github.com/tc39/ecma262/issues/128) and [#2511](https://github.com/tc39/ecma262/issues/2511) ask what the text means here; both are open. ecma-formal's list has it as [GetMatchStringStartAfterEnd](https://drcarney66.github.io/ecma-formal/errata.html#GetMatchStringStartAfterEnd).
