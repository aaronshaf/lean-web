# A match from inside of a surrogate pair in V8

**Clause**: ES2026 §22.2.7.2 RegExpBuiltinExec ( _R_, _S_ ), steps 13.b to 13.d.

**What the text says.** A match from a *"lastIndex"* between the two halves of a pair begins at the first half, or at a character after it ([last-index-inside-a-pair](last-index-inside-a-pair.md)).

**The problem.** V8 also tries between the halves ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)), so here it has two places to begin with.

**A program.**

```js
const r = /(?!^)/gu;
r.lastIndex = 1;
r.exec("\u{1F600}").index;
```

**What engines do.** V8 tries from the first half, then from between the halves, and then goes on: it gives 1 here, and 0 for `/(?:)/gu`. With the flag `y` it tries these two places only. SpiderMonkey tries from the first half and then from the next character, and gives 2. JavaScriptCore never goes back to the first half: it gives 1 for both. Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with the programs of [empty-match-inside-a-pair](empty-match-inside-a-pair.md).

**What the transcription does.** With the profile `v8`, the generated steps try the whole pair before the loop (`corrections.txt`, `pair-around-last-index`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. The other profiles have only the loop.

**Known elsewhere.** Nothing about V8's order of these two places. [tc39/test262#5206](https://github.com/tc39/test262/pull/5206), merged in December 2026, tests that the whole pair is matched from there. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
