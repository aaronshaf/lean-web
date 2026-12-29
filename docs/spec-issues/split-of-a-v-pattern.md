# `split` with the flag `v` in V8

**Clause**: ES2026 §22.2.6.14 RegExp.prototype [ %Symbol.split% ] ( _string_, _limit_ ), step 6.

**What the text says.** `split` goes on by a whole character when the RegExp has one of the two flags:

> 6. If _flags_ contains *"u"* or _flags_ contains *"v"*, let _unicodeMatching_ be *true*.

**The problem.** The text is clear here. V8 only looks for *"u"*.

**A program.**

```js
class Seen extends RegExp {
  exec(string) { console.log(this.lastIndex); return super.exec(string); }
}
"\u{1F600}x".split(new Seen("y", "v"));
```

**What engines do.** V8 asks at 0, 1 and 2, and with the flag `u` at 0 and 2, as SpiderMonkey and JavaScriptCore do with either flag. When a pattern can match between the halves ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)), V8 cuts the pair in two. Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with nine patterns, six sets of flags and 29 ways to call `split`, each program alone.

**What the transcription does.** With the profile `v8`, the generated steps look for *"u"* alone (`corrections.txt`, `split-of-a-v-pattern`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. The other profiles follow the text.

**Known elsewhere.** Not reported, as far as we found. [tc39/ecma262#2740](https://github.com/tc39/ecma262/issues/2740), about another step of the same loop, is open since 2022. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
