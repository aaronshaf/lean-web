# A match of nothing between the halves of a surrogate pair, by engine

**Clause**: ES2026 §22.2.7.2 RegExpBuiltinExec ( _R_, _S_ ), steps 13.c and 13.d.ii; §22.2.2.7.1 CharacterSetMatcher, step 2.h; §22.2.6.14 RegExp.prototype [ %Symbol.split% ] ( _string_, _limit_ ), steps 5 and 19.c.i.

**What the text says.** With the flag `u` or `v`, a String is matched as a list of characters, and a surrogate pair is one of them:

> a. Let _input_ be StringToCodePoints(_S_).

So a match begins at a character, and there is no place inside of one.

**The problem.** The text is clear here. Two of the engines do something else.

**A program.**

```js
"\u{1F600}".replace(/(?!^)/gu, "-");
```

**What engines do.** V8 and JavaScriptCore try a pattern at every place between two code units. Between the two halves of a pair there is no character on either side for them, so whatever needs one does not match there, and a pattern or a lookaround that matches nothing can: they give `"\uD83D-\uDE00-"`, and SpiderMonkey `"\uD83D\uDE00-"`, as the text says. JavaScriptCore begins there too when *"lastIndex"* is such a place, where the others take the whole pair ([last-index-inside-a-pair](last-index-inside-a-pair.md), [pair-around-last-index](pair-around-last-index.md)).

`split` uses a RegExp with the flag `y`, and so asks only at characters. These two engines have a faster way, in which it finds such places too. Both take it only as long as the RegExp has no property of its own and no other prototype, and the constructor, `exec` and the getters behind `flags` are as they were made. Each looks at more than that, and not at the same: [split-in-v8](split-in-v8.md), [split-in-javascriptcore](split-in-javascriptcore.md).

Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with 156 patterns, 11 sets of flags and 20 Strings, from every *"lastIndex"* of each.

**What the transcription does.** The transcription and the profiles `spidermonkey` and `test262` follow the text. With the profiles `v8` and `javascriptcore`, the generated steps try each such place with the code units of _S_ as the input, where CharacterSetMatcher finds no character (`corrections.txt`, `empty-match-inside-a-pair`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What is left.** The engines also leave their faster way for what was done before, although every object is again as it was: when somebody has written the same value, has given a property the attributes that it had, has taken something away and put it back, or has made an object that inherits from the RegExp. V8 leaves it for an element with a large index, which it keeps in another way than one with a small index. The profiles do none of this: `tests/profiles/split-after-a-touch.js`.

**Known elsewhere.** For ECMA-262, nothing beyond what [last-index-inside-a-pair](last-index-inside-a-pair.md) names. test262 has no test for it yet: [tc39/test262#5243](https://github.com/tc39/test262/pull/5243), “Add tests for fullUnicode RegExp search skipping the middle of a surrogate pair”, open since Dec 20 2026, has tests for matches of nothing that only a place between the halves allows, and asserts what the text says. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
