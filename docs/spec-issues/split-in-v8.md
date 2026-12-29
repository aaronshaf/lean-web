# When `split` finds matches inside of a surrogate pair in V8

**Clause**: ES2026 §22.2.6.14 RegExp.prototype [ %Symbol.split% ] ( _string_, _limit_ ), step 13.

**What the text says.** `split` asks a RegExp that it makes, with the constructor and the flags that it has been given, and nothing else about the objects matters. The *"lastIndex"* of the RegExp is nothing that it asks for, and _limit_ is only a limit.

**The problem.** V8 has two ways to do `split`, and one of them finds matches between the halves of a pair ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)). Which one it takes depends on what the objects are.

**A program.**

```js
"\u{1F600}".split(/(?!^)/u, 2 ** 31 - 1);
"\u{1F600}".split(/(?!^)/u, 2 ** 31);
RegExp.prototype.mine = 1;
"\u{1F600}".split(/(?!^)/u);
```

**What engines do.** The first `split` gives two parts in V8, and the others one part. It takes the way that finds more while all of this holds:

- _limit_ and *"lastIndex"* are integers from 0 to 2<sup>31</sup> - 1, not *-0*, and *"lastIndex"* can be written. _limit_ can also be *undefined*.
- `RegExp.prototype` has the properties that it was made with and no other, each a method or a getter with its attributes, can get more, and inherits from `Object.prototype`. The getters, `exec` and the constructor are still the same; the other methods can be other functions.
- `RegExp[Symbol.species]` is as it was. It can only be not configurable when `RegExp` can get no more properties.
- The RegExp itself has no property but *"lastIndex"* and elements such as `0`, which can stand in `RegExp.prototype` too.

JavaScriptCore has other conditions ([split-in-javascriptcore](split-in-javascriptcore.md)), and SpiderMonkey gives one part for all three. Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run: 22 values for the limit and as many for *"lastIndex"*, and 591 changes of the objects, each in a process of its own.

**What the transcription does.** With the profile `v8`, the generated steps ask for this too (`corrections.txt`, `split-in-v8`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What is left.** V8 also leaves its faster way for what no object shows afterwards ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)).

**Known elsewhere.** Not reported, as far as we found. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
