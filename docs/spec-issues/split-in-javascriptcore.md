# When `split` finds matches inside of a surrogate pair in JavaScriptCore

**Clause**: ES2026 §22.2.6.14 RegExp.prototype [ %Symbol.split% ] ( _string_, _limit_ ), step 11.

**What the text says.** `split` asks a RegExp that it makes, with the constructor and the flags that it has been given, and nothing else about the objects matters.

**The problem.** JavaScriptCore has two ways to do `split`, and one of them finds matches between the halves of a pair ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)). Which one it takes depends on what the objects are.

**A program.**

```js
"\u{1F600}".split(/(?!^)/u);
RegExp.prototype[Symbol.match] = null;
"\u{1F600}".split(/(?!^)/u);
```

**What engines do.** The first `split` gives two parts in JavaScriptCore, and the second one part. It takes the way that finds more while all of this holds:

- In `RegExp.prototype` the constructor, `exec`, the getters behind `flags` and the five methods that are named by a symbol are the same, with the same attributes. The other methods and `source` can be anything, and there can be more properties.
- `RegExp[Symbol.species]` is as it was.
- Strings inherit no `Symbol.split`: neither `String.prototype` nor `Object.prototype` has one, and one inherits from the other. And `String.prototype` still has 45 of its methods, whatever they are now ([the program](../../tests/profiles/split-without-a-method.js) says which it does not ask for).
- The RegExp itself has no property but *"lastIndex"*.

V8 has other conditions ([split-in-v8](split-in-v8.md)), and SpiderMonkey gives one part for both. Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with 591 changes of the objects, each in a process of its own.

**What the transcription does.** With the profile `javascriptcore`, the generated steps ask for this too (`corrections.txt`, `split-in-javascriptcore`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What is left.** JavaScriptCore also leaves its faster way for what no object shows afterwards ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)), and once `String.prototype` or `Object.prototype` has got more than about 115 properties. The profile does neither.

**Known elsewhere.** Not reported, as far as we found. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
