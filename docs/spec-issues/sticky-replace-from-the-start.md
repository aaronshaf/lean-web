# `replace` with the flag `y` in JavaScriptCore

**Clause**: ES2026 §22.1.3.19 String.prototype.replace ( _searchValue_, _replaceValue_ ), step 3.b.i; §22.2.6.11 RegExp.prototype [ %Symbol.replace% ].

**What the text says.** `replace` calls RegExpExec, and with the flag `y` the match has to begin at *"lastIndex"*, which is then set to its end, or to 0 when there is no match.

**The problem.** The text is clear here. JavaScriptCore does something else.

**A program.**

```js
const r = /b/y;
r.lastIndex = 1;
"abc".replace(r, "-");
```

**What engines do.** V8 and SpiderMonkey give `"a-c"`, and *"lastIndex"* is 2 then. JavaScriptCore gives `"abc"` and leaves *"lastIndex"* at 1: with `y` and without `g`, `replace` looks for a match at the start of the String, whatever *"lastIndex"* is, and does not change it. It does as the text says when *"lastIndex"* is no Number, for `RegExp.prototype[Symbol.replace]` called directly, and when the RegExp or what it inherits is not as it was made. What it looks at is what its `split` looks at ([split-in-javascriptcore](split-in-javascriptcore.md)), but neither the constructor nor its species, and Strings must inherit no `Symbol.replace`, where that asks for `Symbol.split`.

Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with eight patterns, six sets of flags, seven values of *"lastIndex"* and eleven ways to match, and with 591 changes of the objects, each in a process of its own.

**What the transcription does.** With the profile `javascriptcore`, `replace` asks another RegExp with the same pattern and flags (`corrections.txt`, `sticky-replace-from-the-start`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What is left.** The same as for `split`: what was done before, and nothing in the objects shows ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)).

**Known elsewhere.** Nothing for ECMA-262. test262 has no test for it yet: [tc39/test262#5241](https://github.com/tc39/test262/pull/5241), “Add String.prototype.replace test for sticky (/y) RegExp lastIndex”, open since Dec 18 2026, asserts what the text says. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
