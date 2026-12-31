# RegExp's legacy features were written for ES2015

**Clause**: RegExp Legacy Features of Nov 10 2022, `sec-regexpalloc`, `sec-regexpbuiltinexec`, `sec-regexp.prototype.compile`, and `UpdateLegacyRegExpStaticProperties` and its neighbours.

**What the text says.** It shows RegExpAlloc, the end of RegExpBuiltinExec and `RegExp.prototype.compile` with what is new in them in bold, and has four operations of its own.

**The problem.** The steps around the new ones are those of ES2015 and ES2017: RegExpAlloc without [[RegExpRecord]], RegExpBuiltinExec with CreateDataProperty and without named groups. Three of the new operations and the two setters end without a result, which every operation has by now. And two realms are compared with SameValue, which is for language values: by its steps two Realm Records are never the same.

**A program.**

```js
/(b)(?<name>c)/d.exec("abcd");
console.log(RegExp.$1, RegExp.lastMatch, RegExp.input);
```

**What engines do.** `b bc abcd`, in all three. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** What is new goes into the steps of ES2026 where the text has it: the two slots into RegExpAlloc, the list of the captured values and the update behind the match into RegExpBuiltinExec, two questions into `compile`. The operations end with ~unused~, and the setters with *undefined*. Whether two realms are the same is asked without SameValue (`corrections.txt` of `regexp-legacy-features`, `legacy-features-in-an-older-edition`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The age is no mistake of the text. The issues of tc39/proposal-regexp-legacy-features were not searched for the comparison of realms.
