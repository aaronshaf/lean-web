# `replace` sees one match after the other

**Clause**: ES2026 §22.2.6.11 RegExp.prototype [ %Symbol.replace% ], steps 11 to 14, beside RegExp Legacy Features of Nov 10 2022, `sec-regexpbuiltinexec`.

**What the text says.** All matches are found first. Then the function that was given is called for each, so that it sees the last one in `RegExp.$1` and the others each time.

**The problem.** SpiderMonkey looks for the next match when the function has answered for the one before. Without the legacy features nobody could see it.

**A program.**

```js
"abcab".replace(/(b)/g, () => `[${RegExp.leftContext}]`);
```

**What engines do.** `a[abca]ca[abca]` in V8, which is by the text. `a[a]ca[abca]` in SpiderMonkey and JavaScriptCore. They do so for a regular expression that nothing of a program has been put into and that is no instance of a subclass, as long as `RegExp.prototype` has the getters of the flags, `exec` and the methods with a Symbol that it had, and by the text otherwise; JavaScriptCore asks for more ([replace-one-by-one-in-javascriptcore](replace-one-by-one-in-javascriptcore.md)). What a program does to *"lastIndex"* in between changes nothing. 57 programs were run in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 on Dec 31 2026, 13 of them with something of `RegExp.prototype` changed.

**What the transcription does.** The text. With the profiles `spidermonkey` and `javascriptcore` the match of a call is put into the properties again in front of it (`corrections.txt` of `regexp-legacy-features`, `replace-one-by-one`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What is left.** A property that was added to a regular expression and removed again keeps both engines from it, and no object shows that afterwards; the profiles do not know it. The same holds for what the page [empty-match-inside-a-pair](empty-match-inside-a-pair.md) says of `split`.

**Known elsewhere.** Not looked for yet.
