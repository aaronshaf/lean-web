# When JavaScriptCore replaces one match after the other

**Clause**: ES2026 §22.2.6.11 RegExp.prototype [ %Symbol.replace% ], steps 11 to 14, beside RegExp Legacy Features of Nov 10 2022, `sec-regexpbuiltinexec`.

**What the text says.** The same as for [replace-one-by-one](replace-one-by-one.md).

**The problem.** JavaScriptCore does so in fewer cases than SpiderMonkey.

**A program.**

```js
RegExp.prototype[Symbol.replace].call(/(b)/g, "abab", () => `[${RegExp.leftContext}]`);
```

**What engines do.** SpiderMonkey gives `a[a]a[aba]`. JavaScriptCore gives `a[aba]a[aba]`, as V8 does and the text says: it goes one by one only where `replace` or `replaceAll` of a String has called the method, and only while the properties of `RegExp.prototype` have the attributes too that they had, and nothing is called `Symbol.replace` in `String.prototype` and `Object.prototype`. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The profile `javascriptcore` asks for these as well (`corrections.txt` of `regexp-legacy-features`, `replace-one-by-one-in-javascriptcore`), with the operation that `replace` with the flag `y` has there ([sticky-replace-from-the-start](sticky-replace-from-the-start.md)). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
