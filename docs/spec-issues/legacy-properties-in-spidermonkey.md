# RegExp's legacy properties in SpiderMonkey

**Clause**: RegExp Legacy Features of Nov 10 2022, `sec-regexp-constructor` and “Additional properties of the RegExp constructor”.

**What the text says.** The properties can be configured and not enumerated. Each slot has the empty String at first. A setter returns *undefined*.

**The problem.** SpiderMonkey does all three otherwise.

**A program.**

```js
RegExp.lastMatch;
Object.keys(RegExp);
delete RegExp.$1;
Object.getOwnPropertyDescriptor(RegExp, "input").set.call(RegExp, 5);
```

**What engines do.** By the text, and in V8 and JavaScriptCore: `""`, `[]`, *true* and *undefined*. SpiderMonkey 162.0.2 gives *undefined*, the fourteen names `input`, `lastMatch`, `lastParen`, `leftContext`, `rightContext` and `$1` to `$9`, *false* and `"5"`. Node 26.15.1 and JavaScriptCore 331672 were run beside it on Dec 31 2026.

**What the transcription does.** The text. A realm of the profile `spidermonkey` has the properties as they are there (`corrections.txt` of `regexp-legacy-features`, `legacy-properties-in-spidermonkey`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it. In which order the properties of `RegExp` are is in none of the profiles: `docs/open-points.md`.

**Known elsewhere.** The text's `changes.md` says that Chrome alone has them so that they can be configured and not enumerated.
