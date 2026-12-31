# Setters that do nothing, for `RegExp.$1` and others

**Clause**: RegExp Legacy Features of Nov 10 2022, “Additional properties of the RegExp constructor”.

**What the text says.** Only `input` and `$_` have a setter.

**The problem.** In V8 all of them have one.

**A program.**

```js
"use strict";
/(m)/.exec("lmn");
RegExp.$1 = "other";
RegExp.$1;
```

**What engines do.** The third line throws a *TypeError* in SpiderMonkey and JavaScriptCore, as the text says. In V8 it does nothing, and the last line gives `"m"`. The setters are functions with *"length"* 1 and a name such as `set $1`. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** No setters. A realm of the profile `v8` gets them when its intrinsic objects are made (`corrections.txt` of `regexp-legacy-features`, `legacy-setters-in-v8`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The text's `changes.md` says that Firefox alone does as it does.
