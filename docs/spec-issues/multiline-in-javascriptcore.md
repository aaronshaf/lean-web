# `RegExp.multiline` in JavaScriptCore

**Clause**: RegExp Legacy Features of Nov 10 2022, `changes.md`, “RegExp.multiline, RegExp.$*”.

**What the text says.** It leaves both out: “The property is present in Safari but is nonfunctional.”

**The problem.** JavaScriptCore still has both.

**A program.**

```js
RegExp.multiline = "yes";
RegExp["$*"];
/^b/.test("a\nb");
```

**What engines do.** JavaScriptCore 331672 gives *true* for the second line, a Boolean of what was assigned, and *false* for the third: nothing asks for it. Both are accessors with a getter and a setter that throw a *TypeError* for any *this* value but %RegExp%. V8 and SpiderMonkey have neither, so that the first line makes an ordinary property. Node 26.15.1 and SpiderMonkey 162.0.2 were run beside it on Dec 31 2026.

**What the transcription does.** Neither. A realm of the profile `javascriptcore` has both, with a slot of %RegExp% for the Boolean (`corrections.txt` of `regexp-legacy-features`, `multiline-in-javascriptcore`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The text says it itself.
