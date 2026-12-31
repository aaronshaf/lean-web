# Groups that took no part in the last match

**Clause**: RegExp Legacy Features of Nov 10 2022, UpdateLegacyRegExpStaticProperties, steps 5, 9 and 13.

**What the text says.** It asserts that _capturedValues_ is a List of Strings, and puts its last element into [[RegExpLastParen]] and each of its first nine into the slot for `$1` to `$9`.

**The problem.** The value of a group that took no part in a match is *undefined* (§22.2.7.2, step 34). So the assertion is false, and `RegExp.$1` would be *undefined*.

**A program.**

```js
/(a)|(b)/.exec("a");
console.log(JSON.stringify([RegExp.$1, RegExp.$2, RegExp.lastParen]));
```

**What engines do.** `["a","",""]`, in all three: the empty String, also for `lastParen`, which is about the last group and not about the last one that matched. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The empty String (`corrections.txt` of `regexp-legacy-features`, `groups-without-a-match`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-regexp-legacy-features were not searched for this.
