# `compile` asks a name that it does not have

**Clause**: RegExp Legacy Features of Nov 10 2022, `sec-regexp.prototype.compile`, the last of its new steps.

**What the text says.** “If the value of _R_'s [[LegacyFeaturesEnabled]] internal slot is *false*, throw a *TypeError* exception.” The object is called _O_ in all other steps, and nothing is called _R_.

**The problem.** The step cannot be run.

**A program.**

```js
class Other extends RegExp {}
new Other("a").compile("b");
```

**What engines do.** JavaScriptCore throws a *TypeError*, as the step means. V8 and SpiderMonkey compile it ([legacy-features-of-every-object](legacy-features-of-every-object.md)). Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026, and test262 has a test for it.

**What the transcription does.** It asks _O_ (`corrections.txt` of `regexp-legacy-features`, `compile-asks-another-name`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-regexp-legacy-features were not searched for this.
