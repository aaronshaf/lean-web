# Legacy features that any object can ask for

**Clause**: RegExp Legacy Features of Nov 10 2022, GetLegacyRegExpStaticProperty, step 2, SetLegacyRegExpStaticProperty, step 2, and `sec-regexp.prototype.compile`.

**What the text says.** The accessors throw a *TypeError* for any *this* value but %RegExp%, also for a subclass. `compile` throws one for a regular expression of another realm and for one of a subclass.

**The problem.** V8 and SpiderMonkey ask for none of it.

**A program.**

```js
class Other extends RegExp {}
/(m)/.exec("lmn");
Other.$1;
new Other("a").compile("b");
```

**What engines do.** JavaScriptCore throws for both, as the text says. In V8 and SpiderMonkey `Other.$1` is `"m"`, and the regular expression is compiled. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The steps, with the profiles `test262` and `javascriptcore`. The profiles `v8` and `spidermonkey` do not ask (`corrections.txt` of `regexp-legacy-features`, `legacy-features-of-every-object`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** It is what the proposal wants to change.
