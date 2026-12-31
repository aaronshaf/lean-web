# The last match of every regular expression

**Clause**: RegExp Legacy Features of Nov 10 2022, `sec-regexpbuiltinexec`, the steps about _thisRealm_ and [[LegacyFeaturesEnabled]].

**What the text says.** A match of a regular expression of another realm changes nothing, and after one of a subclass all properties throw a *TypeError* until the next match.

**The problem.** No engine does either, as the text says itself in its `changes.md`: “Features that are currently not implemented in any mainstream web browser”.

**A program.**

```js
class Other extends RegExp {}
new Other("(m)").exec("lmn");
RegExp.$1;
```

**What engines do.** `"m"`, in all three, and the same for one that `Reflect.construct` made or another realm: the realm whose `exec` runs has the last match. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026. test262 has no test of either.

**What the transcription does.** The steps, with the profile `test262`. The profiles `v8`, `spidermonkey` and `javascriptcore` keep every match (`corrections.txt` of `regexp-legacy-features`, `legacy-features-of-every-match`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** It is what the proposal wants to change.
