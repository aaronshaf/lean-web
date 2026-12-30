# The newest functions of iterators

**Clause**: the draft of Dec 23 2026, §27.1.3.2.4 Iterator.zip, §27.1.3.2.5 Iterator.zipKeyed, §27.1.3.3 `chunks`, `includes`, `join` and `windows` of `Iterator.prototype`.

**What the text says.** The draft of the next edition has six more functions of iterators than ES2026.

**The problem.** Only two of the three engines ship them, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
['zip', 'zipKeyed'].filter((name) => name in Iterator).concat(['chunks', 'includes', 'join', 'windows'].filter((name) => name in Iterator.prototype)).join();
```

**What engines do.** Node 26.15.1 has none of them; SpiderMonkey 162.0.2 and JavaScriptCore 331672 have all six.

**What the transcription does.** The transcription has all six, from the draft, and so have the generated steps. A realm of the profile `v8` does not get them (`corrections.txt` of the draft, `iterators-of-the-draft`); those of `spidermonkey`, `javascriptcore` and `test262` do. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text: the proposals are finished, and V8 has not begun to ship them (Node 26.15.1 has no flag for them either).
