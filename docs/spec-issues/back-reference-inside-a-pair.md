# A back reference between the halves of a surrogate pair in V8

**Clause**: ES2026 §22.2.2.7.2 BackreferenceMatcher ( _rer_, _ns_, _direction_ ), step 1.g.

**What the text says.** A back reference to a group that has not matched, or has matched nothing, matches nothing, wherever it stands:

> g. If _r_ is *undefined*, return _c_(_x_).

**The problem.** The text is clear, and it has no place between the halves of a pair. V8 and JavaScriptCore have ([empty-match-inside-a-pair](empty-match-inside-a-pair.md)), and they do not agree about back references there.

**A program.**

```js
/(?!^)()\1/u.exec("\u{1F600}").index;
```

**What engines do.** V8 finds no match of a back reference that ends between the halves, not even of an empty one, and gives 2. So the lookahead in `/(?!\1(.))/u` succeeds there, and `/(?!.)()\1/u` fails. Only one that stands in the group that it is to, as in `/(?!.)(\1)/u` or `/(?!.)(?<n>\k<n>)/u`, matches there: it never has anything to match, and V8 leaves it out of the pattern. JavaScriptCore matches it, and gives 1. SpiderMonkey, which has no such place, gives 2. Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run, with 87 patterns that have a back reference, and 800 random ones.

**What the transcription does.** With the profile `v8`, a back reference fails between the halves in the generated steps, and one in its own group matches nothing everywhere (`corrections.txt`, `back-reference-inside-a-pair`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported, as far as we found. The issues and pull requests of tc39/ecma262 and tc39/test262 were searched on Dec 28 2026.
