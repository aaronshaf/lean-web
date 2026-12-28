# A lone General_Category value with the flags `v` and `i`

**Clause**: ES2026 §22.2.2.9 CompileToCharSet, the rule for `UnicodePropertyValueExpression :: LoneUnicodePropertyNameOrValue`, step 2.a, beside the rule for `UnicodePropertyName = UnicodePropertyValue`.

**What the text says.** `\p{gc=Lu}` ends in “Return MaybeSimpleCaseFolding(_rer_, _A_)”. `\p{Lu}`, which is defined as a short way to write it, returns the characters as they are:

> a. Return the CharSet containing all Unicode code points whose character database definition includes the property “General_Category” with value _s_.

**The problem.** With the flags `v` and `i`, the other operations on CharSets expect folded characters: CharacterComplement takes them away from the code points that fold to themselves. The upper case letters are not among those, so nothing is taken away, and `\P{Lu}` matches every letter.

**A program.**

```js
[/\P{Lu}/iv.test("a"), /\P{gc=Lu}/iv.test("a")]
```

By the text this is `[true, false]`.

**What the transcription does.** The transcription has the step as it is. The generated step returns MaybeSimpleCaseFolding(_rer_, _A_) of these characters, as for `\p{gc=Lu}` (`corrections.txt`, `lone-general-category`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three give `[false, false]`: they treat both ways to write it alike. Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run.

**Known elsewhere.** Reported upstream: [tc39/ecma262#4006](https://github.com/tc39/ecma262/issues/4006), open. A pull request with a fix, [#4032](https://github.com/tc39/ecma262/pull/4032), was closed without being merged, and the draft of Dec 23 2026 has the same step.
