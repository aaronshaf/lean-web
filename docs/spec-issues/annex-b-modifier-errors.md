# Modifiers in a group, in Annex B

**Clause**: ES2026 §22.2.1.1 Static Semantics: Early Errors, the rules for `Atom :: (? RegularExpressionModifiers : Disjunction )` and for the one with a second |RegularExpressionModifiers|; §B.1.2.

**What the text says.** The same modifier twice is an early error, and so is a modifier that is both added and removed, or a group with neither:

> `Atom :: (? RegularExpressionModifiers : Disjunction )`
> - It is a Syntax Error if the source text matched by |RegularExpressionModifiers| contains the same code point more than once.

**The problem.** In Annex B's grammar, a pattern without the flags `u` and `v` has |ExtendedAtom| in the place of |Atom|, with alternatives of its own for these groups. §B.1.2.1 extends the early errors for other alternatives and says nothing about these. So no rule is against `(?ii:a)`.

**A program.**

```js
/(?ii:a)/
```

With the flag `u` it is an early error.

**What the transcription does.** The transcription has the rules for |Atom| only, as the text does. The generated program has the same rules for the two alternatives of |ExtendedAtom| (`corrections.txt`, `annex-b-modifier-errors`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three refuse `/(?ii:a)/`, `/(?-:a)/` and `/(?i-i:a)/` with a *SyntaxError*, with and without the flag `u`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for that in `built-ins/RegExp/early-err-modifiers-code-point-repeat-i-1.js` and the tests beside it.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The draft of Dec 23 2026 has the same early errors. ecma-formal's list has it as [AnnexBModifierEarlyErrors](https://drcarney66.github.io/ecma-formal/errata.html#AnnexBModifierEarlyErrors).
