# A quantifier after a lookahead, in Annex B

**Clause**: ES2026 §B.1.2.5 CompileSubpattern, the rule for `Term :: QuantifiableAssertion Quantifier`; §B.1.2.6 CompileAssertion.

**What the text says.**

> The rule for `Term :: QuantifiableAssertion Quantifier` is the same as for `Term :: Atom Quantifier` but with |QuantifiableAssertion| substituted for |Atom|.

The rule for `Term :: Atom Quantifier` starts with

> 1. Let _m_ be CompileAtom of |Atom| with arguments _rer_ and _direction_.

**The problem.** With the substitution that is CompileAtom of |QuantifiableAssertion|, and CompileAtom has no rule for it. What the annex defines for |QuantifiableAssertion| is CompileAssertion, which has one argument, _rer_.

**A program.**

```js
/(?=a)*a/
```

**What the transcription does.** The transcription has the rule with the substitution, and nothing more: a run has no rule to go on with there. The generated program has a rule of CompileAtom for the two alternatives of |QuantifiableAssertion|, which returns CompileAssertion of the same node (`corrections.txt`, `annex-b-quantified-assertion`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. An assertion looks at the place where it stands, so _direction_ does not matter.

**What engines do.** All three accept the pattern without the flags `u` and `v`, and it matches `a`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. With the flag `u` it is a *SyntaxError*, as in the text. test262 asks for such patterns in `annexB/language/literals/regexp/quantifiable-assertion-followed-by.js`.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The draft of Dec 23 2026 has the same sentence. [tc39/ecma262#4051](https://github.com/tc39/ecma262/pull/4051) corrected the names in the sentences of §B.1.2.6 and left this one. ecma-formal's list has it as [AnnexBQuantifiableAssertion](https://drcarney66.github.io/ecma-formal/errata.html#AnnexBQuantifiableAssertion).
