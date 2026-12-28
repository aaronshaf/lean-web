# A function with a label in a block

**Clause**: ES2026 §10.2.11 FunctionDeclarationInstantiation, step 32.a.i; §16.1.7 GlobalDeclarationInstantiation, step 12.b.ii; §19.2.1.3 EvalDeclarationInstantiation, step 13.b; §8.2.4 LexicallyDeclaredNames and §8.2.5 LexicallyScopedDeclarations, the rule for `LabelledItem : Statement`; §B.3.1; §B.3.2.

**What the text says.** Outside strict mode, a function that is declared in a block is also a `var` of the code around it. The three operations look for them:

> For each |FunctionDeclaration| _f_ that is directly contained in the |StatementList| of any |Block|, |CaseClause|, or |DefaultClause| _x_ such that _code_ Contains _x_ is *true*, do

A function can have a label outside strict mode, `l: function f() {}` (§B.3.1). It is a |LabelledItem| then, in a |LabelledStatement|, and the |StatementList| contains that.

**The problem.** Such a function is not directly contained in the |StatementList|, so the steps pass over it, and its name does not reach the code around the block. At the top of a function or script labels change nothing, because TopLevelVarDeclaredNames (§8.2.10) looks through any number of them.

With two labels the block itself does not know the function either. LexicallyDeclaredNames and LexicallyScopedDeclarations look through one label, and for a second one they have

> LabelledItem : Statement
> 1. Return a new empty List.

so nothing declares the name of `l: m: function f() {}`.

**A program.**

```js
{ l: function f() { return 1; } }
{ print(g()); l: m: function g() { return 2; } }
print(f());
```

**What the transcription does.** The transcription has the steps as they are. Run as written, both calls throw a *ReferenceError*. The generated Lean looks through labels in all five places (`corrections.txt`, `labelled-function-in-a-block`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three print `2` and `1`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for it in `staging/sm/lexical-environment/block-scoped-functions-annex-b-label.js`.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The draft of Dec 23 2026 has the same words.
