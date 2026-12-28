# The value of a function in a block

**Clause**: ES2026 §10.2.11 FunctionDeclarationInstantiation, step 32.a.i.2.c; §16.1.7 GlobalDeclarationInstantiation, step 12.b.ii.2.a.ii.3; §19.2.1.3 EvalDeclarationInstantiation, step 13.b.ii.7.b; §15.2.6, the evaluation of |FunctionDeclaration|; §B.3.2.

**What the text says.** Outside strict mode, a function that is declared in a block is also a `var` of the code around it (Annex B.3.2). For that, three operations replace what the declaration does when it is evaluated:

> When the |FunctionDeclaration| _f_ is evaluated, perform the following steps in place of the |FunctionDeclaration| Evaluation algorithm provided in §15.2.6:
> […]
> Return ~unused~.

The evaluation that they replace says

> FunctionDeclaration : `function` BindingIdentifier `(` FormalParameters `)` `{` FunctionBody `}`
> 1. Return ~empty~.

**The problem.** `empty` says that a statement has no value, and UpdateEmpty puts another value in its place. `unused` means nothing to it, so it becomes the value of the block, and of the script or the code of an `eval` around it. No ECMAScript value stands for it.

**A program.**

```js
print(String(eval("{ function f() { } }")), eval("1; { function g() { } }"));
```

**What the transcription does.** The transcription has the steps as they are. Run as written, `eval` hands `unused` to the program, and the run stops at the first step that needs a language value. The generated Lean returns `empty` in the three places (`corrections.txt`, `function-in-a-block-value`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three print `undefined 1`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The steps returned NormalCompletion(~empty~) in ES2021 and return ~unused~ since ES2022; the draft of Dec 23 2026 has the same.
