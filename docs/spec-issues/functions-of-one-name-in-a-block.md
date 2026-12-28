# Two functions of one name in a block

**Clause**: ES2026 §10.2.11 FunctionDeclarationInstantiation, step 32.a.i.2; §16.1.7 GlobalDeclarationInstantiation, step 12.b.ii.2; §19.2.1.3 EvalDeclarationInstantiation, step 13.b.ii; §B.3.2; §14.2.1, the early errors of a |Block|.

**What the text says.** Outside strict mode, a function that is declared in a block is also a `var` of the code around it, for each one that passes a test:

> For each |FunctionDeclaration| _f_ that is directly contained in the |StatementList| of any |Block|, |CaseClause|, or |DefaultClause| […]
> If replacing the |FunctionDeclaration| _f_ with a |VariableStatement| that has _F_ as a |BindingIdentifier| would not produce any Early Errors for _func_ […]

The same name twice in a block is allowed there, when both are functions: §14.2.1 has that exception for code outside strict mode.

**The problem.** The test is about one function at a time. With `var f` in the place of the first, the block still declares _f_ by the second one, and a `var` over a declaration of the same name is an early error. The same goes for the second. So neither passes, and the name does not reach the code around the block.

**A program.**

```js
{ function f() { return 1; } function f() { return 2; } }
print(f());
```

**What the transcription does.** The transcription has the steps as they are. Run as written, the program throws a *ReferenceError*. The generated Lean asks the test with all functions of that name in the block replaced at once (`#areReplaceable` in the place of `#isReplaceable`, `corrections.txt`, `functions-of-one-name-in-a-block`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. A declaration of the name in a block further out still stands in the way.

**What engines do.** All three print `2`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for it in `staging/sm/lexical-environment/block-scoped-functions-deprecated-redecl.js`.

**A function in an inner block.** `{ function f() { return 1; } { function f() { return 2; } } } print(f());` is another question, which this correction leaves as it is: the inner function does not pass the test, because of the outer one. By the text and in JavaScriptCore the program prints `1`; V8 and SpiderMonkey print `2`.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The exception for two functions in a block came with [tc39/ecma262#453](https://github.com/tc39/ecma262/pull/453) in 2016, which left the test as it was, and the draft of Dec 23 2026 has the same.
