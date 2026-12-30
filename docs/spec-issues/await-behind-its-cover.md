# `await` in parameters, behind its cover

**Clause**: the draft of Dec 23 2026, §15.3.1, §15.6.1, §15.8.1 and §15.9.1 Static Semantics: Early Errors; §8.5.1 Contains; §13.5 Unary Operators.

**What the text says.** The parameters of an arrow function, and of a function that is asynchronous, can not have `await` as an operator:

> It is a Syntax Error if |ArrowParameters| Contains |AwaitExpression| is *true*.

Contains looks at the child nodes of a Parse Node, and at theirs.

**The problem.** Up to ES2026 an |AwaitExpression| was such a child of a |UnaryExpression|. In the draft, the child is a |CoverAwaitExpressionAndAwaitUsingDeclarationHead|, because `await using x` begins in the same way. The |AwaitExpression| is what that node covers, and Contains does not look at what a node covers, as it says for no node but the parameters of arrow functions. So the rule never holds.

**A program.**

```js
async function f() { return (x = await 1) => x; }
```

By the text this is a program.

**What the transcription does.** The transcription has the rules as they are. In the generated Lean, Contains has one more rule, for |UnaryExpression| : |CoverAwaitExpressionAndAwaitUsingDeclarationHead|: it contains an |AwaitExpression|, and what the cover contains (`corrections.txt` of the draft, `await-behind-its-cover`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three refuse that program, and `await 1` in the parameters of asynchronous arrow functions, methods and generators: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. test262 asserts it for generators, in `language/expressions/async-generator/early-errors-expression-formals-contains-await-expr.js` for one.

**Known elsewhere.** The issues of tc39/ecma262 were not searched for it yet.
