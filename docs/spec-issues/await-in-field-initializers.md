# An `await` or `yield` in the initializer of a class field

**Clause**: ES2026 §15.7 Class Definitions, the production of |FieldDefinition|, with §15.7.10 ClassFieldDefinitionEvaluation, §27.5.3.6 GeneratorYield and §27.7.5.3 Await.

**What the text says.** The grammar hands the parameters `Yield` and `Await` on to a field's initializer:

> FieldDefinition[Yield, Await] : ClassElementName[?Yield, ?Await] Initializer[+In, ?Yield, ?Await] opt

So `x = await p` is a field of a class in an async function, and `x = yield 1` one in a generator. No early error is against them: the rules for |FieldDefinition| are about `arguments` and `super()`.

The initializer is evaluated when an object is made, by a function of its own:

> Let _initializer_ be OrdinaryFunctionCreate(%Function.prototype%, _sourceText_, _formalParameterList_, |Initializer|, ~non-lexical-this~, _env_, _privateEnv_).

**The problem.** That function is neither async nor a generator, so there is nothing that `await` or `yield` could suspend. GeneratorYield starts with an assertion that fails there, “_genContext_ is the execution context of a generator”, and Await suspends the context of the initializer, which nothing resumes in the way the steps around it expect.

**A program.**

```js
function* g() { return class { x = yield 1; }; }
const C = g().next().value;
new C();
```

**What the transcription does.** The transcription has the production as it is. Read as written, the program is accepted, and the run stops at the assertion in GeneratorYield (or in Await, for an async function) when the object is made. The generated grammar has `Initializer[+In, ~Yield, ~Await]` (`corrections.txt`, `await-in-field-initializers`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three read the initializer as if the grammar said `Initializer[+In, ~Yield, ~Await]`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. `x = await 1` in an async function and `x = yield 1` in a generator are each a *SyntaxError*. In a script, `x = await` refers to a variable called `await`, also in an async function. (JavaScriptCore refuses that name in a static block and in the parameters of an async function: [engine-disagreements.md](../engine-disagreements.md).) test262 asks for the same in `staging/sm/fields/await-identifier-script.js`, whose first part the text refuses: with `Await` handed on, `await` alone is no expression.

**Known elsewhere.** Reported upstream: [tc39/ecma262#2437](https://github.com/tc39/ecma262/issues/2437) is about the production and proposes `Initializer[+In, ~Yield, ~Await]`; [#3333](https://github.com/tc39/ecma262/issues/3333) is about the same. Both are open, and the draft of Dec 23 2026 has the same production.
