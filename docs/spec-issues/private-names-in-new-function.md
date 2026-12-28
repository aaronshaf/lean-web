# A private name in the body of `new Function`

**Clause**: ES2026 §20.2.1.1.1 CreateDynamicFunction, steps 17 to 27; §16.1.1 and §16.2.1.1, the early errors of |ScriptBody| and |ModuleItemList|; §6.2.5.9 MakePrivateReference, step 2.

**What the text says.** A private name has to be declared by a class around it. Three places ask for that, with AllPrivateIdentifiersValid: the early errors of a script, those of a module, and PerformEval, for the code of `eval`. CreateDynamicFunction parses the parameters, the body and the whole function on their own, “to ensure that each is valid alone”, and asks nothing about private names.

**The problem.** The goal symbols it parses with are |FormalParameters|, |FunctionBody| and the function expression, not |Script|, so no early error is against a private name that no class declares. The function gets *null* as its PrivateEnvironment (step 27), and when it is called, MakePrivateReference starts with an assertion that is false there:

> 1. Let _privateEnv_ be the running execution context's PrivateEnvironment.
> 2. Assert: _privateEnv_ is not *null*.

**A program.**

```js
new Function("o", "return o.#f")({})
```

**What the transcription does.** It follows the text: the function is made, and a call of it stops at the assertion.

**What engines do.** Node 26.15.1 (V8 14.6) throws a *SyntaxError* when the function is made, also for a name in the parameters, and accepts a body with a class that declares the name. test262 asks for the same in `built-ins/Function/private-identifiers-not-empty.js`, whose comment quotes two steps that CreateDynamicFunction does not have: that AllPrivateIdentifiersValid of the body and of the parameters is asked with an empty List.

**Known elsewhere.** ecma-formal's list has it as [CreateDynamicFunctionPrivateIdentifiers](https://drcarney66.github.io/ecma-formal/errata.html#CreateDynamicFunctionPrivateIdentifiers). We found no report to the editors. [tc39/ecma262#3080](https://github.com/tc39/ecma262/issues/3080) asked about the assertion and was closed, because the early errors rule such code out, which is so for scripts and modules. The draft of December 2026 has no such steps in CreateDynamicFunction either.
