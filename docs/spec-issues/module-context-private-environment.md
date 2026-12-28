# The PrivateEnvironment of a module's execution context

**Clause**: ES2026 §16.2.1.7.3.2 ExecuteModule, steps 1 to 7, and §16.2.1.8.4.5 Evaluate of a Synthetic Module Record; §9.4 Execution Contexts, Table 25.

**What the text says.** ExecuteModule makes an execution context and sets five of its components:

> 1. Let _moduleContext_ be a new ECMAScript code execution context.
> 2. Set the Function of _moduleContext_ to *null*.
> 3. Set the Realm of _moduleContext_ to _module_.[[Realm]].
> 4. Set the ScriptOrModule of _moduleContext_ to _module_.
> 6. Set the VariableEnvironment of _moduleContext_ to _module_.[[Environment]].
> 7. Set the LexicalEnvironment of _moduleContext_ to _module_.[[Environment]].

**The problem.** No step sets its PrivateEnvironment, which a context for ECMAScript code has too (Table 25). ScriptEvaluation (§16.1.6) and InitializeEnvironment (§16.2.1.7.3.1) set it to *null* in their contexts. The code of the module reads it: every function, class and method starts with “Let _privateEnv_ be the running execution context's PrivateEnvironment”.

**A program.** A module with a function expression in it:

```js
export default (function () {});
```

**What the transcription does.** Table 25 says what the component is: “Identifies the PrivateEnvironment Record that holds Private Names created by |ClassElement|s in the nearest containing class. *null* if there is no containing class.” Code of a module that is in no class has none, so “a new ECMAScript code execution context” has the PrivateEnvironment *null* until a step sets it. This follows the text, so it is no difference from it.

**What engines do.** Nothing that a program sees depends on it.

**Known elsewhere.** The editors changed both places after ES2026: ExecuteModule uses the context that InitializeEnvironment made ([tc39/ecma262#2886](https://github.com/tc39/ecma262/pull/2886), merged on Apr 9 2026), and the other sets the component to *null* ([#4083](https://github.com/tc39/ecma262/pull/4083), merged on Nov 19 2026). Both are marked as editorial, so the meaning is the one above.
