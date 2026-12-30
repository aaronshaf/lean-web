# The resources of a module that awaits

**Clause**: the draft of Dec 23 2026, §16.2.1.7.3.2 ExecuteModule, step 4.b; §27.10.5.2 AsyncBlockStart.

**What the text says.** A module can have `using` and `await using` declarations at its top level. When it ends, its resources are disposed of, by ExecuteModule:

> 1. Let _result_ be Completion(Evaluation of _module_.[[ECMAScriptCode]]).
> 1. Set _result_ to Completion(DisposeResources(_env_.[[DisposableResourceStack]], _result_)).

These two steps are for a module without `await` at its top level. For one that has it, the text says:

> 1. Perform AsyncBlockStart(_capability_, _module_.[[ECMAScriptCode]], _moduleContext_).

**The problem.** AsyncBlockStart evaluates the module and settles the promise. It has no step that disposes of anything, and neither has the evaluation of a |ModuleBody|. A module with `await using` always takes this way, so its resources are never disposed of.

**A program.**

```js
await using a = { async [Symbol.asyncDispose]() { print('disposed'); } };
print('the end');
```

By the text this module prints `the end` and nothing else.

**What the transcription does.** The transcription has the step as it is. In the generated Lean, AsyncBlockStart gets a closure that evaluates the module and then disposes of its resources, as the other branch does (`corrections.txt` of the draft, `resources-of-a-module-that-awaits`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `disposed` after `the end`: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. test262 asserts it in `language/statements/await-using`: four files there, `initializer-Symbol.asyncDispose-disposed-at-end-of-module.js` for one.

**Known elsewhere.** The issues of tc39/ecma262 were not searched for it yet.
