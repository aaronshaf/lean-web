# What a deferred import evaluates first, and sources

**Clause**: Deferred Imports Evaluation of Dec 7 2026, `sec-GatherAsynchronousTransitiveDependencies`, step 8, and `sec-ReadyForSyncExecution`, step 10, beside Source Phase Imports of Mar 25 2026, `sec-module-source-objects`.

**What the text says.** Both operations go through all modules that a module asks for: the one to find those with `await`, which have to be evaluated before a deferred module, and the other to find out whether it can be evaluated at once. Source Phase Imports says of a module that is imported for its source that it is “not linked, instantiated or executed”.

**The problem.** Each proposal was written without the other. By the steps of the first, `import defer` of a module that imports a source would evaluate that source's module, or refuse the namespace because that one was never linked.

**A program.** `a.mjs` has `import source inner from "./m.wasm"; export const x = 1;`.

```js
import defer * as a from "./a.mjs";
console.log(a.x);
```

**What engines do.** No engine has both proposals: JavaScriptCore 331672 has the first, and Node 26.15.1 and SpiderMonkey 162.0.2 have the second.

**What the transcription does.** Both operations leave a request with the phase ~source~ out, as the second proposal does in InnerModuleLinking and InnerModuleEvaluation (`corrections.txt` of `source-phase-imports`, `source-phases-below-deferred-imports`). The profile `test262` prints `1`. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of the two proposals were not searched for this.
