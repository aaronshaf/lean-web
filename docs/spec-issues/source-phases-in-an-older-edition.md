# Source phase imports were written for ES2022

**Clause**: Source Phase Imports of Mar 25 2026, all of its clauses that change one of ECMA-262: `sec-imports`, `sec-left-hand-side-expressions`, `sec-import-call-runtime-semantics-evaluation`, `sec-evaluate-import-call`, `sec-ContinueDynamicImport`, `sec-static-semantics-modulerequests`, `sec-static-semantics-importentries`, `sec-InnerModuleLoading`, `sec-ContinueModuleLoading`, `sec-FinishLoadingImportedModule`, `sec-LoadRequestedModules`, `sec-InnerModuleLinking`, `sec-innermoduleevaluation`, `sec-resolveexport`, `sec-source-text-module-record-initialize-environment`, and the tables of `sec-module-semantics`, `sec-modulerequest-record`, `sec-abstract-module-records`, `sec-cyclic-module-records` and `sec-well-known-intrinsic-objects`.

**What the text says.** It shows each of these clauses whole, with what is new and what goes marked in it. An import has a phase, ~source~ or ~evaluation~, a Module Record has [[ModuleSource]], and the binding of `import source s from "m"` is that object.

**The problem.** The steps around the new ones are those of ES2022. In ES2026 a request has attributes, `import()` has a second argument, and a module has [[AsyncEvaluationOrder]] and no [[DFSIndex]]; Deferred Imports Evaluation, which this program has too, gives a request a phase already, and `import()` an operation of its own. The sentences around them are of ES2022 as well: those about the fields of a Cyclic Module Record let [[Status]] begin as ~unlinked~, where a module of today is ~new~ until its graph is loaded, make [[AsyncEvaluation]] a Boolean, and speak of [[DFSIndex]] in three of the fields and in what InnerModuleLinking and InnerModuleEvaluation do. In the new steps themselves there are five slips:

| Place | What it has | What it can only mean |
|---|---|---|
| `sec-static-semantics-modulerequests`, each step with a ModuleRequest Record | the field [[Specifer]] | [[Specifier]], as the table of its fields has it |
| `sec-innermoduleevaluation`, step 11.b | the [[Phase]] of _requiredModule_, which is a Module Record and has none | that of the request, as in InnerModuleLinking |
| `sec-ContinueDynamicImport`, steps 8.e and 9 | CreateBuiltinFunction with the name in front of the length | the length first, as in its header |
| `sec-evaluate-import-call`, step 3 | “? Evaluation of evaluating _specifierExpression_” | “? Evaluation of _specifierExpression_” |
| `sec-abstract-module-records`, the last row of the methods | a third cell in a table with two columns | nothing |

**A program.** `b.mjs` has `import source inner from "./m.wasm"; export { inner };`.

```js
import source module from "./m.wasm";
import { inner } from "./b.mjs";
console.log(module === inner, module instanceof WebAssembly.Module);
```

**What engines do.** Node 26.15.1 prints `true true`. SpiderMonkey 162.0.2 has the syntax, and no module of its shell has a source: linking is a *SyntaxError* there. Both were run on Dec 31 2026.

**What the transcription does.** Each change goes into the steps of today (`corrections.txt` of `source-phase-imports`, `source-phases-in-an-older-edition`): ~source~ is a third phase beside the two of Deferred Imports Evaluation, the new declaration makes a request without attributes, `import.source()` goes through EvaluateImportCall with no second argument, and an entry of a module has the request. What the older sentences say of modules is as ES2026 has it. The five slips are as they can only be meant. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The age is no mistake of the text. The issues of tc39/proposal-source-phase-imports were not searched for the slips.
