# A source that a namespace has

**Clause**: Source Phase Imports of Mar 25 2026, `sec-resolveexport`, step 6.a.iii, beside ES2026 §10.4.6.8 [[Get]] of module namespace exotic objects, step 10.

**What the text says.** ResolveExport answers with a ResolvedBinding Record whose [[BindingName]] is ~source~ for `import source s from "m"; export { s };`, and InitializeEnvironment has a case for it. The proposal doesn't show the [[Get]] of a namespace.

**The problem.** [[Get]] has two cases, a [[BindingName]] that is ~namespace~ and one that is a String. With ~source~ it goes on with the second one, and asks the environment of the module for a binding that has no name.

**A program.** `b.mjs` has `import source s from "./m.wasm"; export { s };`.

```js
import * as ns from "./b.mjs";
console.log(Object.prototype.toString.call(ns.s));
```

**What engines do.** Node 26.15.1 prints `[object WebAssembly.Module]`; it was run on Dec 31 2026. test262 asks for the object, too (`language/module-code/source-phase-import`).

**What the transcription does.** [[Get]] has a case more (`corrections.txt` of `source-phase-imports`, `source-of-a-namespace`): the value is the [[ModuleSource]] of the module, and a *ReferenceError* is thrown when that is ~empty~. Those are the steps that test262 quotes for it. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-source-phase-imports were not searched for this.
