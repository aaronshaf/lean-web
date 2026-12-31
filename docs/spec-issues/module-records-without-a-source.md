# Modules that don't say that they have no source

**Clause**: Source Phase Imports of Mar 25 2026, `sec-abstract-module-records`, the row of [[ModuleSource]], beside ES2026 §16.2.1.7.1 ParseModule, step 12, and §16.2.1.8.1 CreateDefaultExportSyntheticModule, step 3.

**What the text says.** Every Module Record has the field [[ModuleSource]], which is “~empty~ if it is not available for this module kind”.

**The problem.** The two operations of ECMA-262 that make a Module Record name each of its fields with its value, and the proposal does not show them. So their Records would have no such field, and the steps that ask whether it is ~empty~ would have nothing to ask.

**A program.**

```js
import.source("./a.js").catch((error) => console.log(error.name));
```

**What engines do.** Node 26.15.1 prints `SyntaxError`, run on Dec 31 2026: a module of JavaScript has no source.

**What the transcription does.** Both make their Record with [[ModuleSource]]: ~empty~ (`corrections.txt` of `source-phase-imports`, `module-records-without-a-source`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-source-phase-imports were not searched for this.
