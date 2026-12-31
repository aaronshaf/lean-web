# ModuleRequestsEqual has another name

**Clause**: Deferred Imports Evaluation of Dec 7 2026, `sec-ModuleRequestsKeyEqual`, beside ES2026 §16.2.1.7.1.2 InnerModuleLoading, step 2.d.ii, and §16.2.1.9 GetImportedModule, step 1.

**What the text says.** The proposal calls the operation ModuleRequestsKeyEqual, for it does not look at the phase of a request: a module that is imported with `defer` and without is the same one.

**The problem.** Two operations of ES2026 call it by its old name, and the proposal does not show them. So they would call what is no longer there.

**A program.**

```js
import defer * as a from "./a.js";
import * as b from "./a.js";
```

**What engines do.** JavaScriptCore, which has the proposal, loads the file once.

**What the transcription does.** The two steps call ModuleRequestsKeyEqual (`corrections.txt` of `defer-import-eval`, `another-name-for-module-requests-equal`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-defer-import-eval were not searched for this.
