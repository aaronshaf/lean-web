# Import Text asks an operation that no text has

**Clause**: Import Text of Dec 1 2026, `sec-HostLoadImportedModule`, the list of what a host must do, its second item.

**What the text says.** A host gives the same module again when it is asked with the same specifier and the same attributes. Whether two lists of attributes are the same is asked of ImportAttributesEqual.

**The problem.** Neither the proposal nor ES2026 nor the draft of Dec 23 2026 has an operation with this name. ES2026 asks ModuleRequestsEqual (§16.2.1.3.1) of the two requests, which compares the specifiers and the attributes. The proposal shows the clause as it was before that.

**A program.**

```js
import a from "./a.txt" with { type: "text" };
import b from "./a.txt" with { type: "text" };
console.log(a === b);
```

**What engines do.** Nothing can be seen of it: a String is equal to another one with the same text.

**What the transcription does.** The test host goes by the file and its type, which is the only attribute that it takes (`Host.Test.loadModule`), so requests with the same specifier and the same attributes get the same module.

**Known elsewhere.** The issues of tc39/proposal-import-text were not searched for this.
