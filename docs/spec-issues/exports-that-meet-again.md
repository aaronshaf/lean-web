# Exports that meet again are called circular

**Clause**: ES2026 §16.2.1.7.2.1 GetExportedNames, step 3.a, and §16.2.1.7.2.2 ResolveExport, step 3.a.i and its description.

**What the text says.** Of a pair of a module and a name that is in _resolveSet_ already, the description of ResolveExport says: “an import circularity has been encountered”. Its step asserts “This is a circular import request”, and that of GetExportedNames “We've reached the starting point of an `export *` circularity”.

**The problem.** Two modules can export all of a third one, and a fourth one all of these two. Then the third one is reached twice, and nothing is circular. So both assertions are false there, and the sentence too. What the steps return is right: *null* and an empty List count for nothing, and the first way there has the names.

**A program.** `a.js` has `export const x = 1;`, `b.js` and `c.js` have `export * from "./a.js";`, and `d.js` has `export * from "./b.js"; export * from "./c.js";`.

```js
import { x } from "./d.js";
import * as d from "./d.js";
console.log(x, Object.keys(d).join());
```

**What engines do.** All three print `1 x`. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** An assertion in words is no step that runs, and a run prints the same.

**Known elsewhere.** The draft of Dec 23 2026 and the proposal Deferred Imports Evaluation have the same words. The issues of tc39/ecma262 were not searched for this.
