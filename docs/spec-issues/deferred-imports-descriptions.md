# Descriptions of deferred imports that their steps don't keep

**Clause**: Deferred Imports Evaluation of Dec 7 2026, `sec-GetModuleExportsList` and `sec-GatherAsynchronousTransitiveDependencies`.

**What the text says.** Under the heading of an operation, a sentence says what it does. For these two, the steps say something else.

| Operation | What its description says | What its steps do |
|---|---|---|
| GetModuleExportsList | “It returns a List whose elements are the names of the module's exports” | Not all of them: GetModuleNamespace leaves out a name that is ambiguous, and *"then"* for a deferred namespace. |
| GatherAsynchronousTransitiveDependencies | “It collects the direct post-order list of asynchronous unexecuted transitive dependencies” | Also a module with `await` that was executed and failed, and any module that is being evaluated, as the note under the steps says. |

**A program.** `a.js` has `export const x = 1, then = 2;`, `b.js` has `export const x = 2, y = 3;`, and `names.js` has `export * from "./a.js"; export * from "./b.js";`. `fails.js` has `await 0; throw new Error("failed");`, and `importer.js` imports it.

```js
import defer * as later from "./names.js";
console.log(Object.getOwnPropertyNames(later).join());
try { await import("./fails.js"); } catch {}
await import.defer("./importer.js").then(() => console.log("fulfilled"), (error) => console.log(error.message));
```

**What engines do.** By the steps it is `y`, then `failed`. JavaScriptCore 331672, which alone has the proposal, was run on Dec 31 2026 and prints `then,y`, then `fulfilled` ([deferred-imports-in-javascriptcore](deferred-imports-in-javascriptcore.md)).

**What the transcription does.** It has the steps, and the profile `test262` prints what they say.

**Known elsewhere.** The issues of tc39/proposal-defer-import-eval were not searched for this.
