# Two operations of import calls have no header

**Clause**: Deferred Imports Evaluation of Dec 7 2026, `sec-import-call-runtime-semantics-EvaluateImportCallSpecifier` and `sec-import-call-runtime-semantics-EvaluateImportCallOptions`.

**What the text says.** The two clauses have rules for |ImportCallArguments| and a heading without a result: "Runtime Semantics: EvaluateImportCallSpecifier". EvaluateImportCall uses them as "? EvaluateImportCallSpecifier of" the arguments.

**The problem.** `?` stands in front of an operation that returns a Completion Record (§5.2.4.3), and only the header of one says that it does (§5.2.4.4). Without it, a value that a rule returns is not passed to NormalCompletion, and `?` has nothing to unwrap.

**A program.**

```js
import("./a.js");
```

**What engines do.** All three evaluate the arguments, and an exception there is what the call throws.

**What the transcription does.** Both get the header that their rules ask for, "either a normal completion containing an ECMAScript language value or an abrupt completion" (`corrections.txt` of `defer-import-eval`, `import-calls-without-headers`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The issues of tc39/proposal-defer-import-eval were not searched for this.
