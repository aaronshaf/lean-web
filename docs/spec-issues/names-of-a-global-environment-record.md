# A list of names that no step keeps

**Clause**: ES2026 §9.1.1.4 Global Environment Records.

**What the text says.**

> In order to identify which bindings were explicitly created using declarations, a Global Environment Record maintains a list of the names bound using the CreateGlobalVarBinding and CreateGlobalFunctionBinding abstract operations.

**The problem.** There is no such list. Table 17 has [[ObjectRecord]], [[GlobalThisValue]] and [[DeclarativeRecord]], and neither operation notes a name.

**A program.** None can show it: nothing asks for the list.

**What the transcription does.** The fields of the table and the steps of the two operations. A binding that `eval` makes can be deleted, one of a script cannot, and that is an attribute of its property: `(0, eval)("var x = 1; function f() {}")`, then `delete globalThis.x` and `delete globalThis.f` give `true` and `true`.

**What engines do.** The same two answers in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672.

**Known elsewhere.** Not looked for yet.
