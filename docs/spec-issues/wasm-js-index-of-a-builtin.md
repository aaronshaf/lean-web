# A builtin of the WebAssembly JavaScript Interface has no index, and so no name

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.6 “the name of the WebAssembly function”, step 3.1, and §6 “instantiate a builtin set”, step 3.

**What the text says.** The name of an Exported Function is a number. For a function of the host, step 3.1 is

> Let _index_ be the index of the host function _funcaddr_.

and only reading the imports of a module gives a host function such an index, when it makes one of a JavaScript function: “Let _index_ be the number of external functions in _imports_. This value _index_ is known as the index of the host function _funcaddr_.”

**The problem.** A builtin is made by “create a builtin function”, which allocates a function of the host too, and right after it “instantiate a builtin set” makes its Exported Function. No step gives it an index, so nothing says what its name is.

**A program.** A module that imports a function `a.g` and then `length`, `concat` and `charCodeAt` from `wasm:js-string`, exports all four, and is compiled with `{ builtins: ["js-string"] }`; and the property `name` of the exports.

**What engines do.** SpiderMonkey 162.0.2 has the place of the builtin in its set, as the text lists them: `0 8 9 6`. V8 (Node 26.15.1) has the place among the module's imports: `0 1 2 3`. JavaScriptCore 331672 has the empty String for all four, also for the imported function. They were run on Dec 30 2026.

**What the transcription does.** A builtin has its place in its set for an index, as in SpiderMonkey: it is all that is known when its function is made. That is a choice where the text says nothing, so it stands in [open-points.md](../open-points.md) (§5.6). The case of the three engines is in [disagreements.md](../disagreements.md).

**Known elsewhere.** Nobody has looked for an issue about it yet.
