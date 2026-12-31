# A memory without an object can't grow in the WebAssembly JavaScript Interface

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.3 Memories, “refresh the memory buffer”, step 2.

**What the text says.** Immediately after an instruction `memory.grow x` that did not fail, the memory buffer of that memory's address is refreshed, and this starts with

> 1. Let _map_ be the surrounding agent's associated Memory object cache.
> 2. Assert: _map_[_memaddr_] exists.

**The problem.** A memory gets into the cache when somebody makes a `Memory` object for it: the constructor, or the exports object of an instance. A memory that a module defines and does not export has none, and neither has one that grows while the start function runs, for the exports object is made after it. The assertion fails for both.

**A program.** `(module (memory 0) (func (export "f") (param i32) (result i32) (memory.grow (local.get 0))))`, and two calls of `f(1)`.

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 return 1 and 2 for a memory of one page, and an exported memory that grows by two pages in the start function has all three pages. They were run on Dec 30 2026.

**What the transcription does.** Step 2 ends the algorithm when the cache has no such memory: there is no buffer to refresh (`spec-data/wasm-js-api/20261211/corrections.txt`, `wasm-js-memory-without-an-object`). The other caller, “grow the memory buffer”, comes from a `Memory` object or its buffer, so there it is always in the cache. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Nobody has looked for an issue about it yet.
