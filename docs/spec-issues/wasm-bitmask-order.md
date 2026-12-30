# The first lane is the highest bit of a bit mask in WebAssembly's numerics, and the lowest in its source

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` line 2049, `\ivbitmask_N`.

**What the text says.** The prose: “Let `b^m` be the concatenation of all `b_k`. Return the result of computing `\ibits_{32}^{-1}((0)^{32-m} b^m)`.” The formula:

```
\ivbitmask_N(i^m) = \ibits_{32}^{-1}((0)^{32-m} \ilts_N(i, 0)^m)
```

**The problem.** `\ibits_N(i) = d_{N-1} … d_0`: the first bit of such a sequence is the highest one. So the first lane has the bit m - 1, and the last lane the bit 0. The source has it the other way round: it puts the lanes first, fills up with zeroes and reverses all 32 bits (`3.2-numerics.vector.spectec`, `$ivbitmaskop_`), so the first lane has the bit 0.

**A module.**

```wat
(module (func (export "f") (result i32) (i64x2.bitmask (v128.const i64x2 -1 0))))
```

By the document it gives 2, by the source 1.

**What the transcription does.** The generated Lean is the source's. The formula is corrected to what that says (`corrections.txt`, `wasm-bitmask-order`), and `Wasm.Document.ivbitmask_` proves the two the same for all vectors of each shape. `Wasm.Test.Corrections.first_lane_is_lowest` has 1 for the first lane alone.

**What others do.** The core suite wants 1 for the first lane alone (`simd_boolean.wast`, line 59). V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give 1 for the module.

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec on Dec 29 2026 with the words `ivbitmask`, “bitmask lane” and “bitmask order”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
