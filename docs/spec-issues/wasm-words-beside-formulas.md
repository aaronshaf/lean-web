# Five places in WebAssembly's numerics where the words are not the formula

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst`.

**What the text says.** Beside each formula the chapter says the same in words. In five places the words are something else:

| Lines | The words | The formula |
|---|---|---|
| 2147 and 2171, `\ivdot_N` and `\ivdotsat_N`, step 4 | the sum of `i_{1k}` and `i_{2k}`, which are lanes of the two operands | the sum of `j_1` and `j_2`, two products that stand side by side |
| 2041, `\ivbitmask_N`, step 1 | “For each `i_k` in `i^m`, let `b_k` be the result of computing `\ilts_N(i, 0)`”: of the whole sequence `i` | `\ilts_N(i, 0)^m`, of each lane |
| 1943, `\demote_{M,N}` | for a NaN that is not canonical “any NaN of size N” | `\nans_N\{+ \NAN(1)\}`, any arithmetic NaN, as the words for `\promote_{M,N}` have it (line 1924) |
| 970, the limit numbers of rounding | “the smallest power of 2 that is not exactly representable” | `2^{2^{\expon(N)-1}}`, the smallest one above 1: 2^-200 is smaller, and no number of 32 bits either |
| 60, the note on sequences | the last element of `\iadd_N(i_1^n, i_2^n)` is that of `i_1[n]` and `i_2[n]` | line 45: the one at `n-1`, as a sequence starts at 0 |

**A module.** Of the first place, which gives 15 by the formula and 8 by the words:

```wat
(module (func (export "f") (result i32) (i32x4.extract_lane 0 (i32x4.dot_i16x8_s
  (v128.const i16x8 3 0 0 0 0 0 0 0) (v128.const i16x8 5 0 0 0 0 0 0 0)))))
```

**What the transcription does.** What the formulas say. Nothing is corrected, as they are right: `Wasm.Document.ivdot_`, `ivdot_sat_` and `ivbitmask_` prove that the source says the same, `Wasm.Nans.mem_nans` has which NaNs there are, and `Wasm.Sentences.limits` says of which powers a limit is the smallest.

**What others do.** The core suite and the engines do what the formulas say. V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give 15 for the module, and for `f32.demote_f64` of `nan:0x4000000000000` the suite wants an arithmetic NaN (`conversions.wast`, line 608).

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec and Wasm-DSL/spectec on Dec 29 2026 with the words `ivdot`, “dot product prose”, `ivbitmask`, “any NaN demote”, “iadd sequence index”, “lifting vector index”, “limit number”, “smallest power of 2”, “representable limit float” and “rounding limit”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
