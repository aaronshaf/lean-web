# The product of two Q15 numbers takes them without their signs in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` line 934, `\iq15mulrsats_N`.

**What the text says.** The source leaves `$iq15mulr_sat_` to the document. Its prose repeats the formula (“Return the whose signed interpretation is the result of …”):

```
\iq15mulrsats_N(i_1, i_2) = \signed_N^{-1}(\sats_N(\ishrs_N(i_1 \cdot i_2 + 2^{14}, 15)))
```

**The problem.** An `i_1` is a number from 0 to 2^N - 1, and nothing says that it is read with its sign. The operator is for signed numbers, as its name `s` and `\sats_N` say, and all others like it have `\signed_N(i_1)`. For N = 16 the product also needs 31 bits, and `\ishrs_N` takes a number of 16. And the result of a shift is a number without a sign, which `\sats_N` would cut off at 2^15 - 1.

**A module.** -0.5 times -0.5, as numbers with 15 bits after the point:

```wat
(module (func (export "f") (result i32)
  (i16x8.extract_lane_s 0 (i16x8.q15mulr_sat_s
    (v128.const i16x8 -16384 0 0 0 0 0 0 0) (v128.const i16x8 -16384 0 0 0 0 0 0 0)))))
```

**What the transcription does.** The generated Lean multiplies the signed interpretations and shifts in 2N bits, whose result it reads with its sign (`corrections.txt`, `wasm-q15-product`). `Wasm.Test.Corrections.products_have_a_sign` has 0.25 for the module, -0.25 for -0.5 times 0.5, and the largest number for -1 times -1.

**What others do.** The core suite wants 8192, which is 0.25, for the module (`simd_i16x8_q15mulr_sat_s.wast`, line 37), and 32767 for -32768 times -32768 (line 64). V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give 8192.

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec on Dec 29 2026 with the words `q15mulr`, `iq15mulrsat` and `Q15`. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
