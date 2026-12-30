# `pmin`, `pmax` and the relaxed minimum and maximum keep a NaN as it is, and one sentence of WebAssembly's numerics says otherwise

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` lines 1047 and 1048 (“NaN Propagation”), and lines 1760, 1761, 1776 and 1777, `\fpmin_N` and `\fpmax_N`.

**What the text says.** Of the NaNs that an operator gives: “When the result of a floating-point operator other than `fneg`, `fabs`, or `fcopysign` is a NaN, then its sign is non-deterministic and the payload is computed as follows”. And of the two operators:

```
\fpmin_N(z_1, z_2) = z_2    (if \flt_N(z_2, z_1) = 1)
\fpmin_N(z_1, z_2) = z_1    (otherwise)
```

**The problem.** `\flt_N` is 0 when one of the two is a NaN, so by the formula the result is `z_1` as it is, with its sign and its payload. By the sentence it could be a NaN with the other sign, or another payload.

The same goes for `\frelaxedmin_N` and `\frelaxedmax_N` where an operand is a NaN (lines 2403, 2404, 2432 and 2433). The implementation chooses one of four results. The first is that of `\fmin_N` or `\fmax_N`, for which the sentence holds; the others are an operand as it is, which can be the NaN.

**A module.**

```wat
(module (func (export "f") (result i32) (i32x4.extract_lane 0 (f32x4.pmin
  (v128.const f32x4 -nan:0x200000 0 0 0) (v128.const f32x4 0 0 0 0)))))
```

**What the transcription does.** What the formulas say: the first operand, unchanged. `Wasm.Sentences.pmin_of_a_nan` proves it for every NaN, `relaxed_min_of_a_nan` says it of the relaxed ones, and `fadd_gives`, `whole_gives` and the others beside it prove the sentence for the operators that it does hold for.

**What others do.** The core suite wants the first operand, unchanged: `-nan:0x200000` for the module above (`simd_f32x4_pmin_pmax.wast`, line 5205). V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give `0xffa00000`, which is that NaN, also after 100,000 calls.

**Known elsewhere.** Nothing found about it in the issues and pull requests of WebAssembly/spec and of WebAssembly/simd, where the two operators were proposed, on Dec 29 2026, with the words `fpmin`, “pmin NaN”, “pmin sign NaN”, “pseudo-minimum NaN”, “NaN propagation pmin” and “pmin nondeterministic”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
