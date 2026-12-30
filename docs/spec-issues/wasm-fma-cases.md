# A fused multiply-add of an infinity or of a zero has no result in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` lines 1281 to 1299, `\fma_N`.

**What the text says.** The clauses of `\fma_N` for infinities give NaNs, those for zeroes are about three zeroes, and everything else is `\ieee_N(z_1 \cdot z_2 + z_3)`, computed with rational numbers.

**The problem.** Several operands have no clause, or one that cannot compute them:

- **Zero times an infinity.** The formula has `\fma_N(±∞, ±0, z_3)`, and not the other order. The prose has both: “if either z_1 or z_2 is a zero and the other is an infinity”.
- **An infinite product with a number added, and a number to which an infinity is added.** Neither the prose nor the formula has them: 2 · ∞ + 1 comes to the last clause, and ∞ is no rational number.
- **A product that is -0, and -0 added.** `-0 · 2 + -0` comes to the last clause, where it is the number 0, and `\ieee_N(0)` is +0. The clauses of `\fmul_N` and `\fadd_N` say -0 for the two steps, and the document says that `\fma` “is the same as *fusedMultiplyAdd* defined by IEEE 754”, where the sum of two zeroes with one sign has that sign.

**A module.**

```wat
(module (func (export "f") (result i32)
  (i32x4.extract_lane 0 (f32x4.relaxed_madd
    (v128.const f32x4 inf 0 0 0) (v128.const f32x4 2 0 0 0) (v128.const f32x4 1 0 0 0)))))
```

**What the transcription does.** The generated Lean has the missing clauses, each with the result that `\fmul_N` and `\fadd_N` have for it (`corrections.txt`, `wasm-fma-cases`). `Wasm.Test.Corrections.zero_times_infinity`, `products_can_be_infinite` and `zeroes_keep_their_sign` have one of each kind.

**What others do.** The core suite does not have these operands. V8 (Node 26.15.1) and SpiderMonkey 162.0.2, which round once, and JavaScriptCore 331672, which rounds twice, agree with each other and with the generated Lean on all 16 that we tried: `0 · ∞ + 1` is a NaN in both orders and with every sign, the module gives `0x7f800000`, which is ∞, `2 · 3 - ∞` is -∞, and `-0 · 5 + -0`, `0 · -5 + -0` and `-2 · 0 + -0` are -0.

**Known elsewhere.** Related, and not the same: [#2309](https://github.com/WebAssembly/spec/pull/2309) (merged) repaired the prose of `\fma` and says that “these changes leave the formal equations unchanged”; [#2300](https://github.com/WebAssembly/spec/issues/2300) and [#2308](https://github.com/WebAssembly/spec/pull/2308) are about the zeroes of `\fmul`. We found nothing about these operands of `\fma` in the issues and pull requests of WebAssembly/spec on Dec 29 2026, with the words `fma`, “relaxed_madd infinity” and “fused multiply-add zero”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
