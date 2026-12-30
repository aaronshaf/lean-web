# Narrowing two vectors takes the first one twice in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` line 2277, `\VNARROW`.

**What the text says.** The lanes of both vectors are narrowed, and then joined:

```
\VNARROW… (c_1, c_2) = \lanes^{-1}(j*)
  (if i_1* = \lanes(c_1) ∧ i_2* = \lanes(c_2)
    ∧ i'_1* = \narrow(i_1)* ∧ i'_2* = \narrow(i_2)*
    ∧ j* = i'_1* ⊕ i'_1*)
```

**The problem.** `i'_2` is defined and not used, and the second operand would have no effect. The source joins `c'_1* ++ c'_2*` (`3.2-numerics.vector.spectec`, `$vnarrowop__`).

**A module.**

```wat
(module (func (export "f") (result i32)
  (i8x16.extract_lane_s 8 (i8x16.narrow_i16x8_s
    (v128.const i16x8 1 1 1 1 1 1 1 1) (v128.const i16x8 2 2 2 2 2 2 2 2)))))
```

By the document it gives 1, by the source 2.

**What the transcription does.** The generated Lean is the source's. The formula is corrected to what that says (`corrections.txt`, `wasm-narrow-second-vector`), and `Wasm.Document.vnarrowop__` proves the two the same for all shapes and vectors. `Wasm.Test.Corrections.both_vectors_are_narrowed` has the lanes of both.

**What others do.** The core suite wants the lanes of the second vector in the upper half (`simd_conversions.wast`, line 286). V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give 2 for the module.

**Known elsewhere.** Nothing found about narrowing in the issues and pull requests of WebAssembly/spec on Dec 29 2026, with the words `vnarrow` and “narrow second operand”. [#2094](https://github.com/WebAssembly/spec/issues/2094) (closed Feb 25 2026) was the same mistake in `\vextbinop`. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
