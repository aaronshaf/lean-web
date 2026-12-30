# What a relaxed truncation gives out of range is not said in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` lines 2482 and 2505, `\relaxedtrunc^u_{M,N}` and `\relaxedtrunc^s_{M,N}`; and its source, `3.1-numerics.scalar.spectec`, `$relaxed_trunc__`, and `3.2-numerics.vector.spectec`, `$lcvtop__`.

**What the text says.** For a NaN and for a number out of range an implementation chooses between two results:

```
\relaxedtrunc^s_{M,N}(z) = \relaxed(R)[ \truncsats_{M,N}(z), \mathbf{R} ]
```

**The problem.** Nothing says what `\mathbf{R}` is. And the source gives the function the type `iN(N')?`, one result or none, which cannot be a set.

**What was meant.** There were fixed values, -2^{N-1} and 2^N - 1, until [#1906](https://github.com/WebAssembly/spec/issues/1906) (May 2025) put `\mathbf{R}` in their place and took the tests away, among them the one that two equal calls give the same. [#2269](https://github.com/WebAssembly/spec/issues/2269) (closed Oct 9 2026) asks what the symbol is. An editor answers that it is the set of the real numbers, so any number of the type.

**What stays open: whether two calls can differ.** The notes of the text say of both operators: “Relaxed signed truncation is non-deterministic for NaNs and out-of-range values” (line 2509), so each execution can give another number. The same answer in #2269 says that the operator is not of that kind, but depends on the implementation: by that reading an implementation has one number for each operand, for as long as a program runs. The text that was published says the first, and nothing in it says the second. An engine whose answer changes during a run does as the text says, and departs by the editor's reading; JavaScriptCore is one.

**A module.**

```wat
(module (func (export "f") (result i32)
  (i32x4.extract_lane 0 (i32x4.relaxed_trunc_f32x4_s (v128.const f32x4 nan nan nan nan)))))
```

**What the transcription does.** In the generated Lean the second choice is every number of the result's type, and each execution can give another one; the function has a sequence of results, as the ones for floating-point numbers have (`corrections.txt`, `wasm-relaxed-truncation`). In the deterministic profile it is the first choice, that of `\truncsats`. `Wasm.Test.Corrections.relaxed_truncation` has both for every NaN, and `Wasm.Sentences.relaxed_trunc_depends` says that where `trunc` has a result nothing depends on the choice.

**What others do.** On x86-64, for `i32x4.relaxed_trunc_f32x4_s`: V8 (Node 26.15.1) and SpiderMonkey 162.0.2 give `0x80000000` for every NaN and every number out of range. JavaScriptCore 331672 does the same at first, and what `i32x4.trunc_sat_f32x4_s` gives once it has optimized the function, so 0 for the module. For numbers without a sign the three differ more: of 2^40 V8 gives `0xffffffff`, SpiderMonkey 0 and JavaScriptCore `0x80000000`. The core suite has no such operands any more. `tests/profiles/wasm/relaxed-trunc-later.js` has what each engine gives, once and after many calls, and [disagreements.md](../disagreements.md) the row for it.

**Known elsewhere.** Both issues above; the text is the same on the main branch.
