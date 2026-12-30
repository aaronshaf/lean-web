# Truncating a negative number gives no value of its type in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` line 1867, `\truncs_{M,N}`, and line 1911, `\truncsats_{M,N}`.

**What the text says.**

```
\truncs_{M,N}(±q)    = \truncz(±q)   (if -2^{N-1} - 1 < \truncz(±q) < 2^{N-1})
\truncsats_{M,N}(-∞) = -2^{N-1}
```

**The problem.** Both give an `iN(N)`, a number from 0 to 2^N - 1, and these can be negative. The other clause of `\truncsats` has what is missing: “return the value whose signed interpretation is `\sats_N(\trunc(z))`”, `\signed_N^{-1}(…)`. So have all other operators with signed results.

**A module.**

```wat
(module (func (export "f") (result i32) (i32.trunc_f32_s (f32.const -1.5))))
```

**What the transcription does.** The generated Lean gives the number whose signed interpretation that is (`corrections.txt`, `wasm-signed-truncation`). `Wasm.Test.Corrections.truncated_numbers_have_a_sign` has 2^32 - 2 for -2, and 2^31 for -∞.

**What others do.** The core suite wants -1 for the module (`conversions.wast`, line 73) and 0x80000000 for -∞ (line 282). V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give both.

**Known elsewhere.** Nothing found about either in the issues and pull requests of WebAssembly/spec on Dec 29 2026, with the words `truncs`, “trunc_sat signed” and “inverse signed trunc”. [#742](https://github.com/WebAssembly/spec/issues/742) (2018, closed) was the same mistake in the signed division. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
