# A canonical NaN stays none when its width changes in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` line 1930, `\promote_{M,N}`, and line 1953, `\demote_{M,N}`.

**What the text says.** The prose: “If z is a canonical NaN, then return an element of `\nans_N{}` (i.e., a canonical NaN of size N).” The formula:

```
\promote_{M,N}(± \NAN(n)) = \nans_N{}   (if n = \canon_N)
```

**The problem.** The argument has the width M, so its payload is canonical when it is `\canon_M`. `\canon_N` is the canonical payload of the result's width. In 32 bits it is 2^22 and in 64 bits 2^51: no payload of 32 bits is 2^51, so `promote` would never see a canonical NaN; and `demote` would take a NaN of 64 bits with the payload 2^22 for one, which is not even arithmetic.

**A module.**

```wat
(module (func (export "f") (result i64)
  (i64.reinterpret_f64 (f64.promote_f32 (f32.const nan)))))
```

**What the transcription does.** The generated Lean compares with `\canon_M` in both (`corrections.txt`, `wasm-nan-width`). `Wasm.Test.Corrections.nans_keep_being_canonical` has the canonical NaN of each width, and one that is not.

**What others do.** The core suite wants `nan:canonical` for the module (`conversions.wast`, line 560) and for the other direction (line 607); after the text as written any arithmetic NaN would do. V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give `0x7ff8000000000000`, the canonical one.

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec on Dec 29 2026 with the words “promote canonical NaN”, “demote canonical NaN” and `canon_N`. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
