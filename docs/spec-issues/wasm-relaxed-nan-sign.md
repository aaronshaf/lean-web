# The relaxed minimum and maximum can give a NaN without a sign in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` lines 2403 and 2404, `\frelaxedmin_N`, and lines 2432 and 2433, `\frelaxedmax_N`; the prose above them has the same.

**What the text says.** One of the four results that an implementation can choose between, where an operand is a NaN, is that NaN:

```
\frelaxedmin_N(± \NAN(n), z_2) = \relaxed(R)[ \fmin_N(± \NAN(n), z_2), \NAN(n), z_2, z_2 ]
```

**The problem.** `\NAN(n)` is a magnitude, and no floating-point number: “Every value has a *sign* and a *magnitude*” (`syntax/values.rst`). The prose has the same, and does not say which sign it has.

**A module.**

```wat
(module (func (export "f") (result i32)
  (i32x4.extract_lane 0 (f32x4.relaxed_min
    (v128.const f32x4 1 1 1 1) (v128.const f32x4 -nan -nan -nan -nan)))))
```

**What the transcription does.** In the generated Lean the result is the operand with its sign, `± \NAN(n)` (`corrections.txt`, `wasm-relaxed-nan-sign`). `Wasm.Test.Corrections.relaxed_nans_have_a_sign` proves it for every payload.

**What others do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give the second operand wherever one is a NaN, on x86-64, with its sign and its payload: `0xffc00000` for the module. The core suite does not say which sign: `relaxed_min_max.wast`, line 27, has `nan:canonical`, which stands for both.

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec on Dec 29 2026 with the words `relaxed_min NaN`, `frelaxedmin` and “relaxed min max sign”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
