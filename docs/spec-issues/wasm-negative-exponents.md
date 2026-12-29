# `1e-3` has no value in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.1-text.values.spectec` lines 60 and 63, the grammars `Tfloat` and `Thexfloat`.

**What the text says.** The sign of the exponent is a factor of it:

```
grammar Tfloat : rat =
  | p:Tmant ("E" | "e") s:Tsign ee:Tnum => $(p * 10^(s * ee))
```

**The problem.** In SpecTec a power has a natural number as its exponent. The official tool writes the conversion out: `(10 ^ ((s * (ee : nat <:> int)) : int <:> nat))`. For a negative exponent it has no value, and so the literal has none. The document has a real power in mind.

**A module.**

```wat
(module (func (export "f") (result f64) (f64.const 1e-3)))
```

**What the transcription does.** The generated Lean has two productions in the place of each, one with the sign +1 that multiplies by `10^ee` and one with -1 that divides by it (`corrections.txt`, `wasm-negative-exponents`). `Wasm.Test.Corrections.exponents_can_be_negative` has 1/1000 for `1e-3`.

**What others do.** The core suite has them, as `f32.const 1.4013e-45` in `float_literals.wast`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 give 0.001 for `1e-3` and 0.75 for `0x1.8p-1`. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
