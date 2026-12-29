# A floating-point number needs an exponent in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.1-text.values.spectec` lines 59 to 63, the grammars `Tfloat` and `Thexfloat`.

**What the text says.** Each has one production, with an exponent:

```
grammar Tfloat : rat =
  | p:Tmant ("E" | "e") s:Tsign ee:Tnum => $(p * 10^(s * ee))

grammar Thexfloat : rat =
  | "0x" p:Thexmant ("P" | "p") s:Tsign ee:Tnum => $(p * 2^(s * ee))
```

**The problem.** `f64.const 1` and `f64.const 1.5` have no derivation: only a number like `1e0` is one. The document says in its prose that floating-point values “can be represented in either decimal or hexadecimal notation”, and nothing of an exponent that has to be there. The text before SpecTec had two more productions for each, without an exponent, which the threads proposal's copy still shows: “*p*:num `.`? ⇒ *p*” and “*p*:num `.` *q*:frac ⇒ *p*+*q*”.

**A module.**

```wat
(module (func (export "f") (result f64) (f64.const 1)))
```

**What the transcription does.** The generated Lean has a production for the number alone in each grammar (`corrections.txt`, `wasm-optional-exponent`). `Wasm.Test.Corrections.exponents_can_be_left_out` has 1 for `1`.

**What others do.** The core suite is full of them, as `(f64.const 0)` in `align.wast` and `(f64.const 1.64)` in `call.wast`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 give 1, 1.5, and 1.5 for `0x1.8`. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** In 2019 an issue said that the grammar needs a point or an exponent, and the text got the productions that it had before SpecTec ([#1066](https://github.com/WebAssembly/spec/issues/1066), [#1069](https://github.com/WebAssembly/spec/pull/1069)). That the source has lost them is not reported, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
