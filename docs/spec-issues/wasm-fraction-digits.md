# `0.25` is 0.205 in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.1-text.values.spectec` lines 40 and 44, the grammars `Tfrac` and `Thexfrac`.

**What the text says.** The digits after the point have a value, from the first to the last:

```
grammar Tfrac : rat =
  | d:Tdigit => $(d / 10)
  | d:Tdigit "_"? p:Tfrac => $((d + p/10) / 10)
```

**The problem.** The value of the digits after the first one, `p`, is a fraction already: `5` alone is 0.5. It is divided by ten twice. `25` is (2 + 0.5 / 10) / 10, which is 0.205, and every number with two or more digits after the point has a wrong value. The hexadecimal form has the same mistake. The text before SpecTec has the same formula, `(d+p/10)/10`, which the threads proposal's copy still shows.

**A module.**

```wat
(module (func (export "f") (result f64) (f64.const 0.25)))
```

**What the transcription does.** The generated Lean has `(d + p) / 10` and `(h + p) / 16` (`corrections.txt`, `wasm-fraction-digits`). `Wasm.Test.Corrections.two_digits_are_hundredths` has 1/4 for `25`, and `two_hexadecimal_digits` 24/256 for `18`.

**What others do.** The core suite asks for the usual value: `f32.const 6.28318548202514648` has the bits 0x40c90fdb in `float_literals.wast`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 give 0.25, 0.123, and 0.09375 for `0x0.18p0`.

On Dec 29 2026 both read as an `f64` exactly those of the 813,615 texts of at most five signs out of `0`, `1`, `9`, `a`, `f`, `x`, `.`, `_`, `e`, `p`, `+`, `-`, `n`, `:` and `i` that a recognizer accepts which follows the grammars with the three corrections about numbers, and SpiderMonkey gives each the value that they give. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
