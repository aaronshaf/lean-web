# `80 7F` and `1.5` have no value in the form of WebAssembly's source that the official tool prints

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), `5.1-binary.values.spectec` line 16, the grammar `BsN`, and `6.1-text.values.spectec` lines 40, 44, 48 and 52, the grammars `Tfrac`, `Thexfrac`, `Tmant` and `Thexmant`; and what the official tool makes of them, `spectec/test-frontend/TEST.md`.

**What the source says.** It is right, and only the form that the tool prints is not. The value of a signed number of several bytes:

```
  | n:Bbyte i:BsN(($(N-7))) => $(2^7 * i + (n - 2^7))  -- if $(n >= 2^7 /\ N > 7)
```

**The problem.** The tool gives a sum the type of its left side, and converts the rest to that. `2^7` is a natural number, so `i` and `n - 2^7` have to be ones:

```
`%`_sN((((2 ^ 7) * (i!`%`_sN.0 : int <:> nat)) + (((n : nat <:> int) - ((2 ^ 7) : nat <:> int)) : int <:> nat)) : nat <:> int),)
```

`i` is an integer, and -1 is no natural number. So in this form no negative number of more than one byte has a value: neither -1 as `FF 7F` nor -128 as `80 7F`. The same happens to what stands after the point of a number in the text format, `$(p + q)`: `(p + (q : rat <:> nat))` has a value for `1.0` and none for `1.5`. (What the digits after the point are worth is [another matter](wasm-fraction-digits.md).)

**A module.** `(module (func (export "f") (result i32) (i32.const -128)))`, whose constant is `41 80 7F`.

**What the transcription does.** The generated Lean calculates such a sum in the larger of the two types, as the source is written: in the integers, or in the rational numbers. The printed form stays the official tool's, byte for byte. The generator lists each conversion to a smaller type that it leaves out, 30 in all with those of the document's formulas, and stops at a new one. `Wasm.Test.Conversions` proves that both ways of calculating give the same for every value that can occur, but for these five grammars: `sN_differs`, `rest_of_a_fraction` and `fraction_of_a_number`. The exponent of `1e-3`, which is converted too, is [a correction of its own](wasm-negative-exponents.md). `negative_numbers_have_several_bytes` has the two numbers above.

**What others do.** The core suite wants -1 for `FF 7F` (`binary-leb128.wast`, line 169), and has literals such as `0x1.8p+1` everywhere. V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give -1 for `FF 7F`, -128 for `80 7F` and 127 for `FF 00`. SpiderMonkey and the reference interpreter of the same commit read `1.5`.

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec and Wasm-DSL/spectec on Dec 29 2026, with the words `BsN`, `Tfrac`, `Tmant`, “signed LEB128 spectec”, “subtraction nat spectec” and “elaboration numeric conversion”. Related, and not the same: [#2332](https://github.com/WebAssembly/spec/pull/2332) (closed Nov 11 2026 without a merge) wanted the functions of the tool's interpreter to take a natural number where an integer is meant, and [#2227](https://github.com/WebAssembly/spec/issues/2227) (closed Sep 3 2026) was about another mistake of the same part of the tool. The two files of the source on the main branch (`7296ef2a`, Dec 21 2026) are the same as at our commit.
