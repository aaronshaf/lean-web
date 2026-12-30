# The bits of a number, reversed, start one place too far in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` line 406, `\irev_N`; its source leaves `$irev_` to the document (`3.1-numerics.scalar.spectec`, line 204).

**What the text says.** The prose is short: “Return the bitwise reversal of i.” The formula:

```
\irev_N(i) = \ibits_N^{-1}((d^N[N-i])^{i \leq N})   (if d^N = \ibits_N(i))
```

**The problem.** The places of a sequence count from 0 (“`s[i]` denotes the i-th element of a sequence s, starting from 0”, `syntax/conventions.rst`), so `d^N` has none with the number N, which `d^N[N-i]` asks for at i = 0. And i goes from 0 to N, which is N + 1 places. The document has no such index anywhere else: `i < n` is its form, and it goes from 0. The variable i also names the number itself.

**A module.** `i8x16.bitmask` is where it can be seen, since the source gives its result with `$irev_` (`3.2-numerics.vector.spectec`, line 146):

```wat
(module (func (export "f") (result i32)
  (i8x16.bitmask (v128.const i8x16 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))
```

**What the transcription does.** The generated Lean has the bits `d^N[N-1-j]` for `j < N` (`corrections.txt`, `wasm-bit-reversal`). `Wasm.Test.Corrections.bits_are_reversed` proves for every width and number that these are the bits of the number from the last to the first.

**What others do.** The core suite wants 1 for the first lane alone (`simd_boolean.wast`, line 59). V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give 1 for the module.

**Known elsewhere.** Nothing found in the issues and pull requests of WebAssembly/spec on Dec 29 2026 with the words `irev`, “bitwise reversal” and “bit reversal”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
