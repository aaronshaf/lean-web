# Every operation would give one NaN only in WebAssembly's numerics

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on numerics, `document/core/exec/numerics.rst` lines 1060 to 1064, `\nans_N`.

**What the text says.** Which NaNs an operator can give is a set with three clauses. The mark in front of the last two says that the deterministic profile does not have them:

```
                 \nans_N{z*} = { + \NAN(\canon_N) }
   [not in DET]  \nans_N{z*} = { + \NAN(n), - \NAN(n) | n = \canon_N }      (if ∀ ± \NAN(n) ∈ z*, n = \canon_N)
   [not in DET]  \nans_N{z*} = { + \NAN(n), - \NAN(n) | n ≥ \canon_N }      (if ∃ ± \NAN(n) ∈ z*, n ≠ \canon_N)
```

**The problem.** At the start of the chapter: “each operator is defined by equational clauses that apply in decreasing order of precedence. That is, the first clause that is applicable to the given arguments defines the result.” The first clause has no condition and no mark, so it always applies, and the other two never do. The prose says otherwise: the sign of a NaN “is non-deterministic”, and only “in the deterministic profile, only positive canonical NaN outputs are produced”. For relaxed operations, whose formula is the only other one with such a mark, the marked clause comes first (line 2334).

**A module.**

```wat
(module (func (export "f") (result i32)
  (i32.reinterpret_f32 (f32.add (f32.const -nan) (f32.const 1)))))
```

**What the transcription does.** In the generated Lean the clause of the deterministic profile is the last one (`corrections.txt`, `wasm-nan-order`). `Wasm.Test.Corrections.nans_are_several` shows a NaN with a minus sign, and one with another payload; `Wasm.Nans.mem_nans` says which there are for all arguments.

**What others do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give `0xffc00000`, a NaN with a minus sign, on x86-64. The core suite allows either sign: `nan:canonical` and `nan:arithmetic` stand for both, as in `f32.wast`, line 52.

**Known elsewhere.** Related, and not the same: [#2265](https://github.com/WebAssembly/spec/issues/2265) (closed Oct 5) reported that a condition of `\nans_N` and the sentence about the deterministic profile were not right any more, and [#2273](https://github.com/WebAssembly/spec/pull/2273) (merged Oct 9) repaired both; it left the clause of the deterministic profile the first one. We found nothing about the order in the issues and pull requests of WebAssembly/spec on Dec 29 2026, with the words `nans_N`, “NaN propagation deterministic” and “deterministic profile NaN”. The file on the main branch (`7296ef2a`, Dec 21 2026) is the same as at our commit.
