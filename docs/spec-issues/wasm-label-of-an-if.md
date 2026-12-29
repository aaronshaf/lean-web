# The label of an `if` without an `else` is unknown in it, in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.3-text.instructions.spectec` lines 89 and 90, the abbreviation of `Tblockinstr_`.

**What the text says.** An `if` whose `else` is left out stands for one with an empty `else`:

```
grammar Tblockinstr_(I)/abbrev : instr = ...
  | "if" Tlabel_(I) Tblocktype_(I) Tinstrs_(I) "end" Tid? ==
    "if" Tlabel_(I) Tblocktype_(I) Tinstrs_(I) "else" "end" Tid?
```

**The problem.** The instructions are read with the context `I`, which does not have the label of the `if`. The rule for the whole `if` reads them with `I'`, which has it. The two only fit where no label is meant, so `br $l` in such an `if` has no derivation. The abbreviations for folded blocks have `Tinstrs_(I')`.

**A module.**

```wat
(module (func (i32.const 1) if $l br $l end))
```

**What the transcription does.** The generated Lean has `I'` on both sides (`corrections.txt`, `wasm-label-of-an-if`). `Wasm.Test.Corrections.if_has_its_label` has `if $l br $l end` for every label that is not taken.

**What others do.** The function `if` of `labels.wast` in the core suite branches to the label of an `if` without an `else`, in the folded form. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above, with `br 0`. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
