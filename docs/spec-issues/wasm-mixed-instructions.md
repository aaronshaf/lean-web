# Folded instructions and others cannot be mixed in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.3-text.instructions.spectec` lines 19 to 24, the grammar `Tinstrs_`.

**What the text says.** A sequence of instructions is one of two:

```
grammar Tinstrs_(I)/unfolded : instr* =
  | in*:Tinstr_(I)* => in*
  | ...

grammar Tinstrs_(I)/folded : instr* = ...
  | in**:Tfoldedinstr_(I)* => $concat_(instr, in**)
```

**The problem.** Either all instructions of a sequence are folded or none is. The document says that a folded instruction “can appear anywhere a regular instruction can”.

**A module.**

```wat
(module (func (nop) nop (nop)))
```

**What the transcription does.** In the generated Lean a folded instruction or another one can each be followed by any sequence (`corrections.txt`, `wasm-mixed-instructions`). `Wasm.Test.Corrections.instructions_can_be_mixed` has the function above.

**What others do.** `token.wast` of the core suite has `(func (nop)nop)` and `(func nop(nop))`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 make three `nop` of the module above. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
