# A block without a name does not count for the labels in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.3-text.instructions.spectec` line 8, the grammar `Tlabel_`.

**What the text says.**

```
grammar Tlabel_(I) : (name?, I) =
  | eps => (eps, {LABELS eps} ++ I)
  | id:Tid => (id, {LABELS id} ++ I)                    -- if id </- I.LABELS
```

The document: “The new label entry is inserted at the *beginning* of the label list in the identifier context. This effectively shifts all existing labels up by one, mirroring the fact that control instructions are indexed relatively not absolutely.”

**The problem.** `LABELS eps` is the empty list, so a block without a name adds no entry. A name outside of it keeps its old index: in the module below, `br $l` would be `br 0`, which leaves the inner block and not the outer one. It has a derivation, with another meaning.

**A module.**

```wat
(module (func (block $l (block (br $l)))))
```

**What the transcription does.** The generated Lean adds one entry without a name (`corrections.txt`, `wasm-unnamed-labels`). `Wasm.Test.Corrections.unnamed_blocks_count` has that the label around it has the index 1 then.

**What others do.** The reference interpreter of the same commit and SpiderMonkey 162.0.2 make the same bytes of `br $l` and `br 1` there. The core suite has at least 53 branches to a named label from inside a block without a name, as in the function `checkRange` of `memory_fill.wast`, whose loop would not repeat otherwise. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
