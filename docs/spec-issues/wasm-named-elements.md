# An element segment without `func` has no name in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.4-text.modules.spectec` lines 99 to 101, the abbreviation of `Telem_`.

**What the text says.** The word `func` can be left out where the table is:

```
grammar Telem_(I)/abbrev : (elem, idctxt) = ...
  | "(" "elem" Toffsetexpr_(I) Tlist(Tfuncidx_(I)) ")" ==
    "(" "elem" Toffsetexpr_(I) "func" Tlist(Tfuncidx_(I)) ")"
```

**The problem.** All other forms of a segment have an optional identifier after `elem`, and this one has none, so `(elem $e (i32.const 0) $f)` has no derivation. The text before SpecTec had it, which the threads proposal's copy still shows: “`(` `elem` id<sup>?</sup> `(` `offset` … `)` … `)`”.

**A module.**

```wat
(module (table 1 funcref) (func $f) (elem $e (i32.const 0) $f))
```

**What the transcription does.** The generated Lean has the optional identifier on both sides (`corrections.txt`, `wasm-named-elements`). `Wasm.Test.Corrections.short_segments_can_have_names` has such a segment for every name.

**What others do.** `elem.wast` of the core suite has `(elem $a22 (offset (i32.const 0)) $f $f)` and `(elem $a26 (i32.const 0) $f $f)`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
