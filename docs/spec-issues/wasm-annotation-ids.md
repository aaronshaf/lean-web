# An annotation with an empty id in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.0-text.lexical.spectec`, the grammar `Tannotid`.

**What the text says.**

```
grammar Tannotid =
  | Tidchar+ | Tname
```

**The problem.** `Tname` derives the empty string, so `(@"")` is an annotation. For the identifiers `$"…"`, which have the same two forms, the source has a condition: `| "$" c*:Tname => c*    -- if |c*| > 0`.

**A module.**

```wat
(module (@"") )
```

**What the transcription does.** The generated Lean asks the same of an annotation's id as of an identifier (`corrections.txt`, `wasm-annotation-ids`). `Wasm.Test.Corrections.ids_are_not_empty` has that `""` is none.

**What others do.** `annotations.wast` of the core suite, line 76, wants `(@"")` refused as malformed, with “empty annotation id”. The reference interpreter of the same commit and SpiderMonkey 162.0.2 refuse it with the same words. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
