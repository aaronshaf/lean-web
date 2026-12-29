# Block comments with semicolons and brackets in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.0-text.lexical.spectec` lines 56 to 64, the grammars `Tblockcomment` and `Tblockchar`.

**What the text says.**

```
grammar Tblockcomment =
  | "(;" Tblockchar* ";)"

grammar Tblockchar =
  | c:Tchar       -- if c =/= ";" /\ c =/= "("
  | ";"+ c:Tchar  -- if c =/= ";" /\ c =/= ")"
  | "("+ c:Tchar  -- if c =/= ";" /\ c =/= "("
  | Tblockcomment
```

The document: “Block comments can be nested”, and the look-ahead restrictions “disambiguate the grammar such that only well-bracketed uses of block comment delimiters are allowed”.

**The problem.** Three things that the grammar does with semicolons and brackets side by side are not that:

- `(;;;)` is no comment: a semicolon needs a character after it that is no semicolon and no bracket, and the end of the comment is neither.
- `(;;(;a;);)` is no comment either: after a semicolon, the bracket that opens the inner comment is taken for a character, and the `;)` after `a` ends the outer one.
- `(;;(;)` is one, for the same reason, although the inner comment has no end.

**A module.**

```wat
(module (;;;) (;;(;a;);) )
```

**What the transcription does.** In the generated Lean a comment can end with semicolons, a semicolon can be followed by brackets, and both can stand before an inner comment (`corrections.txt`, `wasm-block-comments`). `Wasm.Test.Corrections` has derivations of the first two, and `comments_are_closed`: no comment ends with `(;)`, whatever stands before.

**What others do.** `comments.wast` of the core suite has `(;;;;;;;;;;;;;;)`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above, and say of `(;;(;)` that the comment is not closed. Both agree with a recognizer that follows the corrected grammar on each of the 597,871 texts of at most six signs, out of the nine that [wasm-nested-annotations](wasm-nested-annotations.md) names, between `(;` and `;)`, but for three where an annotation follows the comment. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
