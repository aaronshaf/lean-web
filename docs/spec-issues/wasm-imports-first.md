# Whether the imports come first has two answers in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.4-text.modules.spectec` lines 314 to 319, the function `$ordered`.

**What the text says.**

```
def $ordered(decl*) = true  -- if $importsd(decl*) = eps
def $ordered(decl_1* import decl_2*) =
  $importsd(decl_1*) = eps /\ $tagsd(decl_1*) = eps /\
  $globalsd(decl_1*) = eps /\ $memsd(decl_1*) = eps /\
  $tablesd(decl_1*) = eps /\ $funcsd(decl_1*) = eps
```

The document: “The auxiliary predicate `$ordered` checks that no imports occur after the first definition of a tag, global, memory, table, or function in a sequence of declarations”.

**The problem.** Where there are two imports, the second clause can be about either of them. For the first it says true if nothing is defined before it, and for the second false, because an import is before it. And it only looks at what is before the import that it picks, so an import after a function is accepted when another import comes first. The lane that read our transcription proved both of the function as it is written, on Dec 29 2026: that two imports are ordered and not ordered (`ordered_twice`), and that an import, a function and an import are ordered (`ordered_after`). The repository does not have these proofs, since its function is the corrected one.

**Two modules.** The first is right, and the second is not:

```wat
(module (import "a" "b" (func)) (import "a" "c" (func)))
(module (import "a" "b" (func)) (func) (import "a" "c" (func)))
```

**What the transcription does.** The generated function goes over imports, types, segments, the start function and exports, and is false where something else comes and an import follows (`corrections.txt`, `wasm-imports-first`). `Wasm.Test.Corrections.imports_come_first` proves for all declarations that it has exactly one answer, the one that the document describes.

**What others do.** The core suite has many modules with several imports, and `imports.wast` has every order that is refused, from line 676 on, with “import after function” and so on. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the first module and refuse the second. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
