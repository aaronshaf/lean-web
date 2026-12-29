# A type use only names final types in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.2-text.types.spectec` lines 161 to 171, the grammar `Ttypeuse_`.

**What the text says.** A type use with an index looks its function type up:

```
  | "(" "type" x:Ttypeidx_(I) ")" => (x, I')
    -- if I.TYPEDEFS[x] = _DEF (REC st*) i
    -- if st*[i] = SUB FINAL (FUNC t_1* -> t_2*)
```

**The problem.** `SUB FINAL (FUNC …)` is a type that is final and has no supertype. A type that others can extend, or that extends one, cannot be named in a type use then. The document says that a type use “is a reference to a type definition”, and asks for a final type only where the index is left out and has to be found.

**A module.**

```wat
(module (type $t (sub (func))) (func (type $t)))
```

**What the transcription does.** In the generated Lean the two rules with an index take any function type (`corrections.txt`, `wasm-any-function-type`). The rule without one stays as it is. `Wasm.Test.Corrections.open_types_can_be_used` has the type above.

**What others do.** `type-subtyping.wast` of the core suite has such modules, which have to be valid: in the one from line 124 on, `$g2` is `(sub $f2 (func))`, and `(func $g (type $g2))` uses it. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
