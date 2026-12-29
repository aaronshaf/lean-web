# Parameters without a name have the empty name in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.2-text.types.spectec` line 165, and `6.3-text.instructions.spectec` lines 60, 115 and 120.

**What the text says.** A type use that names a type and nothing else makes a context with an entry for each parameter, and a block type may bind no names:

```
  | "(" "type" x:Ttypeidx_(I) ")" => (x, I')
    …
    -- if I' = {LOCALS (eps)^(|t_1*|)}

  | (x,I'):Ttypeuse_(I) => _IDX x
    -- if I' = {LOCALS (eps)*}
```

The document says of the second that the context “must only contain unnamed entries”.

**The problem.** An entry has the type `name?`. In brackets, `(eps)` is a name that is there and has no characters, not a name that is not there. A function with two parameters whose type is only named then has two parameters of one name, and `Idctxt_ok` refuses that. A block type with a parameter has no derivation at all: its context has an entry without a name, and the condition asks for the empty one.

The types of arrays and functions are written in the same way, `{FIELDS (eps)}`: each has one field with the empty name, instead of none. Nothing can tell, because no identifier is empty, so that stays as it is.

**A module.**

```wat
(module
  (type $t (func (param i32 i32)))
  (func (type $t))
  (func (i32.const 0) (block (param i32) (drop))))
```

**What the transcription does.** The generated Lean says `eps^(|t_1*|)`, which is no name for each, and `(id?)*` with `(if id? = eps)*` in the other three places (`corrections.txt`, `wasm-unnamed-locals`). `Wasm.Test.Corrections.counted_parameters_have_no_names` has `(type 0)` for a function of two integers.

**What others do.** The core suite has both: `(func (export "type-use-4") (type $sig-4) (i32.const 0))` in `func.wast`, whose type has three parameters, and `(block (param i32) (result i32)` in `block.wast`. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above, and refuse a block with a named parameter. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** The condition was wrong in another way before: it asked for an empty context, and since 2021 for one of unnamed entries ([#1310](https://github.com/WebAssembly/spec/issues/1310), [#1311](https://github.com/WebAssembly/spec/pull/1311)). How SpecTec reads `(eps)` is not reported, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
