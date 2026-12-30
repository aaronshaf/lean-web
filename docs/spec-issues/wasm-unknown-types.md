# A module that uses an unknown type cannot be read in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026, `6.2-text.types.spectec` lines 161 to 171, the grammar `Ttypeuse_`, `6.1-text.values.spectec` line 193, the grammar `Tfieldidx__`, and `6.4-text.modules.spectec` lines 46 to 51, the grammar `Tfunc_`.

**What the text says.** A type use looks its type up, to know how many parameters it has, and a field's index looks up the names of the fields:

```
  | "(" "type" x:Ttypeidx_(I) ")" => (x, I')
    -- if I.TYPEDEFS[x] = _DEF (REC st*) i
    …

grammar Tfieldidx__(I, x : idx) : fieldidx = Tidx_(I.FIELDS[x])
```

**The problem.** Where there is no type `x`, the look-up has no value, and the type use has no derivation. The same happens where the type is a structure or an array. The text is no module then: it is malformed. An index that is only a number needs no look-up anywhere else in the text format, and what is wrong with it is found in validation.

**A module.**

```wat
(module (func (type 4)))
```

**What the transcription does.** In the generated Lean a type use of a type that is not there, or that is no function type, has its index and an empty context (`corrections.txt`, `wasm-unknown-types`). An index of a field can be a number where the type is not there. With parameters or results beside it, such a type use has no derivation, as before: there is nothing to compare them with. Neither has a function of such a type with a local that has a name, since which index it has depends on the number of parameters. The source has no word for that, so the correction adds a function, `$has_functype`, and a condition with it. `Wasm.Test.Corrections` has a derivation of the module's type use, `unknown_types_can_be_used`, of `struct.get 0 0` without a type, `fields_of_unknown_types`, `unknown_types_have_no_parameters`, `unknown_types_can_have_locals`, and `named_locals_need_a_function_type`, which holds for every context.

**What others do.** The core suite has 11 modules with a type use of an unknown type, and wants them invalid and not malformed, with “unknown type”: in `func.wast`, `func_ptrs.wast`, `call_indirect.wast`, `return_call_indirect.wast` and `imports.wast`. Of `(func (type 2) (param i32))` with no type 2 it wants that it is malformed (`func.wast`, line 447). The reference interpreter of the same commit and SpiderMonkey 162.0.2 do the same, also for a type that is no function type and for `struct.get`, which the suite has no module for: what has only an index is read and is not valid, but for a function with a local that has a name, and what has parameters or results beside it is refused.

They differ in that one case. `(func (type 4) (local $x i32))` needs the number of parameters to say which index `$x` has. The interpreter refuses to read it, as the source does, and so does the transcription. SpiderMonkey reads it, with the index 0, and says that the module is not valid. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
