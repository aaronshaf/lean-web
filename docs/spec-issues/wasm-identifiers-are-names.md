# Two variables without a type in the text format of WebAssembly

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), `6.1-text.values.spectec` to `6.4-text.modules.spectec`: the variable `id` in every production that binds an identifier, and `field` in the rule `Idctxt_ok`.

**What the text says.** A production binds an optional identifier, and its context has the optional name:

```
grammar Tmem_(I) : (mem, idctxt) =
  | "(" "memory" id?:Tid? mt:Tmemtype_(I) ")" => (MEMORY mt, {MEMS (id?)})
```

The document explains the context: “Unnamed indices are associated with empty (`eps`) entries in these lists.”

**The problem.** Nothing declares a type for `id`. SpecTec finds one from its use then. `Tid` gives a `name`, which is a sequence of characters, so `id?` is read as a sequence of at most one *character*, and `id` as a character. The official tool's own output has it so: ``(`%`_name(lift(id?)))``. An identifier is there in every declaration then, with one character or none: `(memory 1)` has no derivation, because no identifier has the empty string, and `(memory $mem 1)` has none, because its name has three characters.

The same happens to `field` in the rule for well-formed contexts, `if field** = I.FIELDS`. As it is read, a context has the fields of exactly one type. The lane that read our transcription proved three things of the rule as it is written, on Dec 29 2026: that `I.FIELDS.length = 1` follows from `Idctxt_ok I` (`fields_of_one_type`), that the context of `(module)` is not well-formed (`no_empty_module`), and that no context of a function's parameters is (`no_context_of_parameters`). The repository does not have these proofs, since its rule is the corrected one.

**A module.**

```wat
(module (func) (func $foo))
```

**What the transcription does.** The reader reads the source as it is. The generated Lean is from the source with two more lines, `var id : name` and `var field : name?` (`corrections.txt`, `wasm-identifiers-are-names`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. `Wasm.Test.Corrections` has the memory without a name, the empty context, and that a name can be a field of two types and not twice of one.

**What others do.** Nearly every module of the core suite has a declaration without a name or with a longer one. The reference interpreter of the same commit and SpiderMonkey 162.0.2 read the module above and two types with a field of one name, and refuse a type that has one twice. V8 and JavaScriptCore have no parser of the text format.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of WebAssembly/spec on Dec 29 2026, and the source on its main branch is the same that day.
