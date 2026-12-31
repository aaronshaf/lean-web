# Slips in the document on legacy exceptions

**Clause**: "Legacy Exception Handling" of the WebAssembly specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), `document/legacy/exceptions/core/`: `exec.rst`, `text.rst`.

**What the text says, and the problem.**

- **`exec.rst`, Stack.** The grammar of handlers has `CATCH_ALL tagidx instr*`. A clause that catches everything has no tag, as the syntax, validation and every other place say.
- **`exec.rst`, `try`.** "Let `a_i` be the tag address `F.MODULE.TAGS[x_i]`. Let `catch_i` be the catch clause (`CATCH a_i instr*`)", and the formula does the same. `throw_ref` then compares with "`F.MODULE.TAGS[x]`", so it looks an address up as if it were an index.
- **`exec.rst`, `throw_ref`, step 12.** "If the stack is empty, then: Return the exception (`REF.EXN_ADDR a`) as a result." Here `a` is the address of the tag (step 9), and the exception's is `ea`.
- **`exec.rst`, `delegate`, in the steps of `throw_ref`.** "Repeat `l` times: While the top of the stack is not a label, do: Pop the top element from the stack." Nothing in the loop pops the label, so all rounds but the first do nothing, and `delegate 1` throws where `delegate 0` does.
- **`exec.rst`, `delegate`, the formula.** The context `XB^l` around the handler has `l` labels. The nearest one is the label of the `try` itself, so the exception goes one block less far than its index says: with `delegate 1` it is still thrown inside of block 0.
- **`text.rst`, `delegate`.** The production reads a label index twice, `l:labelidx l:labelidx`, and its condition is about an identifier that it does not read: `delegate id? l:labelidx` is meant.
- **`text.rst`.** There is no folded form of `try`. The suite beside the document uses one, `(try (do …) (catch $e …))`.

**A module.** With `delegate 1`, block 0 must not see the exception:

```wat
(module (tag $e)
  (func (export "f") (result i32)
    try (result i32)
      try (result i32)
        try (result i32) (throw $e) delegate 1
      catch $e (i32.const 1) end
    catch $e (i32.const 2) end))
```

By the formula it gives 1, by what is meant 2.

**What the transcription does** (`proposals.txt`, `proposal-legacy-exceptions`). A clause keeps the index of its tag, which is looked up when something is thrown. An exception that is delegated passes the label of its `try` and as many as the index says (`Wasm.Instr.DELEGATING`). The text format reads an optional identifier and one index, and has the folded forms that the suite uses.

**What others do.** The suite (`test/legacy/exceptions/core/try_delegate.wast`) asks for what is meant. V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, run on Dec 31 2026, agree with it: the module gives 2, and 1 with `delegate 0`; `catch_all` has no tag in the binary format; two instances of one module that import different tags each catch their own; and what comes out of a call is the exception that was thrown, with its values.

Of these only SpiderMonkey's shell reads the text format. It takes `delegate` with one index, a number or an identifier, and refuses an identifier in front of it, two indices, and the folded forms. So nothing shows which of these are meant: they are in [open-points.md](../open-points.md#webassemblys-proposals).

**Known elsewhere.** Not searched yet.
