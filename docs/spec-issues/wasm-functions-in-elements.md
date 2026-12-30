# The functions of an element segment are one expression in WebAssembly's binary format

**Clause**: the source of the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), `5.4-binary.modules.spectec` lines 100 to 108, the grammar `Belem`.

**What the text says.** A segment is `ELEM reftype expr* elemmode`, with an expression for each element, and an expression is a sequence of instructions (`syntax expr = instr*`). Four of the eight forms of a segment have the indices of functions:

```
grammar Belem : elem =
  | 0:Bu32 e_o:Bexpr y*:Blist(Bfuncidx) =>
      ELEM (REF FUNC) (REF.FUNC y)* (ACTIVE 0 e_o)
  | 1:Bu32 rt:Belemkind y*:Blist(Bfuncidx) =>
      ELEM rt (REF.FUNC y)* PASSIVE
```

**The problem.** `(REF.FUNC y)*` is a sequence of instructions, so it can be one expression as well as several, and SpecTec takes it for one. The official tool's own output has it so: ``ELEM_elem(rt, [`REF.FUNC`_instr(y)*{y <- `y*`}], PASSIVE_elemmode)``, a list with one element, which has all the instructions. Read like that, a segment with two functions has one element, whose expression leaves two references. Such an expression is not valid (`Expr_ok_const`), and a segment without functions has one element that leaves none. Only a segment with exactly one function is what is meant.

**A module.** `(module (table 4 funcref) (func …) (func …) (elem (i32.const 0) func 0 1))`, in bytes:

```
00 61 73 6d 01 00 00 00  01 05 01 60 00 01 7f  03 03 02 00 00  04 04 01 70 00 04  07 05 01 01 74 01 00
09 08 01 00 41 00 0b 02 00 01  0a 0b 02 04 00 41 0b 0b 04 00 41 16 0b
```

**What the transcription does.** The reader reads the source as it is. The generated Lean is from the source with a variable for the expressions, and a premise that each is the instruction for its index: `ELEM rt e'* PASSIVE  -- (if e' = (REF.FUNC y))*` (`corrections.txt`, `wasm-functions-in-elements`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. `Wasm.Test.Corrections.each_function_is_an_element` has a segment with two functions in each of the four forms.

**What others do.** The document explains the forms with "element kind and element indices" in the place of "element type and element expressions" (`document/core/binary/modules.rst`, line 272), one for each element. The text format's abbreviation of the same thing has an expression for each index: `"func" x*:Tfuncidx_(I)* == "(" "ref" "func" ")" ("(" "ref.func" Tfuncidx_(I) ")")*` (`6.4-text.modules.spectec`). The core suite has valid modules with two and more functions in a segment (`elem.wast`, line 13). In V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 the table of the module above has both functions, and so with form 2, and with form 1 and `table.init`. Form 3 puts nothing into a table; there a module with `ref.func` for two functions is valid when the segment declares both, and not when it declares only the first.

**Known elsewhere.** Not searched yet.
