# Slips in the indices of WebAssembly's core specification

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), `document/core/appendix/`: `index-types.rst`, `index-instructions.py` and `index-rules.rst`.

**What the text says.** The indices list every type, instruction and judgement. In these rows they are not what the chapters have:

| Place | The index | The chapters |
|---|---|---|
| `index-types.rst`, line 19, the second reserved range | `0x78 .. 0x75` | `0x76 .. 0x75`: 0x78 and 0x77 are `i8` and `i16`, two rows above |
| `index-types.rst`, tag types | `typeuse` without a code, “(none)” | the binary format begins a tag type with 0x00 (`Btagtype`) |
| `index-instructions.py`, `br_on_cast`, `br_on_cast_fail` | `[t_1] → [t_1 \ t_2]` and `[t_1] → [t_2]`, and no label `l` in the names | `t* rt_1 → t* (rt_1 \ rt_2)` and `t* rt_1 → t* rt_2`: what the label takes stays below, as the rows of `br_if` and `br_on_null` have it |
| `index-instructions.py`, `call_indirect`, `return_call_indirect` | the index is an `i32` | it has the address type of the table, `at`; `table.get` has `at` in its row |
| `index-instructions.py`, `return_call`, `return_call_indirect`, `return_call_ref` | `[t_1* …] → [t_2*]` | `t_3* t_1* … → t_4*`: they are polymorphic, like `return` |
| `index-instructions.py`, `i32x4.relaxed_trunc_f64x2_s`, `…_u` | without `_zero` | `i32x4.relaxed_trunc_f64x2_s_zero`, `…_u_zero` in the text format; the rows of `trunc_sat` have it |
| `index-instructions.py`, `array.new_default` | links to the validation of `array.new` | it has a rule of its own, `valid-array.new_default` |
| `index-instructions.py`, lines 59 and 60 | a row with two rules for execution shows the first one twice | no row has two |
| `index-rules.rst`, “Typing of Runtime Constructs” and “Store Extension” | no exception instances | `⊢ exninst : OK` and `⊢ exninst_1 ⪯ exninst_2` have their rules in the appendix (`valid-exninst`, `extend-exninst`), as each other kind of instance has |

**What the transcription does.** The chapters. `Wasm.Index.codes_of_types` has the codes, and `reserved_begin_no_type` the reserved bytes. The tests `the_indices_of_the_document_are_covered` and `every_judgement_of_the_index_is_a_relation` hold every other row to the source.

**What others do.** Nothing runs an index.

**Known elsewhere.** Not searched yet.
