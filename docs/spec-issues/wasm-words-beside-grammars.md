# Four places in WebAssembly's binary format where the words are not the grammar

**Clause**: the WebAssembly core specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), the chapter on the binary format, `document/core/binary/`.

**What the text says.** Beside the grammars, which come from the source, the chapter explains them in words. In four places these say something else:

| Place | The words | The grammar |
|---|---|---|
| `conventions.rst`, line 81, a note on `Blimits` | “a limits pair is encoded as either the byte `0x00` followed by the encoding of a `u64` value, or the byte `0x01` followed by two such encodings” | right above it there are also `0x04` and `0x05`, for 64-bit addresses |
| `instructions.rst`, lines 8 to 10 | “Each opcode is represented by a single byte […]. The only exception are structured control instructions” | 305 of the 498 productions of `Binstr` have a byte and a number behind it, as the chapter says further down for tables, aggregates, saturating truncations and vectors |
| `instructions.rst`, line 80, a note on `Bblocktype` | “Unlike any other occurrence, the type index in a block type is encoded as a positive signed integer” | the type index of a heap type is one too: `x33:Bs33 => _IDX $s33_to_u32(x33)`, and `types.rst` says so in line 44 |
| `modules.rst`, lines 66 and 395 | “Every section is optional; an omitted section is equivalent to the section being present with empty contents”; “All sections can be empty.” | the start section has a function index and the data count section a number, so they have no empty contents: where they are there, they say something |

**A module.** Of the last place: a start section without contents, `00 61 73 6d 01 00 00 00 08 00`. By the words it is the same as none, and by the grammar it is malformed.

**What the transcription does.** What the grammars say. Nothing is corrected, as they are right. `Wasm.Sentences.flags_of_limits` has all four bytes of limits, `Wasm.Sentences.omitted_sections` says of sections with a list that a missing one is one with an empty list, and `Wasm.Sentences.sections_with_one_value` that the other two are never empty.

**What others do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 do what the grammars say: they take a memory with `0x04` and `0x05`, read a heap type's index as a signed number, and refuse a start section and a data count section without contents.

**Known elsewhere.** Not searched yet.
