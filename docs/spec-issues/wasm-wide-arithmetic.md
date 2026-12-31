# Slips in the proposal for wide arithmetic

**Clause**: WebAssembly's proposal for wide arithmetic at the commit of Dec 7 2026: `proposals/wide-arithmetic/Overview.md`, Binary Format, and its SpecTec source, `3.1-numerics.scalar`, `4.3-execution.instructions` and `5.3-binary.instructions`.

**What the text says.** The overview has these numbers:

```
| 0xFC 19:u32 ⇒ i64.add128
| 0xFC 20:u32 ⇒ i64.sub128
| 0xFC 21:u32 ⇒ i64.mul_wide_s
| 0xFC 22:u32 ⇒ i64.mul_wide_u
```

And the source, from which the document's grammar and rules are made:

```
| 0xFC 13:Bu32 => WIDEOP I64 ADD128
| 0xFC 14:Bu32 => WIDEOP I64 SUB128
| 0xFC 15:Bu32 => EXTWIDEOP I64 MUL_WIDE S
| 0xFC 16:Bu32 => EXTWIDEOP I64 MUL_WIDE U

def $iconcat_(Inn, N, i_1, i_2) = $ior_(N, $iextend_(N, $sizenn(Inn), U, i_1), …)

rule Step/call_ref-hostfunc-div:
  s; f; val^n (REF.FUNC_ADDR a) (CALL_REF yy)  ~>  s; f; (REF.FUNC_ADDR a) (CALL_REF yy)

rule Step_pure/wideop: …
  -- if (c_5, c_6) <- $wideop__(nt, wideop_nt, c_1, c_2, c_3, c_4)
```

**The problem.**

- **The numbers.** The two disagree, and those of the source are taken: `0xFC 13` is `elem.drop` in release 3.0, and 14 to 16 are `table.copy`, `table.grow` and `table.size`. So the grammar has two instructions for one sequence of bytes. 19 is `0x13`, so these look like hexadecimal digits that were read as decimal ones.
- **`$iextend_`** keeps the width of its number: it takes an `iN(N)` and extends the sign of its lowest bits. Here it gets a number of 64 bits where one of 128 has to be. What makes a number wider is `$extend__`, as the document's own chapter on numerics has it (`iconcat_{M,N}`).
- **`call_ref-hostfunc-div`** has lost the arguments behind the arrow, so a call of a host function that does not come back would go on without them. Release 3.0 has them.
- **`<-`** is for one of several results, and these two functions give one pair.

**What the transcription does** (`proposals.txt`, `proposal-wide-arithmetic`). It has the numbers of the overview, `$extend__`, release 3.0's rule for calls, and an equation for the pair. The theorems say what comes of it: bytes are at most one module (`Wasm.Sentences.module_is_unique`), which would be false with the source's numbers, and the results are the two halves of the sum, the difference and the product (`Wasm.Sentences.wide_addition`, `wide_subtraction`, `wide_multiplication`).

**What others do.** SpiderMonkey 162.0.2 and JavaScriptCore 331672 have the proposal on, without a flag. Both were run on Dec 31 2026 and validate a module with each of the overview's numbers:

| Bytes | Arguments, low half first | Result, low half first |
|---|---|---|
| `FC 13`, `i64.add128` | 2⁶⁴ - 1, 1 and 1, 2 | 0, 4 |
| `FC 14`, `i64.sub128` | 0, 5 and 1, 2 | -1, 2 |
| `FC 15`, `i64.mul_wide_s` | -1 and 3 | -3, -1 |
| `FC 16`, `i64.mul_wide_u` | -1 and 3 | -3, 2 |

To both, and to V8, `FC 0D` to `FC 10`, the numbers of the source, are `elem.drop`, `table.copy`, `table.grow` and `table.size`. V8 (Node 26.15.1) has no such proposal: "invalid numeric opcode: 0xfc13". The proposal's own suite is written as text and shows no numbers. That a call of the host keeps its arguments while it does not come back, no program can see ([open-points.md](../open-points.md#webassemblys-proposals)).

**Known elsewhere.** Not searched yet.
