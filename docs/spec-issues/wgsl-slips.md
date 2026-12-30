# Slips in WGSL's rules and tables

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026; the places are in the table.

Each of these places contradicts another one of the same text, or cannot be followed as it is written, and the other place says what is meant. All are read in tables, whose words the phrasebook has as they are (`subprojects/shaders/spec-data/wgsl/20261128/phrasebook.txt`), with the meaning that stands here in the last column.

| Place | What it says | Why that is a slip | What is read |
|---|---|---|---|
| §8.5.1.2, the six rows for a swizzle of a reference or a pointer | `pr: ref<AS,vecN<T,AM>> or ptr<AS,vecN<T,AM>>` | A vector has no access mode, and a reference needs one (§6.5.3). The rows of §8.5.1.3 have `ref<AS,vecN<T>,AM>` | `ref<AS,vecN<T>,AM> or ptr<AS,vecN<T>,AM>` |
| §17.11.4, the first overload of `workgroupUniformLoad` | `p : ptr<workgroup, T>` | The rule for the declaration has no parameter for the access mode, which is left out in WGSL source alone: “the access mode must not be written” (§14.3). The second overload has it | with `read_write`, which §14.3 gives the address space `workgroup` |
| §15.2.8, the rows for a pointer parameter as the root of a view | “the load rule is not invoked” for a memory view, and “the swizzle view load rule is invoked” for a swizzle view | Both rows give the parameter's own node, which is what a pointer that is not loaded from has; the pairs of rows before and after it have the same condition in both | both without a load |
| §3.8.2, the names of built-in values | no `clip_distances` | §13.3.1.1 has it | the names of the table in §13.3.1.1 |
| §3.8.5, the names of extensions | no `atomic_vec2u_min_max` | §4.1.2 has it | the names of the tables in §4.1.1 and §4.1.2 |
| §6.4.1, the enumerants for address spaces | no `immediate` | §14.3 has it, and `var<immediate>` needs it | the names of the table in §14.3 |
| §13.3.1.1, the type of `global_invocation_index` in §13.3.1.1.5 | `u32;` | no type has a semicolon | `u32` |
| §14.4.1, the row `atomic<T>` | 4 bytes, aligned to 4 | It is the only row for an atomic, and `atomic<vec2<u32>>` (§6.2.8) holds 64 bits | the row as it is for `u32` and `i32`, which §6.2.8 calls `T`, and the size and alignment of `vec2<u32>` for the other |
| §15.7.7, where `dot` is not defined over vectors of two elements | where both products are +∞, or both are −∞ | the sentence before it excludes “two operands [that] are infinites of opposite sign” | where they are of opposite sign |
| §17.5.32, the domain of `fma` | “the expressions e2 × e2 + e3” | the function is `e1 * e2 + e3` | that of `e1 * e2 + e3` |
| §17.5.5, `asinh` | “approximates `a` such that `sinh`(`y`) = `a`” | that is `sinh`, and the sentence before it says the inverse, as the rows of `acosh` and `atanh` do | `sinh(a) = y` |
| §6.6.1, the channel formats `8snorm` and `16snorm` | “v ÷ 127” and “v ÷ 32767” | The least numbers, −128 and −32768, are then below −1, and the note before the table says that the function for `8snorm` maps them to “the floating point interval [-1.0, 1.0]”. §17.10.1 has “max(v ÷ 127, -1)” for the same bits | the maximum of that and −1 |

**What runs.** The first five and the seventh are in what is generated today. The enumerant `immediate` and the last five need code that is not there yet, and this page keeps the readings for it.

**What others do.** Chromium 159.0.8154.112 does what the last column says for the pointer of `workgroupUniformLoad`, `clip_distances`, `immediate`, `fma`, `asinh`, and a texel of −128, which is −1 there (`getCompilationInfo()` and a compute shader with WebGPU on SwiftShader, Dec 30 2026). For the other rows we have not asked it, and the other browsers are not run yet.

**Known elsewhere.** All places are the same on the main branch of gpuweb/gpuweb at commit 375fd013, of Dec 28 2026. We searched its issues and pull requests by keyword on Dec 30 2026 for the second, the third, the eighth and the ninth and found none about them. For the others we have not searched.
