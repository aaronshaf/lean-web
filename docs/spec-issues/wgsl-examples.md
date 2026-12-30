# Examples of WGSL that are no modules

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, the examples in the table.

126 examples of the text are written in WGSL. Each is given to the type checker, and it is a module, or is refused for the reason that the text gives for it, or is only a part of a module. These are refused though the text says nothing of it, or for another reason than the text gives:

| Example | What it does | The rule |
|---|---|---|
| §6.5.9, the only one | Two declarations `let p_m_col2` in one function | §5: “Two declarations in the same WGSL source program must not simultaneously: introduce the same identifier name, and have the same end-of-scope.” |
| §9.2.1, the only one | `let uv_x_ptr: ptr<function,f32> = &uv.x;` where `uv` is a vector | §8.14: “It is a shader-creation error if r is a reference to a vector component.” |
| §9.2.3, the second one | `var<storage> buf: BufferContents;` with an atomic in the structure | §6.2.8: “Atomic types may only be instantiated by variables in the workgroup address space or by storage buffer variables with a read_write access mode.” |
| §11.4.1.2, the only one | `let a = f6(&x);`, which the text calls invalid for an alias, where `f6` returns nothing | §8.11: “A function call expression executes a function call where the called function has a return type.” |
| §13.3.1.3, the first and the second one | Functions with a return type and no `return`, with a comment in its place | §9.7.1: “If the function has a return type, the behavior of its body must be {Return}.” |
| §17.7.3, the only one | `textureGatherCompare` with a `sampler` | §17.7.3 itself: the parameter is a `sampler_comparison` |
| §17.8.5, the only one | The name `__atomic_compare_exchange_result` | §3.7: “An identifier must not start with `__` (two underscores, `U+005F` followed by `U+005F`).” |
| §17.14.3, the only one | Two buffers with the same group and binding, both used by the entry point | §13.3.2: “Two different resource variables in a shader must not have the same group and binding values, when considered as a pair.” |

**What runs.** The rules. `Shaders.Test.Wgsl.Check.examples_are_checked` has all examples that are refused, with the reasons.

**What others do.** Not run yet. The browsers' answers come with spec 067's profiles.

**Known elsewhere.** Not searched yet.
