# Places in WebGPU's rendering that cannot be followed as written

**Clause**: WebGPU, the Candidate Recommendation Draft of Nov 16 2026, §10.3.6 and §23.2, by row.

**What the text says, and the problem.**

| | Place | What it says | The problem | What is read |
|---|---|---|---|---|
| 1 | §23.2.5.4, multisampling | “Each pixel is associated with descriptor.multisample.count locations, which are implementation-defined.” | §23.2.5: “Implementations must use the standard sample pattern for the given multisample.count when performing rasterization.” | The standard pattern |
| 2 | §23.2.1, `fetch index` | It is out of bounds “If state.[[index_buffer_offset]] + \|i + 1\| × indexSize > state.[[index_buffer_size]]” | The size is that of the part that is set, from the offset on (`setIndexBuffer`, §17.2.1), so the offset is counted twice, and the last indices of a buffer that is set with an offset would be lost | The offset is no part of the sum |
| 3 | §23.2.3, primitive restart | “the vertexIndexList is split into sub-lists using the maximum value of desc.stripIndexFormat as a separator” | `resolve indices` has added `baseVertex` to the numbers of the list before, so a 65535 of the buffer is another number there | The numbers of the buffer are compared, before `baseVertex` is added |
| 4 | §10.3.6, biased fragment depth | “Let r be the minimum positive representable value > 0 in the format converted to a 32-bit float”, and for a floating point format “`2^(exp(max depth in primitive) - r)`” | With this r, some 2⁻¹⁴⁹, the power is that of the exponent alone, and a bias of 1 would be as large as the depth | r is the number of bits of the fraction, 23, so that a bias of 1 is a unit in the last place of the depth |
| 5 | §23.2.7, the depth of a fragment | “If _pipeline_.[[writesDepth]] is `true` and _fragment_.`depthPassed` is `true`: Set the value of the depth aspect” | Nothing asks for the stencil test there. The conformance suite of WebGPU expects that a depth stays where that test fails (`sampling_while_testing` in `api/operation/memory_sync/texture/readonly_depth_stencil.spec.ts`, gpuweb/cts of Dec 30 2026), and so do the graphics APIs below: a fragment that fails it is gone before its depth is written | The depth is written where both tests pass |

**What the transcription does.** `Shaders.Render.samplePositions`, `fetchIndex`, `resolveIndices`, `biasedDepth` and `Latitude.depthNeedsStencil` do what is read, and name this page.

**What others do.** For row 5, Chromium 159.0.8154.112 and Firefox 162.0.2 with WebGPU on SwiftShader, run on Dec 31 2026: over a depth of 0.75 and a stencil of 7 a fragment of depth 0.25 leaves the depth at 0.75 if only the stencil test fails, and writes 0.25 if both pass. The other rows are not run yet: their answers come with spec 067's profiles.

**Known elsewhere.** Not searched yet.
