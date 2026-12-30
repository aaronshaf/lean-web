# Pointers to buffers without a size in `uniform` and `workgroup`

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §6.3 Buffer Types and §6.5.3 Reference and Pointer Types, beside §6.1.2 and §17.14.

**What the text says.** §6.5.3, of a pointer type in a module: “it must also be valid to declare a variable or return that type from a function call, somewhere in the program, with the pointer type’s address space, store type, and access mode.” §6.3: “Runtime-sized buffers can only be instantiated by variables in the storage address space.”

**The problem.** By the two together there is no type `ptr<uniform, buffer>` and no `ptr<workgroup, buffer>`, for no variable can have such a buffer and no function returns a pointer to one. But §6.1.2 has a conversion from `ptr<AS, buffer<N>, AM>` to `ptr<AS, buffer, AM>` for the argument of a call, without a condition on the address space, and §17.14.1 to §17.14.3 have functions with a parameter `p : ptr<AS, buffer, AM>`, where “AS is one of storage, uniform, or workgroup.”

**A module**:

```wgsl
@group(0) @binding(0) var<uniform> data: buffer<64>;
fn size(p: ptr<uniform, buffer>) -> u32 {
  return bufferLength(p);
}
fn call() -> u32 {
  return size(&data);
}
```

By the sentence of §6.5.3 this is a shader-creation error, and nothing could ever use the conversion in two of the three address spaces.

**What the transcription does.** It takes a pointer to a buffer without a size wherever a buffer with one can be (`Shaders.Wgsl.checkWritten`). A variable `var<uniform> data: buffer;` stays an error. `Shaders.Test.Wgsl.Check.modules_are_taken` and `Shaders.Test.Wgsl.Check.modules_are_refused` have both.

**What others do.** Chromium 159.0.8154.112 takes the module. Firefox 162.0.2 has no buffer types (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** At commit 0042084b of gpuweb/cts such functions are expected to be valid (`src/webgpu/shader/validation/expression/call/builtin/bufferView.spec.ts` and the two beside it).

**Known elsewhere.** Not searched yet.
