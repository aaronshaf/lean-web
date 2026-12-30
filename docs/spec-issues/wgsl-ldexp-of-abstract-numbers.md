# `ldexp` of an abstract number and an `i32`

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §17.5.37 `ldexp`.

**What the text says.** The function has the type `fn ldexp(e1: T, e2: I) -> T`, and of these names: “T can only be abstract if I is also abstract and vice versa”. The note behind it says what follows: “If either parameter is concrete then the other parameter will undergo automatic conversion to a concrete type (if applicable) and the result will be a concrete type.” And of the result: “If e2 > bias + 1 It is a shader-creation error if e2 is a const-expression.” “Here, bias is the exponent bias of the floating point format: 15 for f16, 127 for f32, 1023 for AbstractFloat, when AbstractFloat is IEEE-754 binary64”.

**The problem.** In `ldexp(1.0, 1023i)` the second argument is an `i32`, so the first becomes an `f32`. Its bias is 127, and 1023 is more than that and one. So the call is an error, and also `ldexp(1e300, 5i)`, for no `f32` is 1e300. With `1023` in the place of `1023i` both arguments stay abstract, and it is a number.

**A module**:

```wgsl
const power = ldexp(1.0, 1023i);
```

**What the transcription does.** What the text says: a shader-creation error. `Shaders.Test.Wgsl.Check.suites_are_told_from_the_text` has the module, and the one with `1023`, which is taken.

**What others do.** Chromium 159.0.8154.112 takes the module, and computes with an abstract number. Firefox 162.0.2 has no `ldexp` in a const-expression, and refuses both modules (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** At commit 0042084b of gpuweb/cts, `biasForType` in `src/webgpu/shader/validation/expression/call/builtin/ldexp.spec.ts` (line 50) goes by the type of the first argument alone, so for an abstract one the bias is 1023 whatever the second one is. 152 of its modules have an abstract first argument, an `i32` as the second one and a result that no `f32` has, and are expected to be valid. Four of the eight cases have modules with the literal of [wgsl-greatest-literal](wgsl-greatest-literal.md) too.

**Known elsewhere.** Not searched yet.
