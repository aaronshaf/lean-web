# Results of `mix` and `acosh` by another formula

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §15.7.4.1, the rows of `mix` and `acosh`.

**What the text says.** The accuracy of `mix(x, y, z)` is “Inherited from `x * (1.0 - z) + y * z`”, and that of `acosh(x)` “Inherited from `log(x + sqrt(x * x - 1.0))`”. §15.7.4 says what that means: “the accuracy of the operation is defined as the accuracy of evaluating the given WGSL expression. The given expression is only one valid implementation of the function. […] A WebGPU implementation may implement the operation differently, with better accuracy or with greater tolerance for extreme inputs.”

**The problem.** Other formulas are in use that are less accurate for some arguments. `x + (y - x) * z` is the usual one for `mix`: where `z` is 1 and `y` is much smaller than `x`, it loses `y`, and the text's formula gives it exactly.

**A shader**:

```wgsl
@group(0) @binding(0) var<storage, read_write> a: array<f32, 2>;
@compute @workgroup_size(1) fn main() { a[1] = mix(a[0], 0x1p-30, a[0]); }
```

With 1 in `a[0]` the text allows only 2⁻³⁰ in `a[1]`.

**What the transcription does.** It allows the results of `x + (y - x) * z` for `mix` and of `log(x + sqrt((x + 1.0) * (x - 1.0)))` for `acosh` beside those of the text (`Shaders.Wgsl.otherFormulas`). The value that a run goes on with is by the text's formula. `Shaders.Test.Wgsl.Numeric.browsers_are_inside` has results of browsers.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 write 0 (a compute shader with WebGPU on SwiftShader, Dec 30 2026). Of 142,072 results of 76 expressions with operators and numeric functions, in each of the two, 279 are none that the text allows, all of them of `mix`, and with the second formula all are allowed. WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** gpuweb/cts at commit 0042084b takes a result that is within the bounds of either formula: `mixIntervals` and `acoshIntervals` in `src/webgpu/util/floating_point.ts`.

**Known elsewhere.** [#3260](https://github.com/gpuweb/gpuweb/issues/3260) asks for the second formula of `mix`, and is closed with the sentence that the given expression is only one implementation. [#3287](https://github.com/gpuweb/gpuweb/issues/3287) asks for that of `acosh`, and is open on Dec 30 2026.
