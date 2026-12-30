# 0 to the power of 0

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §17.5.46 `pow`.

**What the text says.** The domain of `pow` is “The set of all pairs of extended reals (x,y) except: x < 0. x is 1 and y is infinite. x is infinite and y is 0.” Behind it: “This rule arises from the fact the result may be computed as exp2(y * log2(x)).” §15.7.2 says of the result: “The intermediate result for an operation produces overflow, infinity, or a NaN if and only if IEEE-754 would require the operation to signal an overflow, invalid operation, or division by zero exception.”

**The problem.** The pair (0, 0) is none of the three exceptions, so `pow` has a result there. IEEE 754-2019 has `pow` in its clause 9.2.1, where it is 1 for a power of 0 whatever the first number is, without an exception. But the reason that the text gives for its three exceptions holds for this pair too: `log2(0)` is −∞, and 0 × −∞ is a NaN. So it may be missing from the list.

**A module**:

```wgsl
const one = pow(0.0, 0.0);
```

**What the transcription does.** What the list says: the module is valid, and `one` is 1. `Shaders.Test.Wgsl.Check.suites_are_told_from_the_text` has it. While a shader runs, the accuracy of `pow` is that of `exp2(y * log2(x))`, which has no value there, so any result is allowed, and 1 is taken.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 refuse the module: “'0.0 ^ 0.0' cannot be represented as 'abstract-float'”, “pow built-in function argument is out of valid range” (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** At commit 0042084b of gpuweb/cts, `src/webgpu/shader/validation/expression/call/builtin/pow.spec.ts` expects an error where the first argument is 0 and the second one is 0 or less (line 63). Four of the 20 cases have modules with the literal of [wgsl-greatest-literal](wgsl-greatest-literal.md) too. It says above the test: “This validation matches what is currently in Tint but it needs to be clarified in the spec if this is the desired behavior.”

**Known elsewhere.** The suite names an open issue about it, gpuweb/gpuweb#4527. The issue itself was not looked at.
