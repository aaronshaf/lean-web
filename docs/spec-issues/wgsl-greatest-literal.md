# A literal that is a little more than the greatest `f32`

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §3.5.2 Numeric Literals and §15.7.6 Floating Point Conversion.

**What the text says.** §3.5.2: “In either case, the value denoted by the literal is its mathematical value after conversion to the target type, following the rules in § 15.7.6 Floating Point Conversion.” There, of a number that the type does not have: “If X lies between two adjacent finite values in T, then XOut is one of those two values.” And: “Otherwise, X lies outside the finite range of the destination type: A shader-creation error results if the expression for X is a const-expression.” §3.5.2 says the same in its list of errors: “A decimal floating point literal with a f or h suffix overflows the target type.”

**The problem.** The greatest `f32` is 340282346638528859811704183484516925440. The shortest number in decimal digits that is nearer to it than to any other `f64` is 3.4028234663852886e38, which JavaScript writes, and that is more: by 1.9 × 10²⁰, where the last place of an `f32` is 2 × 10³¹. So by the words `3.4028234663852886e+38f` is an error, though every rounding to the nearest number gives the greatest `f32`. The text's own table in §6.2.4 has `3.40282346638528859812e+38f`, with 21 digits, of which an implementation takes 20: “Set effective_significand to either truncated_significand or truncated_significand_next. This is an implementation choice.” (§3.5.2) Cut there it is a number of the range, and with a 20th digit that is one higher it is beyond the greatest `f32`.

**A module**:

```wgsl
const greatest = 3.4028234663852886e+38f;
```

**What the transcription does.** What the conformance suite asks for: a literal in decimal digits whose nearest binary64 number is the greatest number of the type is that number (`Shaders.Wgsl.literalValue`), with every profile. Any other one that is greater is an error, as the words say: `3.4028235e+38f`, which Chromium refuses too. The suite only writes the greatest `f32` like that. For abstract floats both browsers have the same rule: `const a = 1.7976931348623158e308;` is the greatest one, and `1.7976931348623159e308` an error. For `f16` it is Chromium's rule alone that can be seen, from what it says without the extension: only that the extension is missing for `65504.000000000001h`, and “value cannot be represented as 'f16'” for `65504.0000001h`. Without the suffix, `const greatest: f32 = 3.4028234663852886e+38;` is a module, for the literal is an abstract number first, and the binary64 number that is nearest to it is the greatest `f32` itself. `Shaders.Test.Wgsl.Check.suites_are_told_from_the_text` has both, and `3.40282346638528859812e+38f` and `0x1.fffffep+127f`, which are the greatest `f32`: of the two numbers that 21 digits can stand for, the one that is nearer to the middle between them and to the whole literal is taken (`docs/open-points.md`).

**What others do.** Chromium 159.0.8154.112 takes the module, and refuses `3.4028235e+38f`, which is more by a sixth of the last place. Firefox 162.0.2 takes both, and every number up to 3.40282356e38. Both refuse `3.40282357e+38f`, which is nearer to 2¹²⁸ (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). Both take `1.7976931348623158e308` and refuse `1.7976931348623159e308`; neither has `shader-f16` on SwiftShader (Dec 31 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** At commit 0042084b of gpuweb/cts, `toString()` of the number is what stands in a shader for the greatest `f32` (`F32Value.wgsl` in `src/webgpu/util/conversion.ts`, line 1624), and every such module is expected to be valid. 6,895 modules of `src/webgpu/shader/validation` have this literal, all of them in tests of built-in functions with the whole range of `f32`, and so have the tests of `src/webgpu/shader/execution` whose inputs are literals. One more digit in the suite, `3.40282346638528859e+38f`, is right by the words and the same number.

**Known elsewhere.** Not searched yet.
