# A template list right behind the `=` of an assignment

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §3.9 Template Lists, the step of the algorithm for an equals sign.

**What the text says.** At an equals sign the algorithm does this:

> - Advance _CurrentPosition_ past this code point.
> - If `'='` (U+003D) appears at _CurrentPosition_ then: […] Advance _CurrentPosition_ past this code point, and start the next iteration of the loop.
> - Note: Assume this code point is part of an assignment, which cannot appear as part of an expression, and therefore cannot appear in a template list. Clear pending unclosed candidates.
> - Set _NestingDepth_ to 0.
> - Remove all entries from the _Pending_ stack.
> - Advance _CurrentPosition_ past this code point, and start the next iteration of the loop.

**The problem.** The first line has passed the equals sign already. So the last line passes the code point behind it, although the note means the equals sign by “this code point”. When a name begins right there, the algorithm does not see its first letter, and a name of one letter not at all. Then the `<` behind the name begins no template list, and what §3.1 parses is no module.

**A module**:

```wgsl
alias T=f32;
alias b=vec2<T>;
alias a=b;
fn f() { let x=1u<c>>1u; }
const c = 2u;
```

In the assignment the step passes over the literal `1`, so the search takes `u` for a name and `<c>` for its template list, and the module is none; `let x= 1u<c>>1u;` is one. A name of a single letter with a template list behind it would lose that list, but no name of WGSL is so short that has one.

**What the transcription does.** `standard` follows the step as it is written. The profiles of the browsers end it behind the equals sign, so that white space there makes no difference (`Shaders.Wgsl.Profile`; `Shaders.Wgsl.Discovery.step` has the text's words beside it). `Shaders.Test.Wgsl.Parse.assignments_have_template_lists` has such modules.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 take `let x=1u<c>>1u;` with and without a space (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run. Its source at 89ba57fa searches the tokens and not the characters, and passes over none (`Source/WebGPU/WGSL/Parser.cpp`, lines 494 to 583).

**In the conformance suite.** No module in `src/webgpu/shader/validation/` of gpuweb/cts at commit 0042084b has a template list right behind a `=`.

**Known elsewhere.** Not reported, as far as we found: we searched the issues and pull requests of gpuweb/gpuweb for "template list" and for "CurrentPosition" on Dec 30 2026. [#5246](https://github.com/gpuweb/gpuweb/issues/5246) was about another step of the same algorithm that passed over a code point too much, and is closed. The step is the same on the main branch at commit 375fd013, of Dec 28 2026.
