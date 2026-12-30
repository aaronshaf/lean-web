# A depth mode has no place in WGSL's grammar

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §12.4 `builtin`, the rule `builtin_attr`.

**What the text says.**

```
builtin_attr :
'@' 'builtin' '(' builtin_value_name ',' ? ')'
```

**The problem.** §13.3.1.1.2 says: “If the fragment_depth feature is supported, then the builtin attribute can have an optional second parameter to specify a depth mode”, and its example has one. §3.8.9 lists the two names, `less` and `greater`. No rule of the grammar has a second parameter, so the example is no module (§3.1).

**A module**, that of §13.3.1.1.2:

```wgsl
@fragment
fn main() -> @builtin(frag_depth, greater) f32 {
    return 1.0f;
}
```

**What the transcription does.** The rule is read as it is. The generated grammar has a second alternative (`corrections.txt`, `wgsl-depth-mode`), in the form that `interpolate_attr` has for its second parameter:

```
| '@' 'builtin' '(' builtin_value_name ',' depth_mode_name ',' ? ')'
```

`Shaders.Test.Wgsl.Corrections` has the attribute with a depth mode, with a comma behind it, and in the forms that stay errors.

**What others do.** Chromium 159.0.8154.112 takes the example, `less` in its place, and a comma behind it, and refuses another name there. Firefox 162.0.2 does not have the language extension `fragment_depth`, and refuses a depth mode, as §13.3.1.1.2 allows then (both by `getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run. By its source at 89ba57fa it takes the two names, for `frag_depth` alone (`Source/WebGPU/WGSL/Parser.cpp`, lines 741 to 756).

**In the conformance suite.** `src/webgpu/shader/validation/shader_io/builtins.spec.ts` of gpuweb/cts at commit 0042084b expects `@builtin(frag_depth, less)`, `@builtin(frag_depth, greater)` and `@builtin(frag_depth, less,)` to be taken, and skips them where the language extension is not there (`parse_frag_depth`).

**Known elsewhere.** The working group chose this syntax in [gpuweb#5350](https://github.com/gpuweb/gpuweb/issues/5350). That the grammar lacks it is not reported, as far as we found: we searched the issues and pull requests of gpuweb/gpuweb on Dec 30 2026, and the rule is the same on its main branch at commit 375fd013, of Dec 28 2026.
