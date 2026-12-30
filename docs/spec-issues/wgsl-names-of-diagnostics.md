# What the name of a diagnostic rule in WGSL can be

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §3.7 Identifiers, §3.8 Context-Dependent Names and §3.8.3 Diagnostic Rule Names.

**What the text says.** §3.7 has three exceptions for an identifier, the last of which is “An identifier must not start with `__` (two underscores, U+005F followed by U+005F).” An identifier is an `ident` or a `member_ident`. §3.8 says of the names that mean something only where they stand: “The spelling of the token may be the same as an identifier, but the token does not resolve to a declared object. […] The token must not be a keyword or reserved word.”

**The problem.** The name of a rule for diagnostics is such a name, and no identifier. So `__foo` can be one, and `final`, which is a reserved word, can not. The browsers do the one or the other otherwise.

**Modules**:

```wgsl
diagnostic(off, __foo);
```

```wgsl
diagnostic(off, final);
```

By the words the first one is a module, with a warning for a rule that nobody knows, and the second one is none. The same holds for the name of an attribute and of an extension; but no such name is one with a meaning, so a module with it is refused in any case.

**What the transcription does.** `standard` follows the words. The profiles of the browsers refuse two underscores in every name, and that of Firefox takes keywords and reserved words for rules (`Shaders.Wgsl.Profile`). `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers` has the modules with what each browser does.

**What others do.** Chromium 159.0.8154.112 refuses both: "identifiers must not start with two or more underscores" and "'final' is a reserved keyword". Firefox 162.0.2 refuses the first one and takes the second, and `diagnostic(off, if);` too (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run. By its source at 89ba57fa it refuses both: `Source/WebGPU/WGSL/Lexer.cpp` makes no token of a word that begins with two underscores (line 541), and a token of its own of a reserved word (line 537), where its parser asks for an identifier (`Parser.cpp`, line 879).

**In the conformance suite.** Nothing at commit 0042084b of gpuweb/cts: `src/webgpu/shader/validation/parse/diagnostic.spec.ts` has rules that nobody knows, and none of these.

**Known elsewhere.** Not reported, as far as we found: we searched the issues and pull requests of gpuweb/gpuweb for "context-dependent name", "diagnostic rule name", "reserved word diagnostic" and "two underscores" on Dec 30 2026. [#5258](https://github.com/gpuweb/gpuweb/issues/5258) is about the same sentence of §3.8, which says that no such name is a keyword although the attribute `diagnostic` is one.
