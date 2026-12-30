# Whether `--` in an expression is one token or two

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §3.1 Parsing, and the rule `decrement_statement` of §9.3.

**What the text says.** “Parsing uses a LALR(1) parser (one token of lookahead) […], with the following customization: Tokenization is interleaved with parsing, and is context-aware. […] The token returned is the longest token candidate that is also a valid lookahead token for the current parser state.”

**The problem.** Only a decrement statement has the token `--`, so in an expression it seems not to be valid, and `a--2` to have two minus signs. But what is valid depends on the state, and an LALR(1) parser has one state for all places that are alike in what has just been read. Behind a name that is the state with nothing but `ident : ident_pattern_token`, in a statement as in an expression. The tokens that are valid in it are those of all its places, and `--` is one of them, for the statement `a--;`. So by the words `a--2` begins with `a` and `--`, and is no expression, while `1--2` is one: no statement has `--` behind a literal. A parser with a state for each place, as in LR(1), would take both.

**A module**:

```wgsl
fn f() -> i32 {
  let a = 1;
  return a--2;
}
```

By the words this is a syntax error, and `return 1--2;` is `1 - (-2)`.

**What the transcription does.** A token counts as valid when the parser goes on with it for what it has read: when it makes what it can of that, with the token as the next one, and then takes it. That is what a state for each place would say. So both have two minus signs, and `a--;` one token. With the profile of Firefox `--` is one token everywhere (`Shaders.Wgsl.nextToken`, `Shaders.Wgsl.Profile`). `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers` has such modules with what each browser does.

**What others do.** Chromium 159.0.8154.112 takes `a--2`, `1--2` and `--1`, and `a---2` too. Firefox 162.0.2 refuses all of them, as in "expected `;`, found "--"" (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run. Its source at 89ba57fa makes two minus signs of the token where an expression can go on or begin (`Source/WebGPU/WGSL/Parser.cpp`, lines 149 to 173 and 195).

**In the conformance suite.** `src/webgpu/shader/execution/expression/precedence.spec.ts` of gpuweb/cts at commit 0042084b has `kThree--kSeven` and `3--7`, both with the result 10 (`sub_neg` with `strip_spaces`).

**Known elsewhere.** The working group decided on Jun 4 2024 that two minus signs are what is meant ([#4669](https://github.com/gpuweb/gpuweb/issues/4669)). [#4984](https://github.com/gpuweb/gpuweb/issues/4984) asks for an example in the text, and is open on Dec 30 2026. Neither says that the states of an LALR(1) parser have the token.
