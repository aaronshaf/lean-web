# A slash between two stars in a comment of WGSL

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §3.3 Comments.

**What the text says.**

> - The two code points `/*` (U+002F followed by U+002A)
> - Then any sequence of:
>   - A block comment, or
>   - Text that does not contain either `*/` (U+002A followed by U+002F) or `/*` (U+002F followed by U+002A)
> - Then the two code points `*/` (U+002A followed by U+002F)

And §3.1 has the comments removed first: “Replace the first comment with a space code point (U+0020). Repeat until no comments remain.”

**The problem.** In `/*/*/` a `/` stands between two stars. It contains neither `*/` nor `/*`, so it can be such a text, and then `/*/*/` is a whole comment. The `/` and the second star can also begin a comment in the first one. Where another end follows, both are possible: in `/*/*/ */ */` the first five characters are a comment, and so are all of them, and nothing says which one “the first comment” is. Where none follows, only the short one is left. And what begins like a comment and has no end is no comment by these words, so that in `6/*p` two operators are left; but it can become one when a comment behind it is replaced that kept it from having an end.

**Modules**:

```wgsl
/*/*/ const a = 1;
```

By the words it declares `a`: its comment is five characters long. When every `/*` begins a comment, it has one without an end.

```wgsl
fn f(p: ptr<function, i32>) -> i32 { return 6/*p; }
```

By the words this divides 6 by what `p` points to.

```wgsl
/* // /*
*/ const a = 1;
```

The second `/*` takes the only end, so the first comment is `// /*`. Without it the first `/*` has an end, and by the words the module declares `a`.

**What the transcription does.** Of several comments that begin at one place it takes the one in which every `/*` begins another one, as the browsers do. If that one has no end, `standard` follows the words: it takes the shortest one that has an end, and what has none is no comment. The profiles of the browsers refuse it (`Shaders.Wgsl.Profile`). `Shaders.Test.Wgsl.Parse.comments_have_ends` has the texts, and `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers` the modules with what each browser does.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 refuse the three modules, the first one with "unterminated block comment", and take `/*/*/ const a = 1; */ */` (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run. Its source at 89ba57fa looks for `/*` before it looks for `*/`, and refuses a comment without an end (`Source/WebGPU/WGSL/Lexer.cpp`, lines 583 to 611).

**In the conformance suite.** `src/webgpu/shader/validation/parse/comments.spec.ts` of gpuweb/cts at commit 0042084b has nested comments, and one without an end that is an error. It begins at the end of a module, where by the words too no module is left. It has none of the texts above.

**Known elsewhere.** Not reported, as far as we found: we searched the issues and pull requests of gpuweb/gpuweb for "block comment" and "nested comments" on Dec 30 2026. The text is the same on its main branch at commit 375fd013, of Dec 28 2026.
