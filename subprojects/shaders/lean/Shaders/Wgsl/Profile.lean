/-!
# Where browsers do otherwise than the text says

`standard` follows the words of WGSL. The profile of a browser does what that browser does; `docs/disagreements.md` says in which version, and
whether it was run or its source was read (spec 067 FR11).
-/

namespace Shaders.Wgsl

/-- What a profile says of the parser. Where it says nothing, the words of the text hold. -/
structure Profile where
  /-- Whether every `/*` begins a comment, in another one too, and one without an end is an error (§3.3,
  `docs/spec-issues/wgsl-nested-comments.md`). By the words the `/` in `/*/*/` can be a text, so this is a whole comment when no other `*/` follows, and
  what has no end is no comment, so that `6/*p` is `6 / *p`. -/
  opensEveryComment : Bool := false
  /-- Whether the search for template lists looks at the name right behind the `=` of an assignment (§3.9,
  `docs/spec-issues/wgsl-assignment-in-template-lists.md`). By the words it passes over the code point there. -/
  looksBehindEquals : Bool := false
  /-- Whether no name at all can start with two underscores (§3.7, `docs/spec-issues/wgsl-names-of-diagnostics.md`). By the words an identifier
  cannot, and the name of a rule for diagnostics is none. -/
  refusesEveryUnderscore : Bool := false
  /-- Whether the name of a rule for diagnostics can be a keyword or a reserved word (§3.8, `docs/spec-issues/wgsl-names-of-diagnostics.md`). By
  the words it cannot. -/
  takesWordsForRules : Bool := false
  /-- Whether the scanner gives the longest token whatever the parser can go on with (§3.1, `docs/spec-issues/wgsl-two-minus-signs.md`), so that `--` is one
  in `a--2` too. The conformance suite asks for two minus signs there. -/
  takesEveryToken : Bool := false
  /-- Whether a `;` can stand behind the `break if` at the end of a continuing block (§9.4.9), where the grammar has none. -/
  passesSemicolons : Bool := false
deriving DecidableEq, Repr

namespace Profile

/-- What the text says. -/
def standard : Profile := {}

/-- Chromium 159.0.8154.112, which was run. -/
def chromium : Profile := { opensEveryComment := true, looksBehindEquals := true, refusesEveryUnderscore := true, passesSemicolons := true }

/-- Firefox 162.0.2, which was run. -/
def firefox : Profile := { chromium with takesWordsForRules := true, takesEveryToken := true, passesSemicolons := false }

/-- WebKit at 89ba57fa, by its source: its build for Linux has no WebGPU. -/
def webkit : Profile := { chromium with passesSemicolons := false }

end Profile

end Shaders.Wgsl
