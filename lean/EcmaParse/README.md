# EcmaParse

The parser over the transcribed grammar, and early errors. Spec [015](../../specs/015-parsing-and-early-errors/spec.md).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build EcmaParse`.

**Parse a script.** The text goes in as UTF-16 code units, as JavaScript has it:

```lean
import EcmaParse.Es2026.Parser

open Ecma EcmaParse

/-- Whether a text is a script, and where it stops being one. -/
def script (source : String) : String :=
  match Es2026.edition.ops.parse n%"Script" 0 false (Utf16.unitsOfString source) with
  | .ok _ => "a script"
  | .error (.syntaxError place) => s!"a syntax error at {place}"
  | .error e => reprStr e

#eval script "let x = 1; x + 2"
-- "a script"
#eval script "let x = ;"
-- "a syntax error at 8"
```

`.ok` has the parse tree, an `Ecma.ParseNode`: its production, the range of its text and its children. `n%"Module"` parses a module. `EcmaParse.Es2026.AnnexB.Parser` has the grammar as browsers use it, with the standard's Annex B.

**What is proved:** a tree that the parser gives is a parse by the standard's grammar, and the only one (`EcmaParse.Parse.sound`); a text that it refuses has none (`EcmaParse.Parse.refuses`). `EcmaParse.Es2026.ok` says that both hold for this parser.

**Not there yet:** the errors that the grammar doesn't say, such as declaring a name twice, are found when a script runs ([Ecma](../Ecma/README.md)), not by this function. TypeScript and JSX aren't parsed.
