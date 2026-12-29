# Media codecs and containers

Video and audio as browsers decode them: containers, the video codecs, the audio codecs, and decoded video as RGB.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Codecs`.

**It decodes nothing yet.** What is there is what the specification of AV1 says in its own notation, as data: every syntax table, every function in pseudo-code, every table of numbers and every name for a number. They are read from the specification when the library is built.

```lean
import Codecs.Gen.Av1.Index
import Codecs.Notation.Signs

open Codecs

#eval (Av1.functions.length, Av1.tables.length, Av1.constants.length)
-- (187, 215, 438)

-- where a function stands, what it takes, and how many signs the text has for it
#eval (Av1.get_tx_size.section, Av1.get_tx_size.parameters, Av1.get_tx_size.signs.length)
-- ("5.11.37", ["plane", "txSz"], 75)
```

A tree has everything that the text writes but the spaces, so `signs` gives the text's own signs again: names, numbers and marks. The types are in `Codecs.Notation.Tree`, and are the same for the other standards of video, whose notation is of this kind:

```lean
import Codecs.Notation.Signs

open Codecs.Notation

/-- `if ( n > 1 ) n--` -/
def halve : Stmt := .branch (.between .gt (.name "n") (.num 1)) (.step (.after (.name "n") false)) .skip

#eval String.intercalate " " (halve.signs [])
-- "if ( n > 1 ) n --"
```

## What is where

- [Spec 068](specs/068-media-codecs/spec.md) says what it has to do, and which tests hold it to that. Its [plan](specs/068-media-codecs/plan.md) has the order of the work.
- `lean/Codecs/` is its library, `Codecs`. It may import `Raster` and `Compression`, and Lean's own library. `Codecs/Gen/` is made from the texts by `cargo xtask gen`.
- `crates/` has its Rust tools: `codecs-notation` reads the texts, and `codecs-tests` has the suites. `cargo xtask conformance codecs/notation` compares everything that the library has of a text with the text, sign by sign.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Codecs
cargo xtask full-check --cycle --sub-project codecs
```
