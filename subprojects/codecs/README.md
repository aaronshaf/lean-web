# Media codecs and containers

Video and audio as browsers decode them: containers, the video codecs, the audio codecs, and decoded video as RGB.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Codecs`.

**It decodes AV1**, by a program that is made of AV1's own specification when the library is built. The other formats come after it, in the same way ([plan](specs/068-media-codecs/plan.md)).

```lean
import Codecs.Av1.Decode

open Codecs

/-- A picture of 8 by 8 samples in 28 bytes: a temporal delimiter, a sequence header and a frame. -/
def picture : ByteArray := ⟨#[
  0x12, 0x00, 0x0a, 0x05, 0x18, 0x08, 0xbf, 0xec, 0x02, 0x32, 0x11, 0x1c, 0x80, 0x04,
  0x00, 0x00, 0x05, 0x9f, 0xf0, 0x04, 0xa6, 0x1d, 0x01, 0x61, 0xd4, 0x89, 0x06, 0x80]⟩

def decoded := Av1.decode picture Av1.start

#eval (decoded.ended, decoded.used)
-- (Codecs.End.done, 28)

-- its brightness, the first of three planes, row by row
#eval decoded.output.2.flatMap fun frame => (List.range frame.height).map fun y => (List.range frame.width).map ((frame.planes[0]!).sample · y)
-- [[79, 82, 95, 109, 124, 140, 155, 163],
--  [75, 85, 101, 121, 140, 157, 171, 183],
--  [101, 111, 124, 143, 158, 172, 183, 191],
--  [137, 140, 148, 160, 173, 184, 191, 194],
--  [142, 151, 161, 173, 183, 191, 193, 195],
--  [153, 161, 173, 183, 191, 193, 194, 195],
--  [162, 173, 183, 191, 193, 194, 195, 195],
--  [173, 183, 190, 193, 194, 195, 195, 195]]

-- bytes that end too early, and bytes that are damaged
#eval (Av1.decode (picture.extract 0 20) Av1.start).ended
-- Codecs.End.needsInput
#eval (Av1.decode (picture.set! 27 0x00) Av1.start).ended
-- Codecs.End.error (Codecs.Av1.Error.refused "exit_process_for_symbol_decoder")
```

`decode` takes whole temporal units, as a container has them, and gives a state for the next ones. What comes with a frame is in `Codecs.Frame`; what a stream leaves to whoever decodes it, such as the layer that is shown, is in `Av1.Choices`. It decodes exactly, and slowly: a picture of 352 by 288 samples takes about ten seconds.

What the specification says in its own notation is there as data too: every syntax table, every function in pseudo-code, every table of numbers and every name for a number.

```lean
import Codecs.Gen.Av1.Index
import Codecs.Notation.Signs

open Codecs

#eval (Av1.functions.length, Av1.tables.length, Av1.constants.length)
-- (187, 216, 438)

-- where a function stands, what it takes, and how many signs the text has for it
#eval (Av1.get_tx_size.section, Av1.get_tx_size.parameters, Av1.get_tx_size.signs.length)
-- ("5.11.37", ["plane", "txSz"], 75)
```

A tree has everything that the text writes but the spaces, so `signs` gives the text's own signs again: names, numbers and marks. `Codecs.Notation.Link` makes a program of such trees that can be run. The types are in `Codecs.Notation.Tree`, and are the same for the other standards of video, whose notation is of this kind:

```lean
import Codecs.Notation.Link
import Codecs.Notation.Signs

open Codecs.Notation

/-- `return n > 1 ? n / 2 : n` -/
def halve : Stmt := .give (some (.choice (.between .gt (.name "n") (.num 1)) (.between .over (.name "n") (.num 2)) (.name "n")))

#eval String.intercalate " " (halve.signs [])
-- "return n > 1 ? n / 2 : n"
```

**Not there yet:** every other codec, every container, and color ([spec 068](specs/068-media-codecs/spec.md) has them all).

## What is where

- [Spec 068](specs/068-media-codecs/spec.md) says what it has to do, and which tests hold it to that. Its [plan](specs/068-media-codecs/plan.md) has the order of the work.
- `lean/Codecs/` is its library, `Codecs`. It may import `Raster`, `Compression` and `Crypto`, and Lean's own library. `Codecs/Gen/` is made from the texts by `cargo xtask gen`.
- `crates/` has its Rust tools: `codecs-notation` reads the texts, and `codecs-tests` has the suites. `cargo xtask conformance codecs/notation` compares everything that the library has of a text with the text, sign by sign; `codecs/av1` decodes the streams of dav1d's test data and compares the sums of their samples.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Codecs
cargo xtask full-check --cycle --sub-project codecs
```
