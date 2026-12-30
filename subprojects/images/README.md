# Image formats

Images, decoded exactly: PNG, APNG, GIF, JPEG, WebP, AVIF, JPEG XL, BMP and ICO, with the metadata that browsers read.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Images`.

**What is in a PNG file,** chunk by chunk, each with the fields that the standard gives it:

```lean
import Compression.Bytes
import Images.Png.Chunks

open Raster Images.Gen.Png

/-- A picture of one black pixel. -/
def file := Compression.hex "8950 4e47 0d0a 1a0a 0000 000d 4948 4452 0000 0001 0000 0001 0800 0000 003a 7e9b 55
  0000 000a 4944 4154 789c 6360 0000 0002 0001 48af a471 0000 0000 4945 4e44 ae42 6082"

#eval (Images.Png.chunks file).map fun chunks => chunks.map (·.2)
-- some [some (Images.Gen.Png.ChunkData.IHDR
--    { width := 1,
--      height := 1,
--      bitDepth := 8,
--      colorType := 0,
--      compressionMethod := 0,
--      filterMethod := 0,
--      interlaceMethod := 0 }),
--  some (Images.Gen.Png.ChunkData.IDAT { imageData := [120, 156, 99, 96, 0, 0, 0, 2, 0, 1] }),
--  some (Images.Gen.Png.ChunkData.IEND {  })]

/-- The width and the height of a picture. -/
def size (file : ByteArray) : Option (Nat × Nat) :=
  match Images.Png.chunks file with
  | some ((_, some (.IHDR header)) :: _) => some (header.width, header.height)
  | _ => none

#eval size file
-- some (1, 1)

-- a file that is cut short is none
#eval size (file.extract 0 20)
-- none
```

A chunk whose type the standard doesn't define has `none` in the place of its data, and so has one whose data have too many bytes or too few.

**Every structure can be written, too.** `layout` says how the fields stand in bytes, in both directions:

```lean
import Images.Gen.Png.ChunkData

open Raster Images.Gen.Png

def modified : tIME := { year := 2026, month := 12, day := 30, hour := 1, minute := 2, second := 3 }

#eval tIME.layout.write modified
-- [7, 234, 12, 30, 1, 2, 3]
#eval tIME.layout.of ⟨#[7, 234, 12, 30, 1, 2, 3]⟩ == some modified
-- true

-- a layout is about the form; what the standard asks of the values is apart
#eval ({ modified with month := 13 } : tIME).isInRange
-- false
```

**Which chunks may stand where,** by the rules of the standard's table:

```lean
import Images.Gen.Png.Order

open Images.Gen.Png

/-- The chunks that stand in the wrong place, are missing, or are there too often. `none` is for one that the standard doesn't define. -/
def wrong := Images.Png.broken (criticalChunks ++ ancillaryChunks)

#eval wrong [some .IHDR, some .gAMA, some .PLTE, some .IDAT, some .IDAT, none, some .IEND]
-- []
#eval wrong [some .IHDR, some .PLTE, some .gAMA, some .IDAT, some .tEXt, some .IDAT]
-- [Images.Gen.Png.ChunkType.IDAT, Images.Gen.Png.ChunkType.IEND, Images.Gen.Png.ChunkType.gAMA]
```

**In a proof of your own:** a filter is undone by its inverse, and a file has only one reading.

```lean
import Images.Png.Chunks
import Images.Png.Filters

open Images.Gen.Png

example (x left up corner : UInt8) : FilterType.paeth.recon (FilterType.paeth.filt x left up corner) left up corner = x :=
  FilterType.recon_filt ..

example (file : ByteArray) (chunks : Array Chunk) (h : datastream.of file = some chunks) : datastream.write chunks = file :=
  ((Images.Png.datastream_iff file chunks).1 h).2
```

**Not there yet:** pixels. The checksums of the chunks are not compared, what is compressed stays compressed, and there is no other format than PNG.

- [Spec 066](specs/066-images/spec.md) says what it has to do, and which tests hold it to that; its [plan](specs/066-images/plan.md) says what comes next.
- `lean/Images/` is its library, `Images`. It may import `Compression`, `Raster` and `Codecs`, and Lean's own library. What is in `Gen/` is made from the text of the standard when the library is built.
- `crates/images-texts/` reads the texts. `spec-data/` has the license of each text that is quoted. `tests/` is for its own cases and what its suites are expected to do, once there are some.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Images
cargo xtask full-check --cycle --sub-project images
```
