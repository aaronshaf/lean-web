import Images.Png.Animation

/-!
# Which datastreams conform (PNG 3 §11.2, §15.3)

`read` says what a decoder makes of any bytes. This says which bytes are a PNG datastream, by the whole of it and not in the order in which a decoder comes to know it. "This clause
addresses conformance of PNG datastreams, PNG encoders, PNG decoders, and PNG editors." (§15.2.1)
-/

namespace Images.Png

open Images.Gen.Png

/-- The types of some chunks, `none` for one that the text does not define. -/
def typesOf (chunks : List Chunk) : List (Option ChunkType) := chunks.map fun chunk => ChunkType.of? chunk.chunkType

/-- Whether a chunk is one that the text allows, by itself. An unknown one is one that somebody could have defined: "No chunks appear in the PNG datastream other than those specified in this
specification or those defined according to the rules for creating new chunk types as defined in this specification." (§15.3.1) Its type has four letters, the third one a capital (§5.4). -/
def isAllowed (chunk : Chunk) : Bool :=
  (wrongsOfChunk chunk).all fun wrong => (ChunkType.of? chunk.chunkType).isSome && wrong != .length && wrong != .crc

/-- What the data of the chunks say, those of known types, or nothing where one of them is not as its table has it: "All chunks contained therein match the specification of the
corresponding chunk types of this specification." (§15.3.1) -/
def allData (colorType : Nat) (chunks : List Chunk) : Option (List ChunkData) :=
  (chunks.filter fun chunk => (ChunkType.of? chunk.chunkType).isSome).mapM (dataOf colorType)

/-- Whether the values in some data are allowed, and those that belong together: "The PNG datastream shall obey the relationships among chunk types defined in this specification."
(§15.3.1) "All field values in the PNG datastream obey the relationships specified in this specification producing the structure specified in this specification." (§15.3.1) -/
def obey (known : Known) (all : List ChunkData) : Bool :=
  let names := all.filterMap fun | .sPLT x => some x.paletteName | _ => none
  (all.all fun data => (wrongs known data).all (·.level = .should)) &&
    (known.type? != some .indexedColor || known.colors != 0) &&
    names.eraseDups.length = names.length &&
    (!(all.any fun | .mDCV _ => true | _ => false) || all.any fun | .cICP _ => true | _ => false) &&
    (!(all.any fun | .sRGB _ => true | _ => false) || all.all fun | .gAMA x => x = sRGB.gAMA | .cHRM x => x = sRGB.cHRM | _ => true)

/-- Whether a file is a PNG datastream: "A PNG datastream conforms to this specification if the following conditions are met." (§15.3.1) "The PNG datastream is encoded according to the
rules of this International Standard." (§15.3.1)

- "The PNG datastream contains a PNG signature as the first content (see 5.2 PNG signature)." (§15.3.1) "A valid PNG datastream shall begin with a PNG signature, immediately followed by an
  IHDR chunk, then one or more IDAT chunks, and shall end with an IEND chunk. Only one IHDR chunk and one IEND chunk are allowed in a PNG datastream." (§11.2) "the PNG datastream contains as
  its first chunk, an IHDR chunk, immediately following the PNG signature;" (§15.3.1) "the PNG datastream contains as its last chunk, an IEND chunk." (§15.3.1) "No chunks or other content
  follow the IEND chunk." (§15.3.1) The chunks go up to the last byte, and table 7 has the rest.
- "The sequence of chunks in the PNG datastream obeys the ordering relationship specified in this International Standard." (§15.3.1)
- The check values, the values of the fields, the image data and the animation are as the text has them. -/
def conforms (file : ByteArray) : Bool :=
  match datastream.of file with
  | none => false
  | some chunks =>
    let chunks := chunks.toList
    let types := typesOf chunks
    let header := match chunks.head?.bind (dataOf 0) with | some (.IHDR header) => some header | _ => none
    match header, header.bind headerOf with
    | some own, some header =>
      match allData own.colorType chunks with
      | none => false
      | some all =>
        let palette := (all.findSome? fun | .PLTE x => some x.entries | _ => none).getD #[]
        let data := all.foldl (fun data chunk => match chunk with | .IDAT x => data ++ x.imageData | _ => data) ByteArray.empty
        let (scanlines, isWhole, problems) := header.decompress data
        chunks.all isAllowed &&
          (criticalChunks ++ ancillaryChunks).all (fun rule => rule.holds types) &&
          obey { header := own, colors := palette.size } all &&
          isWhole && problems.all (· = .unusedBytes) && !(Image.mk header palette none scanlines).hasIndexBeyond &&
          (({ known := some { header := own }, chunks := all.toArray } : Reading).animation? .atEnd).all fun animation =>
            animation.problem.isNone && animation.frames.all (!·.decoded.image.hasIndexBeyond)
    | _, _ => false

/-! ## Decoders, encoders and editors

- "The only absolute requirement on a PNG decoder is that it successfully reads any datastream conforming to the format specified in the preceding chapters." (§13) "It is able to read any PNG
  datastream that conforms to this International Standard, including both public and private chunks whose types may not be recognized." (§15.3.3) "It supports all the standardized critical
  chunks, and all the standardized compression, filter, and interlace methods and types in any PNG datastream that conforms to this International Standard." (§15.3.3) "All types of PNG images
  (indexed-color, truecolor, greyscale, truecolor with alpha, and greyscale with alpha) are processed." (§15.3.3) "All valid combinations of bit depth and color type as defined in 11.2.1 IHDR
  Image header are supported." (§15.3.3) "PNG decoders shall support all valid combinations of bit depth, color type, compression method, filter method, and interlace method that are explicitly
  defined in this International Standard." (§13) "To achieve PNG's goal of universal interchangeability, decoders shall accept all types of PNG image: indexed-color, truecolor, and greyscale."
  (§13.11) `accepts` is that for `read`.
- "All PNG datastreams that are generated by the PNG encoder are conforming PNG datastreams." (§15.3.2) "A PNG editor, or indeed any PNG-writing program, shall know and follow the ordering
  rules for any critical chunk type that it can generate." (§14.3.1) `Image.encode` is held to it by the round trip.
- "It is able to encode all chunks that it decodes." (§15.3.4) A layout writes what it reads. "It preserves the ordering of the chunks presented within the rules in 5.6 Chunk ordering." (§15.3.4)
  `kept` leaves them in their order. -/

/-- Whether a decoder takes a file without an error: it comes to `IEND`, it notes nothing that the text forbids, and the image is whole. -/
def accepts (file : ByteArray) : Bool :=
  let (r, stopped) := read file
  stopped = .atEnd && r.problems.all (fun problem => problem.errorClass?.isNone) && r.static?.any fun image => image.isWhole && image.problems.all (· = .unusedBytes)

end Images.Png
