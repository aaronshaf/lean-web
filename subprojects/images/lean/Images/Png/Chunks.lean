import Images.Gen.Png.ChunkData

/-!
# The chunks of a PNG datastream

A datastream is a signature and chunks (PNG 3 §5.1). Which bytes are a chunk, and what its data say, is generated from the tables of the
text (`Images.Gen.Png`). Here both are put together, for a whole file.
-/

namespace Images.Png

open Images.Gen.Png

/-- What the data of a chunk say, in an image with this color type: nothing when the text does not define the type of the chunk, and nothing
when they are not as its table has them. -/
def dataOf (colorType : Nat) (chunk : Chunk) : Option ChunkData :=
  (ChunkType.of? chunk.chunkType).bind fun chunkType => (ChunkData.layout chunkType colorType).of chunk.chunkData

/-- The chunks of a file, each with what its data say, or nothing when the file is not a signature and chunks up to its end. The color type is
that of the first chunk: "The IHDR chunk shall be the first chunk in the PNG datastream." (PNG 3 §11.2.1) Without it nobody knows what data say that depend on the color type, and
they are none. -/
def chunks (file : ByteArray) : Option (List (Chunk × Option ChunkData)) :=
  (datastream.of file).map fun chunks =>
    let colorType := match chunks[0]?.bind (dataOf 0) with
      | some (.IHDR header) => header.colorType
      -- No type of images has this one.
      | _ => 1
    chunks.toList.map fun chunk => (chunk, dataOf colorType chunk)

/-- spec 066 FR18: the data of a chunk are what a value of the type says exactly when they are its bytes. -/
theorem dataOf_iff (colorType : Nat) (chunk : Chunk) (data : ChunkData) :
    dataOf colorType chunk = some data ↔ ∃ chunkType : ChunkType, chunkType.bytes = chunk.chunkType ∧
      (ChunkData.layout chunkType colorType).fits data ∧ (ChunkData.layout chunkType colorType).write data = chunk.chunkData := by
  simp only [dataOf, Option.bind_eq_some_iff, ChunkType.of?_iff, Raster.Layout.of_iff]

/-- spec 066 FR18: a file is a signature and these chunks exactly when it is their bytes. -/
theorem datastream_iff (file : ByteArray) (chunks : Array Chunk) :
    datastream.of file = some chunks ↔ datastream.fits chunks ∧ datastream.write chunks = file :=
  Raster.Layout.of_iff datastream

end Images.Png
