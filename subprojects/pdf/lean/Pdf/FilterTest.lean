import Pdf.Filter.Decode
import Pdf.Filter.Encode

/-!
# Cases of the filters (ISO 32000-2, 7.4)

What the encoders write has to come back, for data that repeat much, little and not at all, and what no encoder writes has to be refused.
-/

namespace Pdf.FilterTest

open Filter

/-- Bytes that look like chance, and are the same every time: `kinds` says of how many values, and each stands there up to `runs` times. -/
def bytes (count kinds runs : Nat) (seed : Nat := 1) : ByteArray :=
  (go count seed .empty).extract 0 count
where
  go : Nat → Nat → ByteArray → ByteArray
    | 0, _, output => output
    | fuel + 1, seed, output =>
      if count ≤ output.size then output
      else
        let seed := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
        go fuel seed (repeated (seed / 2 ^ 40 % runs + 1) (seed / 2 ^ 50 % kinds).toUInt8 output)

/-- Whether there is no answer, for this reason. -/
def stops {α : Type} (read : Except Stop α) (stop : Stop) : Bool :=
  match read with
  | .error found => found = stop
  | .ok _ => false

/-- Data of many lengths, for groups, runs and rows that are not whole. -/
def samples : List ByteArray :=
  (List.range 12).map (bytes · 256 1) ++ [bytes 300 2 1, bytes 300 256 1, bytes 1000 3 200, bytes 1000 1 1, bytes 700 255 9]

/-- Whether a decoder gives the data, and has read all of what it got. -/
def gives {ε : Type} (read : ByteArray → Except ε (ByteArray × Nat)) (encoded data : ByteArray) : Bool :=
  match read encoded with
  | .ok (output, used) => output == data && used == encoded.size
  | .error _ => false

/-- spec 070 FR5: the filters for ASCII and for runs undo what their encoders write (7.4.2, 7.4.3, 7.4.5). -/
def simple_filters_undo_their_encoders : Bool :=
  samples.all fun data =>
    gives asciiHex (Encode.asciiHex data) data && gives ascii85 ⟨(Encode.ascii85 data.toList).toArray⟩ data
      && gives runLength ⟨(Encode.runLength (data.size + 1) data.toList []).toArray⟩ data
#guard simple_filters_undo_their_encoders

/-- spec 070 FR5: LZW, with both values of `EarlyChange`, with a table that gets full several times and is used on, and with the data ending
at each of the entries at which a code gets longer (7.4.4.2). -/
def lzw_undoes_its_encoder : Bool :=
  [0, 1].all fun early =>
    let decode (data : ByteArray) := Lzw.decode data early
    [bytes 30000 3 9, bytes 30000 256 1].all (fun data => [1, 2, 3000].all fun later => gives decode (Encode.lzw data early later) data) &&
    (samples ++ [bytes 30000 256 1, bytes 30000 5 40, bytes 70000 2 3]).all (fun data => gives decode (Encode.lzw data early) data)
      && (List.range 8).all fun i => [250, 762, 1786, 3830].all fun count =>
        let data := bytes (count + i) 256 1 7
        gives decode (Encode.lzw data early) data
#guard lzw_undoes_its_encoder

/-- Codes one behind the other, each as long as it has to be behind so many others. -/
def codes (all : List Nat) : ByteArray :=
  let width (before : Nat) : Nat := 9 + ([511, 1023, 2047].filter (· - 257 ≤ before)).length
  (go width (all ++ [257]) 0 (({} : Encode.Bits).add 9 256)).all
where
  go (width : Nat → Nat) : List Nat → Nat → Encode.Bits → Encode.Bits
    | [], _, bits => bits
    | code :: rest, before, bits => go width rest (before + 1) (bits.add (width before) code)

/-- spec 070 FR5: the entry 4095 is the last one, and it can be used (7.4.4.2): 3839 bytes make all entries, and the last of these is the
last two bytes. -/
def the_last_entry_is_used : Bool :=
  let data := bytes 3839 256 1
  let last := data.extract 3837 3839
  gives Lzw.decode (codes (data.toList.map (·.toNat) ++ [4095, 65, 4095])) (data ++ last ++ "A".toUTF8 ++ last)
#guard the_last_entry_is_used

/-- spec 070 FR5: a value of `EarlyChange` that is not the one of the encoder gives something else once a code gets longer (table 8). -/
def early_change_counts : Bool :=
  let data := bytes 600 256 1
  !gives (Lzw.decode · 0) (Encode.lzw data 1) data && !gives (Lzw.decode · 1) (Encode.lzw data 0) data
#guard early_change_counts

/-- Layouts with each number of bits, and with samples that have less than a byte or several. -/
def layouts : List Predictor.Layout :=
  [⟨1, 8, 7⟩, ⟨3, 8, 5⟩, ⟨1, 1, 13⟩, ⟨3, 1, 5⟩, ⟨4, 2, 3⟩, ⟨1, 4, 5⟩, ⟨3, 4, 7⟩, ⟨1, 16, 4⟩, ⟨4, 16, 3⟩]

/-- Rows of a layout with 0 in the bits that no component has. -/
def rows (layout : Predictor.Layout) (count : Nat) : ByteArray :=
  let bits := layout.columns * layout.colors * layout.bitsPerComponent
  let one (row : Nat) : ByteArray :=
    let data := bytes layout.row 256 1 (row + 3)
    let left := 8 * layout.row - bits
    data.set! (layout.row - 1) (data[layout.row - 1]! >>> left.toUInt8 <<< left.toUInt8)
  (List.range count).foldl (fun all row => all ++ one row) .empty

/-- spec 070 FR5: every predictor in every layout (7.4.4.4, tables 9 and 10). In the PNG group each row says which one it has, so it can be
another in each. -/
def predictors_undo_their_encoders : Bool :=
  layouts.all fun layout =>
    let data := rows layout 9
    let undone (predictor : Nat) (encoded : ByteArray) := (Predictor.undo predictor layout encoded).toOption == some data
    undone 1 data && undone 2 (Encode.tiff layout data)
      && (List.range 5).all (fun type => undone (10 + type) (Encode.png layout (fun _ => type.toUInt8) data))
      && undone 15 (Encode.png layout (fun row => (row % 5).toUInt8) data)
#guard predictors_undo_their_encoders

/-- Some bytes, near each other and far. -/
def values : List UInt8 := [0, 1, 2, 3, 5, 8, 100, 101, 128, 200, 254, 255]

/-- spec 070 FR5: the Paeth predictor is what the recommendation says (7.4.4.4; W3C PNG, section 9.4), from its words and not from the
decoder: no other one of the three is nearer, and none before it is as near. -/
theorem paeth_is_the_nearest :
    ∀ a ∈ values, ∀ b ∈ values, ∀ c ∈ values,
      let distance (x : UInt8) := ((a.toNat + b.toNat : Int) - c.toNat - x.toNat).natAbs
      let found := Predictor.paeth a b c
      (found = a ∧ distance a ≤ distance b ∧ distance a ≤ distance c)
        ∨ (found = b ∧ distance b < distance a ∧ distance b ≤ distance c)
        ∨ (found = c ∧ distance c < distance a ∧ distance c < distance b) := by decide +kernel

def fails {α : Type} (read : Except Fault α) (place : Nat) (wrong : Wrong) : Bool :=
  match read with
  | .error fault => fault = ⟨place, wrong⟩
  | .ok _ => false

/-- spec 070 FR5: what no encoder writes is refused at its place (7.4.2, 7.4.3, 7.4.5). -/
theorem what_is_no_encoding_is_refused :
    fails (asciiHex "4x>".toUTF8) 1 .hexadecimal ∧ fails (asciiHex "41".toUTF8) 2 .hexadecimal
      ∧ fails (ascii85 "!!".toUTF8) 2 .dataEnd ∧ fails (ascii85 "!v~>".toUTF8) 1 .data ∧ fails (ascii85 "!!!!!!~>".toUTF8) 6 .data
      -- A number that four bytes don't have, `z` inside of a group, and characters that no byte gives.
      ∧ fails (ascii85 "uuuuu~>".toUTF8) 4 .data ∧ fails (ascii85 "!z~>".toUTF8) 1 .data ∧ fails (ascii85 "!u~>".toUTF8) 2 .data
      ∧ stops (runLength ⟨#[2, 65]⟩) (.wrong ⟨0, .dataEnd⟩) ∧ stops (runLength ⟨#[200]⟩) (.wrong ⟨0, .dataEnd⟩)
      ∧ stops (runLength ⟨#[0, 65]⟩) (.wrong ⟨2, .dataEnd⟩) := by decide +kernel

/-- spec 070 FR5: white space counts nowhere, a digit alone has a 0 behind it, and what is behind the end is no part of the data (7.4.2,
7.4.3). -/
theorem ends_and_white_space :
    (asciiHex "4 1\n4>42".toUTF8).toOption = some ("A@".toUTF8, 6)
      ∧ (ascii85 "z ~>z".toUTF8).toOption = some (⟨#[0, 0, 0, 0]⟩, 4) := by decide +kernel

/-- What is decoded of a stream with these entries. -/
def decodedAs (entries : Dictionary) (data : ByteArray) (limits : Limits := {}) : Except Stop ByteArray :=
  decoded { version := ⟨2, 0⟩ } entries data limits

/-- The format of RFC 1950 with the bytes as they are. -/
def stored (data : ByteArray) : ByteArray :=
  let size := [(data.size % 256).toUInt8, (data.size / 256).toUInt8]
  let (a, b) := data.foldl (init := (1, 0)) fun (a, b) c => let a := (a + c.toNat) % 65521; (a, (b + a) % 65521)
  ⟨([0x78, 0x01, 1] ++ size ++ size.map (255 - ·)).toArray⟩ ++ data ++ highFirst 2 a (highFirst 2 b .empty)

/-- spec 070 FR5: the filters of a stream are undone in their order, each with its own parameters (7.4.1, table 5). -/
def filters_of_a_stream : Bool :=
  let layout : Predictor.Layout := ⟨3, 8, 5⟩
  let data := rows layout 6
  let parameters (predictor : Int) : Object :=
    .dictionary [("Predictor", .integer predictor), ("Colors", .integer 3), ("Columns", .integer 5)]
  let encoded := Encode.asciiHex (Encode.lzw (Encode.tiff layout data) 0)
  let lzw := match parameters 2 with
    | .dictionary entries => .dictionary (("EarlyChange", .integer 0) :: entries)
    | other => other
  let is (found : Except Stop ByteArray) (data : ByteArray) := match found with
    | .ok found => found == data
    | .error _ => false
  is (decodedAs [("Filter", .array [.name "ASCIIHexDecode", .name "LZWDecode"]), ("DecodeParms", .array [.null, lzw])] encoded) data
    && is (decodedAs [("Filter", .name "FlateDecode"), ("DecodeParms", parameters 15)] (stored (Encode.png layout (fun _ => 4) data))) data
    && is (decodedAs [] data) data && is (decodedAs [("Filter", .array [])] data) data
#guard filters_of_a_stream

/-- spec 070 FR5: a filter that nobody has built yet stops by its name, and one that is none is an error. -/
def filters_that_stop : Bool :=
  stops (decodedAs [("Filter", .name "JPXDecode")] .empty) (.unsupported "JPXDecode (7.4.9)")
    && stops (decodedAs [("Filter", .name "Any")] .empty) (.wrong ⟨0, .filter "Any"⟩)
#guard filters_that_stop

/-- spec 070 FR15: as many bytes as the limit allows come out of a filter, and one more doesn't. -/
def decoded_data_have_a_limit : Bool :=
  let data := bytes 5000 2 200
  let runs : ByteArray := ⟨(Encode.runLength (data.size + 1) data.toList []).toArray⟩
  [("FlateDecode", stored data), ("LZWDecode", Encode.lzw data), ("RunLengthDecode", runs)].all fun (name, encoded) =>
    let read (limit : Nat) := decodedAs [("Filter", .name name)] encoded { data := limit }
    (match read 5000 with | .ok found => found == data | .error _ => false) && stops (read 4999) (.limit "decoded data")
#guard decoded_data_have_a_limit

end Pdf.FilterTest
