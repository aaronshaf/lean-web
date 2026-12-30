import Images.Gen.Jpeg.Marker
import Images.Gen.Jpeg.Registers
import Images.Jpeg.Samples
import Images.Limits

/-!
# What a coder of JPEG remembers (T.81, annexes B and E)

The charts of T.81 share their registers. Beside these a decoder has tables, which files install in one of four places each (§B.2.4), the frame and the scan that it is in, and
what it has found wrong. An encoder has the image and what it was asked to do.
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-- A list of the charts: a number for each index, or none where nobody has set one. -/
abbrev Numbers := Array (Option Int)

/-! ## Tables -/

/-- The bounds of a table for the coding of differences, `L` and `U`, and the one of a table for AC coefficients, `Kx`: a file sets them (§B.2.4.3), and these are what
they are before that (§F.1.4.4.1.4, §F.1.4.4.2.1 and §H.1.2.3.3). -/
structure Conditions where
  L : Nat := 0
  U : Nat := 1
  Kx : Nat := 5
deriving Repr, DecidableEq, Inhabited

/-- The lists that annex C and figure F.15 make of a Huffman table: those for the decoder, and those for the encoder. -/
structure Codes where
  table : HuffmanTable
  HUFFVAL : Numbers
  MINCODE : Numbers
  MAXCODE : Numbers
  VALPTR : Numbers
  EHUFCO : Numbers
  EHUFSI : Numbers
deriving Repr, Inhabited

/-- The tables that are installed. A new one takes the place of the one before it, and each stays for all that comes, also for the next images in the abbreviated format
(§B.2.4, §B.2.4.1, §B.2.4.2, §B.4). -/
structure Installed where
  quantization : Array (Option QuantizationTable) := .replicate 4 none
  /-- For DC coefficients and for the lossless process, by Th. -/
  dc : Array (Option Codes) := .replicate 4 none
  ac : Array (Option Codes) := .replicate 4 none
  /-- L and U are those of the DC table with this number, and Kx is that of the AC table. -/
  conditions : Array Conditions := .replicate 4 {}
deriving Repr, Inhabited

/-! ## Frames and scans -/

/-- A component of a frame, with all that has been decoded of it. -/
structure Component where
  header : FrameComponent
  /-- How many units there is room for in a row. -/
  across : Nat
  /-- How many rows of units. -/
  down : Nat
  /-- The quantization table that was installed when its first scan began (§B.2.2). -/
  table : Option QuantizationTable := none
  /-- Up to which bit each of the 64 coefficients is known, Al, and none where no scan had it (§B.2.3). -/
  known : Array (Option Nat) := .replicate 64 none
deriving Repr, Inhabited

/-- A frame: a pass through the data of some components with one process (§3.1.59). -/
structure Frame where
  coding : Coding
  header : FrameHeader
  /-- The number of lines, which the frame header says, or a DNL segment behind the first scan (§B.2.5). It is 0 as long as nobody knows it. -/
  lines : Nat
  /-- For how many lines there is room. It grows with the scan as long as nobody knows how many there are. -/
  room : Nat := 0
  components : Array Component := #[]
  /-- How many scans have begun. -/
  scans : Nat := 0
deriving Repr, Inhabited

/-- A scan: a pass through the data of one or more components (§3.1.114). -/
structure Scan where
  header : ScanHeader := default
  /-- Which components of the frame it has. -/
  members : Array Nat := #[]
  order : Order := default
  /-- How many minimum coded units are behind it. -/
  done : Nat := 0
  /-- The first one of this restart interval. -/
  first : Nat := 0
  /-- Of each component the DC value before, PRED, and the difference before, Da (§F.1.1.5.1, §F.1.4.4.1.2). -/
  before : Array Int := #[]
  differences : Array Int := #[]
deriving Repr, Inhabited

namespace Frame

/-- The headers of the components. -/
def headers (f : Frame) : Array FrameComponent := f.header.components

/-- How many numbers a unit has. -/
def unitSize (f : Frame) : Nat := side f.coding.process ^ 2

/-- The headers of the components that a scan has. -/
def headersOf (f : Frame) (members : Array Nat) : Array FrameComponent := members.map fun i => f.headers.getD i default

/-- For how many lines of the image some rows of a scan have all samples. -/
def linesOf (f : Frame) (members : Array Nat) (rows : Nat) : Nat := match (f.headersOf members).toList with
  | [c] => rows * side f.coding.process * mostV f.headers / c.V
  | _ => rows * side f.coding.process * mostV f.headers

/-- The order of the units of a scan of these components, for so many lines. -/
def orderOf (f : Frame) (members : Array Nat) (lines : Nat) : Order := .of f.headers f.coding.process f.header.X lines (f.headersOf members)

end Frame

/-! ## What is wrong -/

/-- What ends a run. -/
inductive Stop where
  /-- There are fewer bytes than it takes. -/
  | input
  /-- A marker stands where the bits of a code are expected, with this second byte. -/
  | marker (code : UInt8)
  /-- The number of lines came, and with it the end of the scan (§F.2.2.5). -/
  | lines
  /-- It asks for a number of a list that nobody has set. -/
  | nothing (list : String) (index : Int)
  /-- It goes to a box that is not there. -/
  | nowhere
  /-- It has gone from box to box 2³² times. -/
  | endless
  /-- The data do not begin with the marker of an image (§E.2.1). -/
  | noImage
  /-- They have tables and no frame: the abbreviated format for these (§B.5). -/
  | onlyTables
  /-- A segment has not the form of its marker, this one. -/
  | segment (code : UInt8)
  /-- A marker stands where it cannot be. -/
  | misplaced (code : UInt8)
  /-- The image is none of the hierarchical mode, so the other chart is for it (figure J.3). -/
  | plain
  /-- A component that the frame does not have, or a table that nobody has installed: its class, 0 for DC and 1 for AC, and its place. -/
  | noComponent (id : Nat)
  | noTable (kind place : Nat)
  /-- The image is larger than whoever asks allows. -/
  | limit (which : Limit)
  /-- What an encoder was asked for is no plan for a file. -/
  | plan
deriving Repr, DecidableEq

/-- What is wrong with a file, where decoding goes on. -/
inductive Problem where
  /-- A parameter that has another value than its table allows for the process (§B.2.2 to §B.3.3). -/
  | parameter (which : Parameter)
  /-- Two components with one identifier (§B.2.2, §B.2.3), or components in another order than in the frame header (§A.2). -/
  | components
  /-- Components of a scan of several that have more than ten units in a group (§B.2.3). -/
  | tooManyUnits
  /-- Bytes between two segments that are none of a marker. -/
  | skipped (count : Nat)
  /-- A marker that cannot be where it is, whose segment is passed over. -/
  | misplaced (code : UInt8)
  /-- The data of a restart interval end early, or are none that an encoder writes: with what ended it (§F.2.4.4). -/
  | damaged (interval : Nat) (why : Stop)
  /-- Another restart marker than the next one (§F.2.4.4). -/
  | restart (expected found : Nat)
  /-- A scan that ends before all of its units are there. -/
  | incomplete
  /-- The number of lines behind the first scan is not that of the rows that it has (§B.2.5). -/
  | lines
  /-- Scans that do not follow each other as those of a progressive frame do: a band again from its beginning, one that begins in the middle, or AC coefficients before the DC
  coefficient (§B.2.3, §G.1.1.1.1, §G.1.1.1.2). -/
  | progression
  /-- A restart interval of the lossless process that is no whole number of rows (§H.1.1). -/
  | restartInterval
  /-- A quantization table with numbers of 16 bits for samples of 8 (§B.2.4.1). -/
  | precision
  /-- A quantization table that comes between the scans of a component that needs it (§B.2.2, §B.2.4). -/
  | tableChanged
  /-- No quantization table where a frame header asks for one: what comes out is not said (§B.2.4.1). -/
  | noQuantization (place : Nat)
  /-- Frames that cannot be together in one image, or other sizes than that of the whole one (§B.3.1, annex J). -/
  | hierarchy
deriving Repr, DecidableEq

/-! ## A decoder and an encoder -/

/-- What a decoder remembers of a frame when others follow it, for the frames of one image go together (annex J). -/
structure Past where
  coding : Coding
  precision : Nat
  /-- The identifiers of its components. -/
  ids : List Nat
  /-- Whether one of its scans leaves bits to later ones or adds some: successive approximation (§G.1.1.1.2). -/
  isApproximated : Bool := false
deriving Repr, Inhabited

/-- What a decoder remembers beside the registers. -/
structure Decoding where
  installed : Installed := {}
  /-- The restart interval, 0 for none (§B.2.4.4). -/
  Ri : Nat := 0
  /-- The marker at which it is. The next byte is the one behind it. -/
  marker : Option Marker := none
  /-- The DHP segment: the size of the whole image in the hierarchical mode (§B.3.2). -/
  whole : Option FrameHeader := none
  /-- What the EXP segment before the next frame asks for (§B.3.3). -/
  expansion : Option Expansion := none
  frame : Option Frame := none
  /-- All frames that have begun, this one too. -/
  past : Array Past := #[]
  scan : Scan := {}
  /-- Whether the rest of the restart interval cannot be decoded, or nothing is left of the scan. -/
  isLost : Bool := false
  /-- The components as far as frames have made them, in the hierarchical mode (§J.2.1), by their identifiers. -/
  references : Array (Nat × Plane) := #[]
  /-- By which EXP segment, or none, they have grown for this frame, and how wide and high each was before. -/
  growth : Option (Nat × Nat × List (Nat × Nat × Nat)) := none
  /-- The comments and the segments of applications, in their order. -/
  segments : Array (Marker × ByteArray) := #[]
  /-- How many of them stand in front of the first scan, once that has begun. -/
  ahead : Option Nat := none
  problems : Array Problem := #[]
  limits : Limits := {}
deriving Inhabited

/-- The number of lines is known now, and with it how many units the scan has (§B.2.5, §F.2.2.5). -/
def Decoding.withLines (d : Decoding) (lines : Nat) : Decoding :=
  { d with frame := d.frame.map fun f => { f with lines }, scan := match d.frame with
    | some f => { d.scan with order := f.orderOf d.scan.members lines }
    | none => d.scan }

/-- What a scan of an encoder has: components by their place in the frame, each with its tables, and which coefficients, or which predictor and point transform. -/
structure Pass where
  members : Array (Nat × Nat × Nat)
  Ss : Nat := 0
  Se : Nat := 63
  Ah : Nat := 0
  Al : Nat := 0
deriving Repr, Inhabited

/-- What an encoder is asked to do for a frame. -/
structure Plan where
  coding : Coding := { process := .baseline, isDifferential := false, isArithmetic := false }
  P : Nat := 8
  /-- Identifier, factors and quantization table of each component. -/
  components : Array FrameComponent
  /-- The tables that are written in front of the frame. -/
  quantization : Array QuantizationTable := #[]
  huffman : Array HuffmanTable := #[]
  conditionings : Array Conditioning := #[]
  Ri : Nat := 0
  passes : Array Pass
  /-- Whether the frame header says no number of lines, so that a DNL segment does behind the first scan. -/
  linesLater : Bool := false
deriving Repr, Inhabited

/-- A frame of the hierarchical mode: what is asked for, and by how much its picture is smaller than the whole one, as powers of two (§J.1.1). -/
structure Level where
  plan : Plan
  smallerH : Nat := 0
  smallerV : Nat := 0
deriving Repr, Inhabited

/-- What an encoder remembers beside the registers. -/
structure Encoding where
  X : Nat := 0
  Y : Nat := 0
  /-- What the next frame codes: samples, or differences. -/
  source : Array Plane := #[]
  plan : Plan := default
  installed : Installed := {}
  /-- Of a frame with blocks, the quantized coefficients in the order of the zig-zag sequence, and of a lossless one the samples, for each component. -/
  frame : Option Frame := none
  /-- The pass that is written, by its number, and the scan of it. -/
  pass : Nat := 0
  scan : Scan := {}
  /-- What goes in front of the image: segments of applications and comments. -/
  segments : Array (Marker × ByteArray) := #[]
  /-- The hierarchical mode: the whole picture, the frames, the one that is written, and the components as a decoder has them so far. -/
  picture : Array Plane := #[]
  levels : Array Level := #[]
  level : Nat := 0
  references : Array Plane := #[]
  deriving Inhabited

end Images.Jpeg
