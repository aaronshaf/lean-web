import Images.Gen.Jpeg.EncoderControl
import Images.Gen.Jpeg.Typical

/-!
# Encoding a JPEG file (T.81, clause 6, annexes E, J and K)

An encoder is free to choose its process, its tables and its scans. `encode` writes what a `Plan` asks for, and here are plans for the processes of T.81 with the tables of annex K, and the
procedure of §K.2, which makes a table of Huffman codes from how often each value comes.
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-- A picture: its columns and lines, and its components in their order. -/
structure Picture where
  width : Nat
  height : Nat
  components : Array Plane
deriving Repr, Inhabited

/-- The file that a chart writes. -/
private def written (chart : M Unit) (e : Encoding) (installed : Installed := {}) : Except Stop ByteArray := match chart.run { e, d := { installed } } with
  | .ok _ m => .ok m.data
  | .error why _ => .error why

/-- A picture as a file with one frame, and segments that stand in front of it (figure E.1). Tables that a decoder has already need not be in the plan: that is the abbreviated format (§B.4). -/
def encode (picture : Picture) (plan : Plan) (segments : Array (Marker × ByteArray) := #[]) (installed : Installed := {}) : Except Stop ByteArray :=
  written Plain.Encode_image { X := picture.width, Y := picture.height, source := picture.components, plan, segments } installed

/-- A picture as frames that follow each other, the first one without differences and the others with them (figure J.1). From one to the next it stays as it is or grows by a factor of two, which is all that an EXP
segment can say, and the last one has its whole size. -/
def encodeLevels (picture : Picture) (levels : Array Level) (segments : Array (Marker × ByteArray) := #[]) : Except Stop ByteArray :=
  let isNext (before own : Nat) : Bool := own = before || own + 1 = before
  let isPlan : Bool := match levels.toList with
    | [] => false
    | first :: rest => !first.plan.coding.isDifferential && rest.all (·.plan.coding.isDifferential) && ((first :: rest).getLast?.map fun own => (own.smallerH, own.smallerV)) = some (0, 0) &&
      ((first :: rest).zip rest).all fun (before, own) => isNext before.smallerH own.smallerH && isNext before.smallerV own.smallerV
  if isPlan then written Hierarchical.Encode_image { picture := picture.components, levels, segments } else .error .plan

/-- Tables alone: the abbreviated format for these (§B.5). -/
def encodeTables (plan : Plan) : Except Stop ByteArray := written (do Encoder.Append_SOI; Encoder.appendTablesOf plan; Encoder.Append_EOI) {}

/-! ## Tables from a tally (§K.2) -/

/-- A Huffman table for values that come so often, 256 numbers, by figures K.1 to K.4: no code is longer than 16 bits, and none has ones alone. -/
def tableFor (Tc Th : Nat) (tally : Array Nat) : Except Stop HuffmanTable :=
  let count (size : Nat) (value : Nat → Option Int) : Numbers := .ofFn fun i : Fin size => value i.val
  let r : Registers :=
    { FREQ := count 257 fun i => some (if i = 256 then 1 else (tally.getD i 0 : Nat)), CODESIZE := count 257 fun _ => some 0, OTHERS := count 257 fun _ => some (-1)
      BITS := count 33 fun _ => some 0 }
  match (do Code_size; Count_BITS; Sort_input : M Unit).run { r } with
  | .ok _ m =>
    let L : Array Nat := .ofFn fun i : Fin 16 => ((m.r.BITS.getD (i.val + 1) none).getD 0).toNat
    .ok { Tc, Th, L, V := .ofFn fun i : Fin (L.foldl (· + ·) 0) => ((m.r.HUFFVAL.getD i.val none).getD 0).toNat }
  | .error why _ => .error why

/-! ## Plans -/

/-- A table of annex K for a class and a place. -/
def _root_.Images.Gen.Jpeg.Huffman.at (table : Huffman) (Tc Th : Nat) : HuffmanTable := { Tc, Th, L := table.BITS, V := table.HUFFVAL }

/-- A quantization table of annex K, whose numbers stand row by row there and in the zig-zag order in a file (§B.2.4.1), times a factor over 2. -/
def quantizationOf (rows : Array Nat) (Tq : Nat) (halves : Nat := 2) (Pq : Nat := 0) : QuantizationTable :=
  { Pq, Tq, Q := .ofFn fun k : Fin 64 => min (max ((rows.getD (placeOf k.val) 1 * halves + 1) / 2) 1) (if Pq = 0 then 255 else 65535) }

/-- Components numbered from 1, with these factors and quantization tables. -/
def componentsOf (all : List (Nat × Nat × Nat)) : Array FrameComponent := (all.mapIdx fun i (H, V, Tq) => { C := i + 1, H, V, Tq : FrameComponent }).toArray

/-- A scan of all components, the first one with the tables 0 and every other one with the tables 1. -/
def together (count : Nat) (Ss : Nat := 0) (Se : Nat := 63) (Ah Al : Nat := 0) : Pass := { members := .ofFn fun i : Fin count => (i.val, min i.val 1, min i.val 1), Ss, Se, Ah, Al }

/-- The baseline process with the tables of annex K, for one component or for luminance and two of chrominance (§K.1, §K.3). -/
def baseline (factors : List (Nat × Nat) := [(1, 1)]) (halves : Nat := 2) : Plan :=
  { components := componentsOf (factors.mapIdx fun i (H, V) => (H, V, min i 1))
    quantization := #[quantizationOf luminanceQuantization 0 halves, quantizationOf chrominanceQuantization 1 halves]
    huffman := #[luminanceDc.at 0 0, luminanceAc.at 1 0, chrominanceDc.at 0 1, chrominanceAc.at 1 1], passes := #[together factors.length] }

end Images.Jpeg
