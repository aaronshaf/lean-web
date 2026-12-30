import Codecs.Gen.Av1.Facts
import Codecs.Notation.Link

/-!
# What a stream says beside its frames

The metadata of AV1 (§6.7), as a container or an application wants them, and the structures of layers that have a name (§6.7.5).
-/

namespace Codecs.Av1

open Notation

/-- A chromaticity, in 65536ths (§6.7.4). -/
structure Chromaticity where
  x : Nat
  y : Nat
deriving Repr, DecidableEq, Inhabited

/-- One picture of a group that comes again and again (§6.7.6.1). -/
structure GroupPicture where
  temporal : Nat
  /-- Whether nothing behind it is made from a picture of a higher layer in time before it: a decoder can go on with that layer here. -/
  switchesInTime : Bool
  /-- The same for the layers in space of this picture. -/
  switchesInSpace : Bool
  /-- How many pictures before it those are that it is made from, counting only its own layer in space. -/
  references : List Nat
deriving Repr, DecidableEq, Inhabited

/-- How the layers of a stream are made from each other. Whoever leaves some of them out can ask it (§6.7.5, §6.7.6.1). -/
structure Scalability where
  /-- The layers in space, and those in time. -/
  spatialLayers : Nat
  temporalLayers : Nat
  /-- How much wider a layer is than the one below it, in halves: 4 for twice as wide, 3 for one and a half times. None where the stream gives sizes or says nothing. -/
  halves : Option Nat := none
  /-- Whether a layer in space is made from the one below it; at key frames alone when `atKeys`. -/
  isLayered : Bool := false
  atKeys : Bool := false
  /-- Whether the layers in space have their layers in time at other pictures. -/
  isShifted : Bool := false
  /-- The largest size of the frames of each layer in space, when the stream gives it. -/
  sizes : Option (List (Nat × Nat)) := none
  /-- The layer that each one is made from, none for a layer that is made from no other, when the stream gives it. -/
  uses : Option (List (Option Nat)) := none
  /-- The pictures of a group. Without them there is one layer in time, or no order that comes again. -/
  group : List GroupPicture := []
deriving Repr, DecidableEq, Inhabited

/-- The rows of a table as it is printed. -/
def rows (unit : String) : List (List String) := (printed.lookup unit).getD []

/-- What a structure with a name is, by its number: what the table of §6.7.5 says, and what the names say of the drawings beside it. In the ones with `S` no layer in space is
made from another, and in those with `KEY` this is so but for key frames. None for the numbers that are reserved, and for the one that the stream describes itself. -/
def Scalability.of (mode : Nat) : Option Scalability := do
  let row ← (rows "6.7.5/table-1").find? (·.head? == some (toString mode))
  let name ← row[1]?
  let [_, spatial, ratio, temporal, uses] ← (rows "6.7.5/table-2").find? (·.head? == some name) | none
  return {
    spatialLayers := ← spatial.toNat?
    temporalLayers := ← temporal.toNat?
    halves := if ratio == "2:1" then some 4 else if ratio == "1.5:1" then some 3 else none
    isLayered := uses == "Yes"
    atKeys := (name.splitOn "_KEY").length > 1
    isShifted := name.endsWith "_SHIFT" }

/-- A time of day at which something was shown first, taken or meant to be shown (§6.7.7). -/
structure Timecode where
  /-- How values of `frames` are left out, by the number of a table. It "should" be the same for all pictures of a sequence: that is for whoever writes one, and no stream is wrong where it is not. -/
  counting : Nat
  /-- Whether the time since the one before means nothing. -/
  isApart : Bool
  /-- Whether a value of `frames` was left out before this one. -/
  hasDropped : Bool
  hours : Option Nat
  minutes : Option Nat
  seconds : Option Nat
  frames : Nat
  /-- How many ticks are added to the time that the others say: 0 when the stream says none. -/
  offset : Nat
  /-- In ticks of the clock; none when the stream has no clock. -/
  time : Option Int
deriving Repr, DecidableEq, Inhabited

/-- One OBU of metadata (§6.7.1). -/
inductive Metadata where
  /-- The brightest pixel, and the largest mean of a frame, in candelas per square meter (§6.7.3). -/
  | light (most mean : Nat)
  /-- The display that the colors were made on: red, green, blue and white, and its luminance in 256ths and in 16384ths of a candela per square meter (§6.7.4). -/
  | mastering (red green blue white : Chromaticity) (most least : Nat)
  | scalability (mode : Nat) (own : Option Scalability)
  /-- A message of ITU-T T.35: the code of the country, its second byte when it has one, and the bytes that the country's rules give a meaning (§6.7.2). -/
  | message (country : Nat) (extension : Option Nat) (payload : ByteArray)
  | time (own : Timecode)
  /-- One that has no meaning here, by its number: a decoder passes over it. -/
  | other (type : Nat)
deriving Inhabited

/-- An OBU of metadata, the temporal unit in which it stands, by its number, and the layer that it is about. Without one it is about all of them, from where it stands on (§6.7.1). -/
structure OfLayer where
  unit : Nat
  layer : Option (Nat × Nat)
  own : Metadata
deriving Inhabited

/-- What the OBU of metadata says that was read last, without its layer. `stop` is the bit behind the OBU. -/
def saysNow (l : Linked) (s : Notation.State) (stop : Nat) : Option Metadata := do
  let number (x : String) : Option Nat := (l.number x s).map (·.toNat)
  let at_ (x : String) (i : Nat) : Nat := ((l.array x s).number i).toNat
  let type ← number "metadata_type"
  match type with
    | 1 => return .light (← number "max_cll") (← number "max_fall")
    | 2 =>
      let color (i : Nat) : Chromaticity := ⟨at_ "primary_chromaticity_x" i, at_ "primary_chromaticity_y" i⟩
      return .mastering (color 0) (color 1) (color 2) ⟨← number "white_point_chromaticity_x", ← number "white_point_chromaticity_y"⟩ (← number "luminance_max") (← number "luminance_min")
    | 3 =>
      let mode ← number "scalability_mode_idc"
      if mode != 14 then return .scalability mode (Scalability.of mode)
      let layers := (← number "spatial_layers_cnt_minus_1") + 1
      let has (x : String) : Bool := number x == some 1
      let count := if has "temporal_group_description_present_flag" then (number "temporal_group_size").getD 0 else 0
      let group := (List.range count).map fun i : Nat => {
        temporal := at_ "temporal_group_temporal_id" i
        switchesInTime := at_ "temporal_group_temporal_switching_up_point_flag" i == 1
        switchesInSpace := at_ "temporal_group_spatial_switching_up_point_flag" i == 1
        references := (List.range (at_ "temporal_group_ref_cnt" i)).map fun j : Nat => (((l.array "temporal_group_ref_pic_diff" s).array (i : Nat)).number j).toNat : GroupPicture }
      return .scalability mode (some {
        spatialLayers := layers
        temporalLayers := group.foldl (init := 1) fun most one => max most (one.temporal + 1)
        sizes := if has "spatial_layer_dimensions_present_flag" then
          some ((List.range layers).map fun i => (at_ "spatial_layer_max_width" i, at_ "spatial_layer_max_height" i)) else none
        uses := if has "spatial_layer_description_present_flag" then
          some ((List.range layers).map fun i => let from_ := at_ "spatial_layer_ref_id" i; if from_ == 255 then none else some from_) else none
        isLayered := has "spatial_layer_description_present_flag" && (List.range layers).any fun i => at_ "spatial_layer_ref_id" i != 255
        group })
    | 4 =>
      let country ← number "itu_t_t35_country_code"
      let extension := if country == 255 then number "itu_t_t35_country_code_extension_byte" else none
      -- The bytes behind the codes, up to the last one that is not zero, which has the trailing bit alone or with data before it (§5.8.2).
      let bytes := (s.input.extract ((← number "Payload_Start") / 8) (stop / 8)).toList
      let bytes := (bytes.reverse.dropWhile (· == 0)).reverse
      let bytes := if bytes.getLast? == some 0x80 then bytes.dropLast else bytes
      return .message country extension ⟨bytes.toArray⟩
    | 5 =>
      let time := if number "timing_info_present_flag" == some 1 then
        (l.asked "clock_timestamp" [] { s with signal := .on }).1 else none
      return .time {
        counting := ← number "counting_type", isApart := number "discontinuity_flag" == some 1, hasDropped := number "cnt_dropped_flag" == some 1
        hours := number "hours_value", minutes := number "minutes_value", seconds := number "seconds_value", frames := ← number "n_frames", time
        offset := if number "time_offset_length" == some 0 then 0 else (number "time_offset_value").getD 0 }
    | other => return .other other

/-- What the OBU of metadata says that was read last, and the layer that it is about. -/
def metadata (l : Linked) (s : Notation.State) (stop unit : Nat) : Option OfLayer := do
  let own ← saysNow l s stop
  let layer := match l.number "obu_extension_flag" s, l.number "temporal_id" s, l.number "spatial_id" s with
    | some 1, some temporal, some spatial => some (temporal.toNat, spatial.toNat)
    | _, _, _ => none
  return { unit, layer, own }

end Codecs.Av1
