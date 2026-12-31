-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section B.2 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 B.2. -/
def bitstream : Function where
  name := "bitstream"
  «section» := "B.2"
  parameters := []
  body := [
    .whileLoop (.call "more_data_in_bitstream" [])
      (.block [
        .read (.name "temporal_unit_size") (some (.call "leb128" [])),
        .step (.call "temporal_unit" [.name "temporal_unit_size"])])]

/-- Av1 B.2. -/
def temporal_unit : Function where
  name := "temporal_unit"
  «section» := "B.2"
  parameters := ["sz"]
  body := [
    .whileLoop (.between .gt (.name "sz") (.num 0))
      (.block [
        .read (.name "frame_unit_size") (some (.call "leb128" [])),
        .assign (.name "sz") .minus (.name "Leb128Bytes"),
        .step (.call "frame_unit" [.name "frame_unit_size"]),
        .assign (.name "sz") .minus (.name "frame_unit_size")])]

/-- Av1 B.2. -/
def frame_unit : Function where
  name := "frame_unit"
  «section» := "B.2"
  parameters := ["sz"]
  body := [
    .whileLoop (.between .gt (.name "sz") (.num 0))
      (.block [
        .read (.name "obu_length") (some (.call "leb128" [])),
        .assign (.name "sz") .minus (.name "Leb128Bytes"),
        .step (.call "open_bitstream_unit" [.name "obu_length"]),
        .assign (.name "sz") .minus (.name "obu_length")])]

end Codecs.Av1
