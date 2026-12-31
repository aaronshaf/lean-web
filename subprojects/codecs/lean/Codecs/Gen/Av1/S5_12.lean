-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.12 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.12.1. -/
def tile_list_obu : Function where
  name := "tile_list_obu"
  «section» := "5.12.1"
  parameters := []
  body := [
    .read (.name "output_frame_width_in_tiles_minus_1") (some (.call "f" [.num 8])),
    .read (.name "output_frame_height_in_tiles_minus_1") (some (.call "f" [.num 8])),
    .read (.name "tile_count_minus_1") (some (.call "f" [.num 16])),
    .forLoop (.assign (.name "tile") .is (.num 0)) (.between .le (.name "tile") (.name "tile_count_minus_1")) (.step (.after (.name "tile") true))
      (.step (.call "tile_list_entry" []))]

/-- Av1 5.12.2. -/
def tile_list_entry : Function where
  name := "tile_list_entry"
  «section» := "5.12.2"
  parameters := []
  body := [
    .read (.name "anchor_frame_idx") (some (.call "f" [.num 8])),
    .read (.name "anchor_tile_row") (some (.call "f" [.num 8])),
    .read (.name "anchor_tile_col") (some (.call "f" [.num 8])),
    .read (.name "tile_data_size_minus_1") (some (.call "f" [.num 16])),
    .assign (.name "N") .is (.between .times (.num 8) (.paren (.between .plus (.name "tile_data_size_minus_1") (.num 1)))),
    .read (.name "coded_tile_data") (some (.call "f" [.name "N"]))]

end Codecs.Av1
