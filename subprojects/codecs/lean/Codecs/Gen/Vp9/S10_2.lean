-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 10.2 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 10.2. -/
def b_width_log2_lookup : Table where
  name := "b_width_log2_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 3 (0) [
    0x48db491240]

/-- Vp9 10.2. -/
def b_height_log2_lookup : Table where
  name := "b_height_log2_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 3 (0) [
    0x471a68a208]

/-- Vp9 10.2. -/
def num_4x4_blocks_wide_lookup : Table where
  name := "num_4x4_blocks_wide_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 4 (1) [
    0xff77733311100]

/-- Vp9 10.2. -/
def num_4x4_blocks_high_lookup : Table where
  name := "num_4x4_blocks_high_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 4 (1) [
    0xf7f7373131010]

/-- Vp9 10.2. -/
def mi_width_log2_lookup : Table where
  name := "mi_width_log2_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 2 (0) [
    0x3ea5400]

/-- Vp9 10.2. -/
def num_8x8_blocks_wide_lookup : Table where
  name := "num_8x8_blocks_wide_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 3 (1) [
    0x7edb248000]

/-- Vp9 10.2. -/
def mi_height_log2_lookup : Table where
  name := "mi_height_log2_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 2 (0) [
    0x3b99100]

/-- Vp9 10.2. -/
def num_8x8_blocks_high_lookup : Table where
  name := "num_8x8_blocks_high_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 3 (1) [
    0x77d9641000]

/-- Vp9 10.2. -/
def size_group_lookup : Table where
  name := "size_group_lookup"
  «section» := "10.2"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [13] 2 (0) [
    0x3fea540]

/-- Vp9 10.2. -/
def tx_mode_to_biggest_tx_size : Table where
  name := "tx_mode_to_biggest_tx_size"
  «section» := "10.2"
  sizes := [.name "TX_MODES"]
  values := .written (.list [.name "TX_4X4", .name "TX_8X8", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32"])

/-- Vp9 10.2. -/
def subsize_lookup : Table where
  name := "subsize_lookup"
  «section» := "10.2"
  sizes := [.name "PARTITION_TYPES", .name "BLOCK_SIZES"]
  values := .written (.list [.list [.name "BLOCK_4X4", .name "BLOCK_4X8", .name "BLOCK_8X4", .name "BLOCK_8X8", .name "BLOCK_8X16", .name "BLOCK_16X8", .name "BLOCK_16X16", .name "BLOCK_16X32", .name "BLOCK_32X16", .name "BLOCK_32X32", .name "BLOCK_32X64", .name "BLOCK_64X32", .name "BLOCK_64X64"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X32"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X64"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X32"]])

/-- Vp9 10.2. -/
def coefband_4x4 : Table where
  name := "coefband_4x4"
  «section» := "10.2"
  sizes := [.num 16]
  values := .numbers [16] 3 (0) [
    0xb6c91b6d2448]

/-- Vp9 10.2. -/
def coefband_8x8plus : Table where
  name := "coefband_8x8plus"
  «section» := "10.2"
  sizes := [.num 1024]
  values := .numbers [1024] 3 (0) [
    0xb6db6db6db6db6db6db6db6db6db6db6c92492491b6d2448,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d,
    0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d]

/-- Vp9 10.2. -/
def energy_class : Table where
  name := "energy_class"
  «section» := "10.2"
  sizes := [.num 12]
  values := .numbers [12] 3 (0) [
    0xb6db23688]

/-- Vp9 10.2. -/
def mode2txfm_map : Table where
  name := "mode2txfm_map"
  «section» := "10.2"
  sizes := [.name "MB_MODE_COUNT"]
  values := .written (.list [.name "DCT_DCT", .name "ADST_DCT", .name "DCT_ADST", .name "DCT_DCT", .name "ADST_ADST", .name "ADST_DCT", .name "DCT_ADST", .name "DCT_ADST", .name "ADST_DCT", .name "ADST_ADST", .name "DCT_DCT", .name "DCT_DCT", .name "DCT_DCT", .name "DCT_DCT"])

end Codecs.Vp9
