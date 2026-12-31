-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 7.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 7.4.1, from its words. -/
def rbsp : Function where
  name := "rbsp"
  «section» := "7.4.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "nal_unit_type") (.num 1))
      (.step (.call "slice_layer_without_partitioning_rbsp" []))
      (.branch (.between .eq (.name "nal_unit_type") (.num 2))
        (.step (.call "slice_data_partition_a_layer_rbsp" []))
        (.branch (.between .eq (.name "nal_unit_type") (.num 3))
          (.step (.call "slice_data_partition_b_layer_rbsp" []))
          (.branch (.between .eq (.name "nal_unit_type") (.num 4))
            (.step (.call "slice_data_partition_c_layer_rbsp" []))
            (.branch (.between .eq (.name "nal_unit_type") (.num 5))
              (.step (.call "slice_layer_without_partitioning_rbsp" []))
              (.branch (.between .eq (.name "nal_unit_type") (.num 6))
                (.step (.call "sei_rbsp" []))
                (.branch (.between .eq (.name "nal_unit_type") (.num 7))
                  (.step (.call "seq_parameter_set_rbsp" []))
                  (.branch (.between .eq (.name "nal_unit_type") (.num 8))
                    (.step (.call "pic_parameter_set_rbsp" []))
                    (.branch (.between .eq (.name "nal_unit_type") (.num 9))
                      (.step (.call "access_unit_delimiter_rbsp" []))
                      (.branch (.between .eq (.name "nal_unit_type") (.num 10))
                        (.step (.call "end_of_seq_rbsp" []))
                        (.branch (.between .eq (.name "nal_unit_type") (.num 11))
                          (.step (.call "end_of_stream_rbsp" []))
                          (.branch (.between .eq (.name "nal_unit_type") (.num 12))
                            (.step (.call "filler_data_rbsp" []))
                            (.branch (.between .eq (.name "nal_unit_type") (.num 13))
                              (.step (.call "seq_parameter_set_extension_rbsp" []))
                              (.branch (.between .eq (.name "nal_unit_type") (.num 14))
                                (.step (.call "prefix_nal_unit_rbsp" []))
                                (.branch (.between .eq (.name "nal_unit_type") (.num 15))
                                  (.step (.call "subset_seq_parameter_set_rbsp" []))
                                  (.branch (.between .eq (.name "nal_unit_type") (.num 16))
                                    (.step (.call "depth_parameter_set_rbsp" []))
                                    (.branch (.between .eq (.name "nal_unit_type") (.num 19))
                                      (.step (.call "slice_layer_without_partitioning_rbsp" []))
                                      (.branch (.between .eq (.name "nal_unit_type") (.num 20))
                                        (.step (.call "slice_layer_extension_rbsp" []))
                                        (.branch (.between .eq (.name "nal_unit_type") (.num 21))
                                          (.step (.call "slice_layer_extension_rbsp" [])) .skip))))))))))))))))))]

/-- H264 7.4.1.2.1, from its words. -/
def picture_of_slice : Function where
  name := "picture_of_slice"
  «section» := "7.4.1.2.1"
  parameters := []
  body := [
    .assign (.name "address") .is (.call "ue" []),
    .assign (.name "type") .is (.call "ue" []),
    .give (some (.call "ue" []))]

/-- H264 7.4.1.2.1, from its words. -/
def sequence_of_picture : Function where
  name := "sequence_of_picture"
  «section» := "7.4.1.2.1"
  parameters := []
  body := [
    .assign (.name "own") .is (.call "ue" []),
    .give (some (.call "ue" []))]

/-- H264 7.4.2.1.1, from its words. -/
def use_default_list : Function where
  name := "use_default_list"
  «section» := "7.4.2.1.1"
  parameters := ["i"]
  body := [
    .branch (.between .lt (.name "i") (.num 6))
      (.assign (.at (.name "ScalingList4x4") (.name "i")) .is (.choice (.between .lt (.name "i") (.num 3)) (.name "Default_4x4_Intra") (.name "Default_4x4_Inter")))
      (.assign (.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6))) .is (.choice (.between .eq (.between .mod (.name "i") (.num 2)) (.num 0)) (.name "Default_8x8_Intra") (.name "Default_8x8_Inter")))]

/-- H264 7.4.2.1.1, from its words. -/
def use_list_before : Function where
  name := "use_list_before"
  «section» := "7.4.2.1.1"
  parameters := ["i"]
  body := [
    .branch (.between .lt (.name "i") (.num 6))
      (.assign (.at (.name "ScalingList4x4") (.name "i")) .is (.at (.name "ScalingList4x4") (.between .minus (.name "i") (.num 1))))
      (.assign (.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6))) .is (.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 8))))]

/-- H264 7.4.2.1.1, from its words. -/
def is_first_list : Function where
  name := "is_first_list"
  «section» := "7.4.2.1.1"
  parameters := ["i"]
  body := [
    .give (some (.between .or (.between .or (.between .or (.between .eq (.name "i") (.num 0)) (.between .eq (.name "i") (.num 3))) (.between .eq (.name "i") (.num 6))) (.between .eq (.name "i") (.num 7))))]

/-- H264 7.4.2.2, from its words. -/
def bits_of_slice_group_id : Function where
  name := "bits_of_slice_group_id"
  «section» := "7.4.2.2"
  parameters := ["i"]
  body := [
    .give (some (.call "bits_for" [.between .plus (.name "num_slice_groups_minus1") (.num 1)]))]

/-- H264 7.4.3, from its words. -/
def bits_of_frame_num : Function where
  name := "bits_of_frame_num"
  «section» := "7.4.3"
  parameters := []
  body := [
    .give (some (.between .plus (.name "log2_max_frame_num_minus4") (.num 4)))]

/-- H264 7.4.3, from its words. -/
def bits_of_pic_order_cnt_lsb : Function where
  name := "bits_of_pic_order_cnt_lsb"
  «section» := "7.4.3"
  parameters := []
  body := [
    .give (some (.between .plus (.name "log2_max_pic_order_cnt_lsb_minus4") (.num 4)))]

/-- H264 7.4.3, from its words. -/
def bits_of_slice_group_change_cycle : Function where
  name := "bits_of_slice_group_change_cycle"
  «section» := "7.4.3"
  parameters := []
  body := [
    .give (some (.call "bits_for" [.between .plus (.between .over (.paren (.between .minus (.between .plus (.name "PicSizeInMapUnits") (.name "SliceGroupChangeRate")) (.num 1))) (.name "SliceGroupChangeRate")) (.num 1)]))]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_4x4_Intra : Table where
  name := "Default_4x4_Intra"
  «section» := "7.4.2.1.1"
  sizes := [.num 16]
  values := .numbers [16] 6 (6) [
    0x91f7da69a59659638e3871c0]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_4x4_Inter : Table where
  name := "Default_4x4_Inter"
  «section» := "7.4.2.1.1"
  sizes := [.num 16]
  values := .numbers [16] 5 (10) [
    0xc52918c5ce7394a51080]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_8x8_Intra : Table where
  name := "Default_8x8_Intra"
  «section» := "7.4.2.1.1"
  sizes := [.num 64]
  values := .numbers [64] 6 (6) [
    0x9228a082079e79e6db6db6d96596596575d75d75d75555555555554d34d34d34d145145144c30c30c28a28a1c51c4100]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_8x8_Inter : Table where
  name := "Default_8x8_Inter"
  «section» := "7.4.2.1.1"
  sizes := [.num 64]
  values := .numbers [64] 5 (9) [
    0xd6317bdeb5ad6739ce7294a5294210842107bdef7bdef6b5ad6b5ac6318c6294a52908420c431080]

end Codecs.H264
