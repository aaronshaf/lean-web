-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 6.8 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 6.8.2, from its words. -/
def setup_past_independence : Function where
  name := "setup_past_independence"
  «section» := "6.8.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MAX_SEGMENTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "SEG_LVL_MAX") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "FeatureData") (.name "i")) (.name "j")) .is (.num 0),
            .assign (.at (.at (.name "FeatureEnabled") (.name "i")) (.name "j")) .is (.num 0)])]),
    .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
      (.block [
        .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
          (.block [
            .assign (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col")) .is (.num 0)])]),
    .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 5)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "PrevGmParams") (.name "ref")) (.name "i")) .is (.paren (.choice (.paren (.between .eq (.between .mod (.name "i") (.num 3)) (.num 2))) (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS")) (.num 0)))])]),
    .assign (.name "loop_filter_delta_enabled") .is (.num 1),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "INTRA_FRAME")) .is (.num 1),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST_FRAME")) .is (.num 0),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST2_FRAME")) .is (.num 0),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST3_FRAME")) .is (.num 0),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "BWDREF_FRAME")) .is (.num 0),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "GOLDEN_FRAME")) .is (.before .minus (.num 1)),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "ALTREF_FRAME")) .is (.before .minus (.num 1)),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "ALTREF2_FRAME")) .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "loop_filter_mode_deltas") (.name "i")) .is (.num 0)])]

/-- Av1 6.8.2, from its words. -/
def init_non_coeff_cdfs : Function where
  name := "init_non_coeff_cdfs"
  «section» := "6.8.2"
  parameters := []
  body := [
    .assign (.name "YModeCdf") .is (.name "Default_Y_Mode_Cdf"),
    .assign (.name "UVModeCflNotAllowedCdf") .is (.name "Default_Uv_Mode_Cfl_Not_Allowed_Cdf"),
    .assign (.name "UVModeCflAllowedCdf") .is (.name "Default_Uv_Mode_Cfl_Allowed_Cdf"),
    .assign (.name "AngleDeltaCdf") .is (.name "Default_Angle_Delta_Cdf"),
    .assign (.name "IntrabcCdf") .is (.name "Default_Intrabc_Cdf"),
    .assign (.name "PartitionW8Cdf") .is (.name "Default_Partition_W8_Cdf"),
    .assign (.name "PartitionW16Cdf") .is (.name "Default_Partition_W16_Cdf"),
    .assign (.name "PartitionW32Cdf") .is (.name "Default_Partition_W32_Cdf"),
    .assign (.name "PartitionW64Cdf") .is (.name "Default_Partition_W64_Cdf"),
    .assign (.name "PartitionW128Cdf") .is (.name "Default_Partition_W128_Cdf"),
    .assign (.name "SegmentIdCdf") .is (.name "Default_Segment_Id_Cdf"),
    .assign (.name "SegmentIdPredictedCdf") .is (.name "Default_Segment_Id_Predicted_Cdf"),
    .assign (.name "Tx8x8Cdf") .is (.name "Default_Tx_8x8_Cdf"),
    .assign (.name "Tx16x16Cdf") .is (.name "Default_Tx_16x16_Cdf"),
    .assign (.name "Tx32x32Cdf") .is (.name "Default_Tx_32x32_Cdf"),
    .assign (.name "Tx64x64Cdf") .is (.name "Default_Tx_64x64_Cdf"),
    .assign (.name "TxfmSplitCdf") .is (.name "Default_Txfm_Split_Cdf"),
    .assign (.name "FilterIntraModeCdf") .is (.name "Default_Filter_Intra_Mode_Cdf"),
    .assign (.name "FilterIntraCdf") .is (.name "Default_Filter_Intra_Cdf"),
    .assign (.name "InterpFilterCdf") .is (.name "Default_Interp_Filter_Cdf"),
    .assign (.name "MotionModeCdf") .is (.name "Default_Motion_Mode_Cdf"),
    .assign (.name "NewMvCdf") .is (.name "Default_New_Mv_Cdf"),
    .assign (.name "ZeroMvCdf") .is (.name "Default_Zero_Mv_Cdf"),
    .assign (.name "RefMvCdf") .is (.name "Default_Ref_Mv_Cdf"),
    .assign (.name "CompoundModeCdf") .is (.name "Default_Compound_Mode_Cdf"),
    .assign (.name "DrlModeCdf") .is (.name "Default_Drl_Mode_Cdf"),
    .assign (.name "IsInterCdf") .is (.name "Default_Is_Inter_Cdf"),
    .assign (.name "CompModeCdf") .is (.name "Default_Comp_Mode_Cdf"),
    .assign (.name "SkipModeCdf") .is (.name "Default_Skip_Mode_Cdf"),
    .assign (.name "SkipCdf") .is (.name "Default_Skip_Cdf"),
    .assign (.name "CompRefCdf") .is (.name "Default_Comp_Ref_Cdf"),
    .assign (.name "CompBwdRefCdf") .is (.name "Default_Comp_Bwd_Ref_Cdf"),
    .assign (.name "SingleRefCdf") .is (.name "Default_Single_Ref_Cdf"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "MvJointCdf") (.name "i")) .is (.name "Default_Mv_Joint_Cdf")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "MvClassCdf") (.name "i")) .is (.name "Default_Mv_Class_Cdf")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
          (.block [
            .assign (.at (.at (.name "MvClass0BitCdf") (.name "i")) (.name "comp")) .is (.name "Default_Mv_Class0_Bit_Cdf")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "MvFrCdf") (.name "i")) .is (.name "Default_Mv_Fr_Cdf")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "MvClass0FrCdf") (.name "i")) .is (.name "Default_Mv_Class0_Fr_Cdf")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
          (.block [
            .assign (.at (.at (.name "MvClass0HpCdf") (.name "i")) (.name "comp")) .is (.name "Default_Mv_Class0_Hp_Cdf")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
          (.block [
            .assign (.at (.at (.name "MvSignCdf") (.name "i")) (.name "comp")) .is (.name "Default_Mv_Sign_Cdf")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
          (.block [
            .assign (.at (.at (.name "MvBitCdf") (.name "i")) (.name "comp")) .is (.name "Default_Mv_Bit_Cdf")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MV_CONTEXTS") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
          (.block [
            .assign (.at (.at (.name "MvHpCdf") (.name "i")) (.name "comp")) .is (.name "Default_Mv_Hp_Cdf")])]),
    .assign (.name "PaletteYModeCdf") .is (.name "Default_Palette_Y_Mode_Cdf"),
    .assign (.name "PaletteUVModeCdf") .is (.name "Default_Palette_Uv_Mode_Cdf"),
    .assign (.name "PaletteYSizeCdf") .is (.name "Default_Palette_Y_Size_Cdf"),
    .assign (.name "PaletteUVSizeCdf") .is (.name "Default_Palette_Uv_Size_Cdf"),
    .assign (.name "PaletteSize2YColorCdf") .is (.name "Default_Palette_Size_2_Y_Color_Cdf"),
    .assign (.name "PaletteSize2UVColorCdf") .is (.name "Default_Palette_Size_2_Uv_Color_Cdf"),
    .assign (.name "PaletteSize3YColorCdf") .is (.name "Default_Palette_Size_3_Y_Color_Cdf"),
    .assign (.name "PaletteSize3UVColorCdf") .is (.name "Default_Palette_Size_3_Uv_Color_Cdf"),
    .assign (.name "PaletteSize4YColorCdf") .is (.name "Default_Palette_Size_4_Y_Color_Cdf"),
    .assign (.name "PaletteSize4UVColorCdf") .is (.name "Default_Palette_Size_4_Uv_Color_Cdf"),
    .assign (.name "PaletteSize5YColorCdf") .is (.name "Default_Palette_Size_5_Y_Color_Cdf"),
    .assign (.name "PaletteSize5UVColorCdf") .is (.name "Default_Palette_Size_5_Uv_Color_Cdf"),
    .assign (.name "PaletteSize6YColorCdf") .is (.name "Default_Palette_Size_6_Y_Color_Cdf"),
    .assign (.name "PaletteSize6UVColorCdf") .is (.name "Default_Palette_Size_6_Uv_Color_Cdf"),
    .assign (.name "PaletteSize7YColorCdf") .is (.name "Default_Palette_Size_7_Y_Color_Cdf"),
    .assign (.name "PaletteSize7UVColorCdf") .is (.name "Default_Palette_Size_7_Uv_Color_Cdf"),
    .assign (.name "PaletteSize8YColorCdf") .is (.name "Default_Palette_Size_8_Y_Color_Cdf"),
    .assign (.name "PaletteSize8UVColorCdf") .is (.name "Default_Palette_Size_8_Uv_Color_Cdf"),
    .assign (.name "DeltaQCdf") .is (.name "Default_Delta_Q_Cdf"),
    .assign (.name "DeltaLFCdf") .is (.name "Default_Delta_Lf_Cdf"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "FRAME_LF_COUNT") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "DeltaLFMultiCdf") (.name "i")) .is (.name "Default_Delta_Lf_Cdf")]),
    .assign (.name "IntraTxTypeSet1Cdf") .is (.name "Default_Intra_Tx_Type_Set1_Cdf"),
    .assign (.name "IntraTxTypeSet2Cdf") .is (.name "Default_Intra_Tx_Type_Set2_Cdf"),
    .assign (.name "InterTxTypeSet1Cdf") .is (.name "Default_Inter_Tx_Type_Set1_Cdf"),
    .assign (.name "InterTxTypeSet2Cdf") .is (.name "Default_Inter_Tx_Type_Set2_Cdf"),
    .assign (.name "InterTxTypeSet3Cdf") .is (.name "Default_Inter_Tx_Type_Set3_Cdf"),
    .assign (.name "UseObmcCdf") .is (.name "Default_Use_Obmc_Cdf"),
    .assign (.name "InterIntraCdf") .is (.name "Default_Inter_Intra_Cdf"),
    .assign (.name "CompRefTypeCdf") .is (.name "Default_Comp_Ref_Type_Cdf"),
    .assign (.name "CflSignCdf") .is (.name "Default_Cfl_Sign_Cdf"),
    .assign (.name "UniCompRefCdf") .is (.name "Default_Uni_Comp_Ref_Cdf"),
    .assign (.name "WedgeInterIntraCdf") .is (.name "Default_Wedge_Inter_Intra_Cdf"),
    .assign (.name "CompGroupIdxCdf") .is (.name "Default_Comp_Group_Idx_Cdf"),
    .assign (.name "CompoundIdxCdf") .is (.name "Default_Compound_Idx_Cdf"),
    .assign (.name "CompoundTypeCdf") .is (.name "Default_Compound_Type_Cdf"),
    .assign (.name "InterIntraModeCdf") .is (.name "Default_Inter_Intra_Mode_Cdf"),
    .assign (.name "WedgeIndexCdf") .is (.name "Default_Wedge_Index_Cdf"),
    .assign (.name "CflAlphaCdf") .is (.name "Default_Cfl_Alpha_Cdf"),
    .assign (.name "UseWienerCdf") .is (.name "Default_Use_Wiener_Cdf"),
    .assign (.name "UseSgrprojCdf") .is (.name "Default_Use_Sgrproj_Cdf"),
    .assign (.name "RestorationTypeCdf") .is (.name "Default_Restoration_Type_Cdf")]

/-- Av1 6.8.2, from its words. -/
def init_coeff_cdfs : Function where
  name := "init_coeff_cdfs"
  «section» := "6.8.2"
  parameters := []
  body := [
    .branch (.between .le (.name "base_q_idx") (.num 20))
      (.block [
        .assign (.name "idx") .is (.num 0)])
      (.branch (.between .le (.name "base_q_idx") (.num 60))
        (.block [
          .assign (.name "idx") .is (.num 1)])
        (.branch (.between .le (.name "base_q_idx") (.num 120))
          (.block [
            .assign (.name "idx") .is (.num 2)])
          (.block [
            .assign (.name "idx") .is (.num 3)]))),
    .assign (.name "TxbSkipCdf") .is (.at (.name "Default_Txb_Skip_Cdf") (.name "idx")),
    .assign (.name "EobPt16Cdf") .is (.at (.name "Default_Eob_Pt_16_Cdf") (.name "idx")),
    .assign (.name "EobPt32Cdf") .is (.at (.name "Default_Eob_Pt_32_Cdf") (.name "idx")),
    .assign (.name "EobPt64Cdf") .is (.at (.name "Default_Eob_Pt_64_Cdf") (.name "idx")),
    .assign (.name "EobPt128Cdf") .is (.at (.name "Default_Eob_Pt_128_Cdf") (.name "idx")),
    .assign (.name "EobPt256Cdf") .is (.at (.name "Default_Eob_Pt_256_Cdf") (.name "idx")),
    .assign (.name "EobPt512Cdf") .is (.at (.name "Default_Eob_Pt_512_Cdf") (.name "idx")),
    .assign (.name "EobPt1024Cdf") .is (.at (.name "Default_Eob_Pt_1024_Cdf") (.name "idx")),
    .assign (.name "EobExtraCdf") .is (.at (.name "Default_Eob_Extra_Cdf") (.name "idx")),
    .assign (.name "DcSignCdf") .is (.at (.name "Default_Dc_Sign_Cdf") (.name "idx")),
    .assign (.name "CoeffBaseEobCdf") .is (.at (.name "Default_Coeff_Base_Eob_Cdf") (.name "idx")),
    .assign (.name "CoeffBaseCdf") .is (.at (.name "Default_Coeff_Base_Cdf") (.name "idx")),
    .assign (.name "CoeffBrCdf") .is (.at (.name "Default_Coeff_Br_Cdf") (.name "idx"))]

/-- Av1 6.8.2, from its words. -/
def load_previous : Function where
  name := "load_previous"
  «section» := "6.8.2"
  parameters := []
  body := [
    .assign (.name "prevFrame") .is (.at (.name "ref_frame_idx") (.name "primary_ref_frame")),
    .assign (.name "PrevGmParams") .is (.at (.name "SavedGmParams") (.name "prevFrame")),
    .step (.call "load_loop_filter_params" [.name "prevFrame"]),
    .step (.call "load_segmentation_params" [.name "prevFrame"])]

/-- Av1 6.8.2, from its words. -/
def load_previous_segment_ids : Function where
  name := "load_previous_segment_ids"
  «section» := "6.8.2"
  parameters := []
  body := [
    .assign (.name "prevFrame") .is (.at (.name "ref_frame_idx") (.name "primary_ref_frame")),
    .branch (.between .and (.between .and (.between .eq (.name "segmentation_enabled") (.num 1)) (.between .eq (.at (.name "RefMiCols") (.name "prevFrame")) (.name "MiCols"))) (.between .eq (.at (.name "RefMiRows") (.name "prevFrame")) (.name "MiRows")))
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .assign (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col")) .is (.at (.at (.at (.name "SavedSegmentIds") (.name "prevFrame")) (.name "row")) (.name "col"))])])])
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .assign (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col")) .is (.num 0)])])])]

/-- Av1 6.8.1, from its words. -/
def frame_header_copy : Function where
  name := "frame_header_copy"
  «section» := "6.8.1"
  parameters := []
  body := []

/-- Av1 6.8.2, from its words. -/
def load_cdfs : Function where
  name := "load_cdfs"
  «section» := "6.8.2"
  parameters := ["ctx"]
  body := [
    .assign (.name "YModeCdf") .is (.call "without_counts" [.at (.name "Area_YModeCdf") (.name "ctx")]),
    .assign (.name "UVModeCflNotAllowedCdf") .is (.call "without_counts" [.at (.name "Area_UVModeCflNotAllowedCdf") (.name "ctx")]),
    .assign (.name "UVModeCflAllowedCdf") .is (.call "without_counts" [.at (.name "Area_UVModeCflAllowedCdf") (.name "ctx")]),
    .assign (.name "AngleDeltaCdf") .is (.call "without_counts" [.at (.name "Area_AngleDeltaCdf") (.name "ctx")]),
    .assign (.name "IntrabcCdf") .is (.call "without_counts" [.at (.name "Area_IntrabcCdf") (.name "ctx")]),
    .assign (.name "PartitionW8Cdf") .is (.call "without_counts" [.at (.name "Area_PartitionW8Cdf") (.name "ctx")]),
    .assign (.name "PartitionW16Cdf") .is (.call "without_counts" [.at (.name "Area_PartitionW16Cdf") (.name "ctx")]),
    .assign (.name "PartitionW32Cdf") .is (.call "without_counts" [.at (.name "Area_PartitionW32Cdf") (.name "ctx")]),
    .assign (.name "PartitionW64Cdf") .is (.call "without_counts" [.at (.name "Area_PartitionW64Cdf") (.name "ctx")]),
    .assign (.name "PartitionW128Cdf") .is (.call "without_counts" [.at (.name "Area_PartitionW128Cdf") (.name "ctx")]),
    .assign (.name "SegmentIdCdf") .is (.call "without_counts" [.at (.name "Area_SegmentIdCdf") (.name "ctx")]),
    .assign (.name "SegmentIdPredictedCdf") .is (.call "without_counts" [.at (.name "Area_SegmentIdPredictedCdf") (.name "ctx")]),
    .assign (.name "Tx8x8Cdf") .is (.call "without_counts" [.at (.name "Area_Tx8x8Cdf") (.name "ctx")]),
    .assign (.name "Tx16x16Cdf") .is (.call "without_counts" [.at (.name "Area_Tx16x16Cdf") (.name "ctx")]),
    .assign (.name "Tx32x32Cdf") .is (.call "without_counts" [.at (.name "Area_Tx32x32Cdf") (.name "ctx")]),
    .assign (.name "Tx64x64Cdf") .is (.call "without_counts" [.at (.name "Area_Tx64x64Cdf") (.name "ctx")]),
    .assign (.name "TxfmSplitCdf") .is (.call "without_counts" [.at (.name "Area_TxfmSplitCdf") (.name "ctx")]),
    .assign (.name "FilterIntraModeCdf") .is (.call "without_counts" [.at (.name "Area_FilterIntraModeCdf") (.name "ctx")]),
    .assign (.name "FilterIntraCdf") .is (.call "without_counts" [.at (.name "Area_FilterIntraCdf") (.name "ctx")]),
    .assign (.name "InterpFilterCdf") .is (.call "without_counts" [.at (.name "Area_InterpFilterCdf") (.name "ctx")]),
    .assign (.name "MotionModeCdf") .is (.call "without_counts" [.at (.name "Area_MotionModeCdf") (.name "ctx")]),
    .assign (.name "NewMvCdf") .is (.call "without_counts" [.at (.name "Area_NewMvCdf") (.name "ctx")]),
    .assign (.name "ZeroMvCdf") .is (.call "without_counts" [.at (.name "Area_ZeroMvCdf") (.name "ctx")]),
    .assign (.name "RefMvCdf") .is (.call "without_counts" [.at (.name "Area_RefMvCdf") (.name "ctx")]),
    .assign (.name "CompoundModeCdf") .is (.call "without_counts" [.at (.name "Area_CompoundModeCdf") (.name "ctx")]),
    .assign (.name "DrlModeCdf") .is (.call "without_counts" [.at (.name "Area_DrlModeCdf") (.name "ctx")]),
    .assign (.name "IsInterCdf") .is (.call "without_counts" [.at (.name "Area_IsInterCdf") (.name "ctx")]),
    .assign (.name "CompModeCdf") .is (.call "without_counts" [.at (.name "Area_CompModeCdf") (.name "ctx")]),
    .assign (.name "SkipModeCdf") .is (.call "without_counts" [.at (.name "Area_SkipModeCdf") (.name "ctx")]),
    .assign (.name "SkipCdf") .is (.call "without_counts" [.at (.name "Area_SkipCdf") (.name "ctx")]),
    .assign (.name "CompRefCdf") .is (.call "without_counts" [.at (.name "Area_CompRefCdf") (.name "ctx")]),
    .assign (.name "CompBwdRefCdf") .is (.call "without_counts" [.at (.name "Area_CompBwdRefCdf") (.name "ctx")]),
    .assign (.name "SingleRefCdf") .is (.call "without_counts" [.at (.name "Area_SingleRefCdf") (.name "ctx")]),
    .assign (.name "MvJointCdf") .is (.call "without_counts" [.at (.name "Area_MvJointCdf") (.name "ctx")]),
    .assign (.name "MvClassCdf") .is (.call "without_counts" [.at (.name "Area_MvClassCdf") (.name "ctx")]),
    .assign (.name "MvClass0BitCdf") .is (.call "without_counts" [.at (.name "Area_MvClass0BitCdf") (.name "ctx")]),
    .assign (.name "MvFrCdf") .is (.call "without_counts" [.at (.name "Area_MvFrCdf") (.name "ctx")]),
    .assign (.name "MvClass0FrCdf") .is (.call "without_counts" [.at (.name "Area_MvClass0FrCdf") (.name "ctx")]),
    .assign (.name "MvClass0HpCdf") .is (.call "without_counts" [.at (.name "Area_MvClass0HpCdf") (.name "ctx")]),
    .assign (.name "MvSignCdf") .is (.call "without_counts" [.at (.name "Area_MvSignCdf") (.name "ctx")]),
    .assign (.name "MvBitCdf") .is (.call "without_counts" [.at (.name "Area_MvBitCdf") (.name "ctx")]),
    .assign (.name "MvHpCdf") .is (.call "without_counts" [.at (.name "Area_MvHpCdf") (.name "ctx")]),
    .assign (.name "PaletteYModeCdf") .is (.call "without_counts" [.at (.name "Area_PaletteYModeCdf") (.name "ctx")]),
    .assign (.name "PaletteUVModeCdf") .is (.call "without_counts" [.at (.name "Area_PaletteUVModeCdf") (.name "ctx")]),
    .assign (.name "PaletteYSizeCdf") .is (.call "without_counts" [.at (.name "Area_PaletteYSizeCdf") (.name "ctx")]),
    .assign (.name "PaletteUVSizeCdf") .is (.call "without_counts" [.at (.name "Area_PaletteUVSizeCdf") (.name "ctx")]),
    .assign (.name "PaletteSize2YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize2YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize2UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize2UVColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize3YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize3YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize3UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize3UVColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize4YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize4YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize4UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize4UVColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize5YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize5YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize5UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize5UVColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize6YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize6YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize6UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize6UVColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize7YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize7YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize7UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize7UVColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize8YColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize8YColorCdf") (.name "ctx")]),
    .assign (.name "PaletteSize8UVColorCdf") .is (.call "without_counts" [.at (.name "Area_PaletteSize8UVColorCdf") (.name "ctx")]),
    .assign (.name "DeltaQCdf") .is (.call "without_counts" [.at (.name "Area_DeltaQCdf") (.name "ctx")]),
    .assign (.name "DeltaLFCdf") .is (.call "without_counts" [.at (.name "Area_DeltaLFCdf") (.name "ctx")]),
    .assign (.name "DeltaLFMultiCdf") .is (.call "without_counts" [.at (.name "Area_DeltaLFMultiCdf") (.name "ctx")]),
    .assign (.name "IntraTxTypeSet1Cdf") .is (.call "without_counts" [.at (.name "Area_IntraTxTypeSet1Cdf") (.name "ctx")]),
    .assign (.name "IntraTxTypeSet2Cdf") .is (.call "without_counts" [.at (.name "Area_IntraTxTypeSet2Cdf") (.name "ctx")]),
    .assign (.name "InterTxTypeSet1Cdf") .is (.call "without_counts" [.at (.name "Area_InterTxTypeSet1Cdf") (.name "ctx")]),
    .assign (.name "InterTxTypeSet2Cdf") .is (.call "without_counts" [.at (.name "Area_InterTxTypeSet2Cdf") (.name "ctx")]),
    .assign (.name "InterTxTypeSet3Cdf") .is (.call "without_counts" [.at (.name "Area_InterTxTypeSet3Cdf") (.name "ctx")]),
    .assign (.name "UseObmcCdf") .is (.call "without_counts" [.at (.name "Area_UseObmcCdf") (.name "ctx")]),
    .assign (.name "InterIntraCdf") .is (.call "without_counts" [.at (.name "Area_InterIntraCdf") (.name "ctx")]),
    .assign (.name "CompRefTypeCdf") .is (.call "without_counts" [.at (.name "Area_CompRefTypeCdf") (.name "ctx")]),
    .assign (.name "CflSignCdf") .is (.call "without_counts" [.at (.name "Area_CflSignCdf") (.name "ctx")]),
    .assign (.name "UniCompRefCdf") .is (.call "without_counts" [.at (.name "Area_UniCompRefCdf") (.name "ctx")]),
    .assign (.name "WedgeInterIntraCdf") .is (.call "without_counts" [.at (.name "Area_WedgeInterIntraCdf") (.name "ctx")]),
    .assign (.name "CompGroupIdxCdf") .is (.call "without_counts" [.at (.name "Area_CompGroupIdxCdf") (.name "ctx")]),
    .assign (.name "CompoundIdxCdf") .is (.call "without_counts" [.at (.name "Area_CompoundIdxCdf") (.name "ctx")]),
    .assign (.name "CompoundTypeCdf") .is (.call "without_counts" [.at (.name "Area_CompoundTypeCdf") (.name "ctx")]),
    .assign (.name "InterIntraModeCdf") .is (.call "without_counts" [.at (.name "Area_InterIntraModeCdf") (.name "ctx")]),
    .assign (.name "WedgeIndexCdf") .is (.call "without_counts" [.at (.name "Area_WedgeIndexCdf") (.name "ctx")]),
    .assign (.name "CflAlphaCdf") .is (.call "without_counts" [.at (.name "Area_CflAlphaCdf") (.name "ctx")]),
    .assign (.name "UseWienerCdf") .is (.call "without_counts" [.at (.name "Area_UseWienerCdf") (.name "ctx")]),
    .assign (.name "UseSgrprojCdf") .is (.call "without_counts" [.at (.name "Area_UseSgrprojCdf") (.name "ctx")]),
    .assign (.name "RestorationTypeCdf") .is (.call "without_counts" [.at (.name "Area_RestorationTypeCdf") (.name "ctx")]),
    .assign (.name "TxbSkipCdf") .is (.call "without_counts" [.at (.name "Area_TxbSkipCdf") (.name "ctx")]),
    .assign (.name "EobPt16Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt16Cdf") (.name "ctx")]),
    .assign (.name "EobPt32Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt32Cdf") (.name "ctx")]),
    .assign (.name "EobPt64Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt64Cdf") (.name "ctx")]),
    .assign (.name "EobPt128Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt128Cdf") (.name "ctx")]),
    .assign (.name "EobPt256Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt256Cdf") (.name "ctx")]),
    .assign (.name "EobPt512Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt512Cdf") (.name "ctx")]),
    .assign (.name "EobPt1024Cdf") .is (.call "without_counts" [.at (.name "Area_EobPt1024Cdf") (.name "ctx")]),
    .assign (.name "EobExtraCdf") .is (.call "without_counts" [.at (.name "Area_EobExtraCdf") (.name "ctx")]),
    .assign (.name "DcSignCdf") .is (.call "without_counts" [.at (.name "Area_DcSignCdf") (.name "ctx")]),
    .assign (.name "CoeffBaseEobCdf") .is (.call "without_counts" [.at (.name "Area_CoeffBaseEobCdf") (.name "ctx")]),
    .assign (.name "CoeffBaseCdf") .is (.call "without_counts" [.at (.name "Area_CoeffBaseCdf") (.name "ctx")]),
    .assign (.name "CoeffBrCdf") .is (.call "without_counts" [.at (.name "Area_CoeffBrCdf") (.name "ctx")])]

/-- Av1 6.8.20, from its words. -/
def reset_grain_params : Function where
  name := "reset_grain_params"
  «section» := "6.8.20"
  parameters := []
  body := [
    .assign (.name "apply_grain") .is (.num 0),
    .assign (.name "grain_seed") .is (.num 0),
    .assign (.name "update_grain") .is (.num 0),
    .assign (.name "film_grain_params_ref_idx") .is (.num 0),
    .assign (.name "num_y_points") .is (.num 0),
    .assign (.name "point_y_value") .is (.every (.num 0)),
    .assign (.name "point_y_scaling") .is (.every (.num 0)),
    .assign (.name "chroma_scaling_from_luma") .is (.num 0),
    .assign (.name "num_cb_points") .is (.num 0),
    .assign (.name "point_cb_value") .is (.every (.num 0)),
    .assign (.name "point_cb_scaling") .is (.every (.num 0)),
    .assign (.name "num_cr_points") .is (.num 0),
    .assign (.name "point_cr_value") .is (.every (.num 0)),
    .assign (.name "point_cr_scaling") .is (.every (.num 0)),
    .assign (.name "grain_scaling_minus_8") .is (.num 0),
    .assign (.name "ar_coeff_lag") .is (.num 0),
    .assign (.name "ar_coeffs_y_plus_128") .is (.every (.num 0)),
    .assign (.name "ar_coeffs_cb_plus_128") .is (.every (.num 0)),
    .assign (.name "ar_coeffs_cr_plus_128") .is (.every (.num 0)),
    .assign (.name "ar_coeff_shift_minus_6") .is (.num 0),
    .assign (.name "grain_scale_shift") .is (.num 0),
    .assign (.name "cb_mult") .is (.num 0),
    .assign (.name "cb_luma_mult") .is (.num 0),
    .assign (.name "cb_offset") .is (.num 0),
    .assign (.name "cr_mult") .is (.num 0),
    .assign (.name "cr_luma_mult") .is (.num 0),
    .assign (.name "cr_offset") .is (.num 0),
    .assign (.name "overlap_flag") .is (.num 0),
    .assign (.name "clip_to_restricted_range") .is (.num 0)]

/-- Av1 6.8.20, from its words. -/
def load_grain_params : Function where
  name := "load_grain_params"
  «section» := "6.8.20"
  parameters := ["idx"]
  body := [
    .copy (.name "apply_grain") (.at (.name "Area_apply_grain") (.name "idx")),
    .copy (.name "grain_seed") (.at (.name "Area_grain_seed") (.name "idx")),
    .copy (.name "update_grain") (.at (.name "Area_update_grain") (.name "idx")),
    .copy (.name "film_grain_params_ref_idx") (.at (.name "Area_film_grain_params_ref_idx") (.name "idx")),
    .copy (.name "num_y_points") (.at (.name "Area_num_y_points") (.name "idx")),
    .copy (.name "point_y_value") (.at (.name "Area_point_y_value") (.name "idx")),
    .copy (.name "point_y_scaling") (.at (.name "Area_point_y_scaling") (.name "idx")),
    .copy (.name "chroma_scaling_from_luma") (.at (.name "Area_chroma_scaling_from_luma") (.name "idx")),
    .copy (.name "num_cb_points") (.at (.name "Area_num_cb_points") (.name "idx")),
    .copy (.name "point_cb_value") (.at (.name "Area_point_cb_value") (.name "idx")),
    .copy (.name "point_cb_scaling") (.at (.name "Area_point_cb_scaling") (.name "idx")),
    .copy (.name "num_cr_points") (.at (.name "Area_num_cr_points") (.name "idx")),
    .copy (.name "point_cr_value") (.at (.name "Area_point_cr_value") (.name "idx")),
    .copy (.name "point_cr_scaling") (.at (.name "Area_point_cr_scaling") (.name "idx")),
    .copy (.name "grain_scaling_minus_8") (.at (.name "Area_grain_scaling_minus_8") (.name "idx")),
    .copy (.name "ar_coeff_lag") (.at (.name "Area_ar_coeff_lag") (.name "idx")),
    .copy (.name "ar_coeffs_y_plus_128") (.at (.name "Area_ar_coeffs_y_plus_128") (.name "idx")),
    .copy (.name "ar_coeffs_cb_plus_128") (.at (.name "Area_ar_coeffs_cb_plus_128") (.name "idx")),
    .copy (.name "ar_coeffs_cr_plus_128") (.at (.name "Area_ar_coeffs_cr_plus_128") (.name "idx")),
    .copy (.name "ar_coeff_shift_minus_6") (.at (.name "Area_ar_coeff_shift_minus_6") (.name "idx")),
    .copy (.name "grain_scale_shift") (.at (.name "Area_grain_scale_shift") (.name "idx")),
    .copy (.name "cb_mult") (.at (.name "Area_cb_mult") (.name "idx")),
    .copy (.name "cb_luma_mult") (.at (.name "Area_cb_luma_mult") (.name "idx")),
    .copy (.name "cb_offset") (.at (.name "Area_cb_offset") (.name "idx")),
    .copy (.name "cr_mult") (.at (.name "Area_cr_mult") (.name "idx")),
    .copy (.name "cr_luma_mult") (.at (.name "Area_cr_luma_mult") (.name "idx")),
    .copy (.name "cr_offset") (.at (.name "Area_cr_offset") (.name "idx")),
    .copy (.name "overlap_flag") (.at (.name "Area_overlap_flag") (.name "idx")),
    .copy (.name "clip_to_restricted_range") (.at (.name "Area_clip_to_restricted_range") (.name "idx"))]

end Codecs.Av1
