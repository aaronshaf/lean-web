-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.20 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.20, from its words. -/
def save_cdfs : Function where
  name := "save_cdfs"
  «section» := "7.20"
  parameters := ["ctx"]
  body := [
    .assign (.at (.name "Area_YModeCdf") (.name "ctx")) .is (.name "YModeCdf"),
    .assign (.at (.name "Area_UVModeCflNotAllowedCdf") (.name "ctx")) .is (.name "UVModeCflNotAllowedCdf"),
    .assign (.at (.name "Area_UVModeCflAllowedCdf") (.name "ctx")) .is (.name "UVModeCflAllowedCdf"),
    .assign (.at (.name "Area_AngleDeltaCdf") (.name "ctx")) .is (.name "AngleDeltaCdf"),
    .assign (.at (.name "Area_IntrabcCdf") (.name "ctx")) .is (.name "IntrabcCdf"),
    .assign (.at (.name "Area_PartitionW8Cdf") (.name "ctx")) .is (.name "PartitionW8Cdf"),
    .assign (.at (.name "Area_PartitionW16Cdf") (.name "ctx")) .is (.name "PartitionW16Cdf"),
    .assign (.at (.name "Area_PartitionW32Cdf") (.name "ctx")) .is (.name "PartitionW32Cdf"),
    .assign (.at (.name "Area_PartitionW64Cdf") (.name "ctx")) .is (.name "PartitionW64Cdf"),
    .assign (.at (.name "Area_PartitionW128Cdf") (.name "ctx")) .is (.name "PartitionW128Cdf"),
    .assign (.at (.name "Area_SegmentIdCdf") (.name "ctx")) .is (.name "SegmentIdCdf"),
    .assign (.at (.name "Area_SegmentIdPredictedCdf") (.name "ctx")) .is (.name "SegmentIdPredictedCdf"),
    .assign (.at (.name "Area_Tx8x8Cdf") (.name "ctx")) .is (.name "Tx8x8Cdf"),
    .assign (.at (.name "Area_Tx16x16Cdf") (.name "ctx")) .is (.name "Tx16x16Cdf"),
    .assign (.at (.name "Area_Tx32x32Cdf") (.name "ctx")) .is (.name "Tx32x32Cdf"),
    .assign (.at (.name "Area_Tx64x64Cdf") (.name "ctx")) .is (.name "Tx64x64Cdf"),
    .assign (.at (.name "Area_TxfmSplitCdf") (.name "ctx")) .is (.name "TxfmSplitCdf"),
    .assign (.at (.name "Area_FilterIntraModeCdf") (.name "ctx")) .is (.name "FilterIntraModeCdf"),
    .assign (.at (.name "Area_FilterIntraCdf") (.name "ctx")) .is (.name "FilterIntraCdf"),
    .assign (.at (.name "Area_InterpFilterCdf") (.name "ctx")) .is (.name "InterpFilterCdf"),
    .assign (.at (.name "Area_MotionModeCdf") (.name "ctx")) .is (.name "MotionModeCdf"),
    .assign (.at (.name "Area_NewMvCdf") (.name "ctx")) .is (.name "NewMvCdf"),
    .assign (.at (.name "Area_ZeroMvCdf") (.name "ctx")) .is (.name "ZeroMvCdf"),
    .assign (.at (.name "Area_RefMvCdf") (.name "ctx")) .is (.name "RefMvCdf"),
    .assign (.at (.name "Area_CompoundModeCdf") (.name "ctx")) .is (.name "CompoundModeCdf"),
    .assign (.at (.name "Area_DrlModeCdf") (.name "ctx")) .is (.name "DrlModeCdf"),
    .assign (.at (.name "Area_IsInterCdf") (.name "ctx")) .is (.name "IsInterCdf"),
    .assign (.at (.name "Area_CompModeCdf") (.name "ctx")) .is (.name "CompModeCdf"),
    .assign (.at (.name "Area_SkipModeCdf") (.name "ctx")) .is (.name "SkipModeCdf"),
    .assign (.at (.name "Area_SkipCdf") (.name "ctx")) .is (.name "SkipCdf"),
    .assign (.at (.name "Area_CompRefCdf") (.name "ctx")) .is (.name "CompRefCdf"),
    .assign (.at (.name "Area_CompBwdRefCdf") (.name "ctx")) .is (.name "CompBwdRefCdf"),
    .assign (.at (.name "Area_SingleRefCdf") (.name "ctx")) .is (.name "SingleRefCdf"),
    .assign (.at (.name "Area_MvJointCdf") (.name "ctx")) .is (.name "MvJointCdf"),
    .assign (.at (.name "Area_MvClassCdf") (.name "ctx")) .is (.name "MvClassCdf"),
    .assign (.at (.name "Area_MvClass0BitCdf") (.name "ctx")) .is (.name "MvClass0BitCdf"),
    .assign (.at (.name "Area_MvFrCdf") (.name "ctx")) .is (.name "MvFrCdf"),
    .assign (.at (.name "Area_MvClass0FrCdf") (.name "ctx")) .is (.name "MvClass0FrCdf"),
    .assign (.at (.name "Area_MvClass0HpCdf") (.name "ctx")) .is (.name "MvClass0HpCdf"),
    .assign (.at (.name "Area_MvSignCdf") (.name "ctx")) .is (.name "MvSignCdf"),
    .assign (.at (.name "Area_MvBitCdf") (.name "ctx")) .is (.name "MvBitCdf"),
    .assign (.at (.name "Area_MvHpCdf") (.name "ctx")) .is (.name "MvHpCdf"),
    .assign (.at (.name "Area_PaletteYModeCdf") (.name "ctx")) .is (.name "PaletteYModeCdf"),
    .assign (.at (.name "Area_PaletteUVModeCdf") (.name "ctx")) .is (.name "PaletteUVModeCdf"),
    .assign (.at (.name "Area_PaletteYSizeCdf") (.name "ctx")) .is (.name "PaletteYSizeCdf"),
    .assign (.at (.name "Area_PaletteUVSizeCdf") (.name "ctx")) .is (.name "PaletteUVSizeCdf"),
    .assign (.at (.name "Area_PaletteSize2YColorCdf") (.name "ctx")) .is (.name "PaletteSize2YColorCdf"),
    .assign (.at (.name "Area_PaletteSize2UVColorCdf") (.name "ctx")) .is (.name "PaletteSize2UVColorCdf"),
    .assign (.at (.name "Area_PaletteSize3YColorCdf") (.name "ctx")) .is (.name "PaletteSize3YColorCdf"),
    .assign (.at (.name "Area_PaletteSize3UVColorCdf") (.name "ctx")) .is (.name "PaletteSize3UVColorCdf"),
    .assign (.at (.name "Area_PaletteSize4YColorCdf") (.name "ctx")) .is (.name "PaletteSize4YColorCdf"),
    .assign (.at (.name "Area_PaletteSize4UVColorCdf") (.name "ctx")) .is (.name "PaletteSize4UVColorCdf"),
    .assign (.at (.name "Area_PaletteSize5YColorCdf") (.name "ctx")) .is (.name "PaletteSize5YColorCdf"),
    .assign (.at (.name "Area_PaletteSize5UVColorCdf") (.name "ctx")) .is (.name "PaletteSize5UVColorCdf"),
    .assign (.at (.name "Area_PaletteSize6YColorCdf") (.name "ctx")) .is (.name "PaletteSize6YColorCdf"),
    .assign (.at (.name "Area_PaletteSize6UVColorCdf") (.name "ctx")) .is (.name "PaletteSize6UVColorCdf"),
    .assign (.at (.name "Area_PaletteSize7YColorCdf") (.name "ctx")) .is (.name "PaletteSize7YColorCdf"),
    .assign (.at (.name "Area_PaletteSize7UVColorCdf") (.name "ctx")) .is (.name "PaletteSize7UVColorCdf"),
    .assign (.at (.name "Area_PaletteSize8YColorCdf") (.name "ctx")) .is (.name "PaletteSize8YColorCdf"),
    .assign (.at (.name "Area_PaletteSize8UVColorCdf") (.name "ctx")) .is (.name "PaletteSize8UVColorCdf"),
    .assign (.at (.name "Area_DeltaQCdf") (.name "ctx")) .is (.name "DeltaQCdf"),
    .assign (.at (.name "Area_DeltaLFCdf") (.name "ctx")) .is (.name "DeltaLFCdf"),
    .assign (.at (.name "Area_DeltaLFMultiCdf") (.name "ctx")) .is (.name "DeltaLFMultiCdf"),
    .assign (.at (.name "Area_IntraTxTypeSet1Cdf") (.name "ctx")) .is (.name "IntraTxTypeSet1Cdf"),
    .assign (.at (.name "Area_IntraTxTypeSet2Cdf") (.name "ctx")) .is (.name "IntraTxTypeSet2Cdf"),
    .assign (.at (.name "Area_InterTxTypeSet1Cdf") (.name "ctx")) .is (.name "InterTxTypeSet1Cdf"),
    .assign (.at (.name "Area_InterTxTypeSet2Cdf") (.name "ctx")) .is (.name "InterTxTypeSet2Cdf"),
    .assign (.at (.name "Area_InterTxTypeSet3Cdf") (.name "ctx")) .is (.name "InterTxTypeSet3Cdf"),
    .assign (.at (.name "Area_UseObmcCdf") (.name "ctx")) .is (.name "UseObmcCdf"),
    .assign (.at (.name "Area_InterIntraCdf") (.name "ctx")) .is (.name "InterIntraCdf"),
    .assign (.at (.name "Area_CompRefTypeCdf") (.name "ctx")) .is (.name "CompRefTypeCdf"),
    .assign (.at (.name "Area_CflSignCdf") (.name "ctx")) .is (.name "CflSignCdf"),
    .assign (.at (.name "Area_UniCompRefCdf") (.name "ctx")) .is (.name "UniCompRefCdf"),
    .assign (.at (.name "Area_WedgeInterIntraCdf") (.name "ctx")) .is (.name "WedgeInterIntraCdf"),
    .assign (.at (.name "Area_CompGroupIdxCdf") (.name "ctx")) .is (.name "CompGroupIdxCdf"),
    .assign (.at (.name "Area_CompoundIdxCdf") (.name "ctx")) .is (.name "CompoundIdxCdf"),
    .assign (.at (.name "Area_CompoundTypeCdf") (.name "ctx")) .is (.name "CompoundTypeCdf"),
    .assign (.at (.name "Area_InterIntraModeCdf") (.name "ctx")) .is (.name "InterIntraModeCdf"),
    .assign (.at (.name "Area_WedgeIndexCdf") (.name "ctx")) .is (.name "WedgeIndexCdf"),
    .assign (.at (.name "Area_CflAlphaCdf") (.name "ctx")) .is (.name "CflAlphaCdf"),
    .assign (.at (.name "Area_UseWienerCdf") (.name "ctx")) .is (.name "UseWienerCdf"),
    .assign (.at (.name "Area_UseSgrprojCdf") (.name "ctx")) .is (.name "UseSgrprojCdf"),
    .assign (.at (.name "Area_RestorationTypeCdf") (.name "ctx")) .is (.name "RestorationTypeCdf"),
    .assign (.at (.name "Area_TxbSkipCdf") (.name "ctx")) .is (.name "TxbSkipCdf"),
    .assign (.at (.name "Area_EobPt16Cdf") (.name "ctx")) .is (.name "EobPt16Cdf"),
    .assign (.at (.name "Area_EobPt32Cdf") (.name "ctx")) .is (.name "EobPt32Cdf"),
    .assign (.at (.name "Area_EobPt64Cdf") (.name "ctx")) .is (.name "EobPt64Cdf"),
    .assign (.at (.name "Area_EobPt128Cdf") (.name "ctx")) .is (.name "EobPt128Cdf"),
    .assign (.at (.name "Area_EobPt256Cdf") (.name "ctx")) .is (.name "EobPt256Cdf"),
    .assign (.at (.name "Area_EobPt512Cdf") (.name "ctx")) .is (.name "EobPt512Cdf"),
    .assign (.at (.name "Area_EobPt1024Cdf") (.name "ctx")) .is (.name "EobPt1024Cdf"),
    .assign (.at (.name "Area_EobExtraCdf") (.name "ctx")) .is (.name "EobExtraCdf"),
    .assign (.at (.name "Area_DcSignCdf") (.name "ctx")) .is (.name "DcSignCdf"),
    .assign (.at (.name "Area_CoeffBaseEobCdf") (.name "ctx")) .is (.name "CoeffBaseEobCdf"),
    .assign (.at (.name "Area_CoeffBaseCdf") (.name "ctx")) .is (.name "CoeffBaseCdf"),
    .assign (.at (.name "Area_CoeffBrCdf") (.name "ctx")) .is (.name "CoeffBrCdf")]

/-- Av1 7.20, from its words. -/
def save_grain_params : Function where
  name := "save_grain_params"
  «section» := "7.20"
  parameters := ["i"]
  body := [
    .copy (.at (.name "Area_apply_grain") (.name "i")) (.name "apply_grain"),
    .copy (.at (.name "Area_grain_seed") (.name "i")) (.name "grain_seed"),
    .copy (.at (.name "Area_update_grain") (.name "i")) (.name "update_grain"),
    .copy (.at (.name "Area_film_grain_params_ref_idx") (.name "i")) (.name "film_grain_params_ref_idx"),
    .copy (.at (.name "Area_num_y_points") (.name "i")) (.name "num_y_points"),
    .copy (.at (.name "Area_point_y_value") (.name "i")) (.name "point_y_value"),
    .copy (.at (.name "Area_point_y_scaling") (.name "i")) (.name "point_y_scaling"),
    .copy (.at (.name "Area_chroma_scaling_from_luma") (.name "i")) (.name "chroma_scaling_from_luma"),
    .copy (.at (.name "Area_num_cb_points") (.name "i")) (.name "num_cb_points"),
    .copy (.at (.name "Area_point_cb_value") (.name "i")) (.name "point_cb_value"),
    .copy (.at (.name "Area_point_cb_scaling") (.name "i")) (.name "point_cb_scaling"),
    .copy (.at (.name "Area_num_cr_points") (.name "i")) (.name "num_cr_points"),
    .copy (.at (.name "Area_point_cr_value") (.name "i")) (.name "point_cr_value"),
    .copy (.at (.name "Area_point_cr_scaling") (.name "i")) (.name "point_cr_scaling"),
    .copy (.at (.name "Area_grain_scaling_minus_8") (.name "i")) (.name "grain_scaling_minus_8"),
    .copy (.at (.name "Area_ar_coeff_lag") (.name "i")) (.name "ar_coeff_lag"),
    .copy (.at (.name "Area_ar_coeffs_y_plus_128") (.name "i")) (.name "ar_coeffs_y_plus_128"),
    .copy (.at (.name "Area_ar_coeffs_cb_plus_128") (.name "i")) (.name "ar_coeffs_cb_plus_128"),
    .copy (.at (.name "Area_ar_coeffs_cr_plus_128") (.name "i")) (.name "ar_coeffs_cr_plus_128"),
    .copy (.at (.name "Area_ar_coeff_shift_minus_6") (.name "i")) (.name "ar_coeff_shift_minus_6"),
    .copy (.at (.name "Area_grain_scale_shift") (.name "i")) (.name "grain_scale_shift"),
    .copy (.at (.name "Area_cb_mult") (.name "i")) (.name "cb_mult"),
    .copy (.at (.name "Area_cb_luma_mult") (.name "i")) (.name "cb_luma_mult"),
    .copy (.at (.name "Area_cb_offset") (.name "i")) (.name "cb_offset"),
    .copy (.at (.name "Area_cr_mult") (.name "i")) (.name "cr_mult"),
    .copy (.at (.name "Area_cr_luma_mult") (.name "i")) (.name "cr_luma_mult"),
    .copy (.at (.name "Area_cr_offset") (.name "i")) (.name "cr_offset"),
    .copy (.at (.name "Area_overlap_flag") (.name "i")) (.name "overlap_flag"),
    .copy (.at (.name "Area_clip_to_restricted_range") (.name "i")) (.name "clip_to_restricted_range")]

/-- Av1 7.20, from its words. -/
def save_loop_filter_params : Function where
  name := "save_loop_filter_params"
  «section» := "7.20"
  parameters := ["i"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "TOTAL_REFS_PER_FRAME") (.num 1))) (.step (.after (.name "j") true))
      (.assign (.at (.at (.name "Area_loop_filter_ref_deltas") (.name "i")) (.name "j")) .is (.at (.name "loop_filter_ref_deltas") (.name "j"))),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
      (.assign (.at (.at (.name "Area_loop_filter_mode_deltas") (.name "i")) (.name "j")) .is (.at (.name "loop_filter_mode_deltas") (.name "j")))]

/-- Av1 7.20, from its words. -/
def save_segmentation_params : Function where
  name := "save_segmentation_params"
  «section» := "7.20"
  parameters := ["i"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "MAX_SEGMENTS") (.num 1))) (.step (.after (.name "j") true))
      (.block [
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "SEG_LVL_MAX") (.num 1))) (.step (.after (.name "k") true))
          (.block [
            .assign (.at (.at (.at (.name "Area_FeatureEnabled") (.name "i")) (.name "j")) (.name "k")) .is (.at (.at (.name "FeatureEnabled") (.name "j")) (.name "k")),
            .assign (.at (.at (.at (.name "Area_FeatureData") (.name "i")) (.name "j")) (.name "k")) .is (.at (.at (.name "FeatureData") (.name "j")) (.name "k"))])])]

/-- Av1 7.20, from its words. -/
def process_7_20 : Function where
  name := "process_7_20"
  «section» := "7.20"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "NUM_REF_FRAMES") (.num 1))) (.step (.after (.name "i") true))
      (.branch (.between .bitAnd (.paren (.between .right (.name "refresh_frame_flags") (.name "i"))) (.num 1))
        (.block [
          .assign (.at (.name "RefValid") (.name "i")) .is (.num 1),
          .assign (.at (.name "RefFrameId") (.name "i")) .is (.name "current_frame_id"),
          .assign (.at (.name "RefUpscaledWidth") (.name "i")) .is (.name "UpscaledWidth"),
          .assign (.at (.name "RefFrameWidth") (.name "i")) .is (.name "FrameWidth"),
          .assign (.at (.name "RefFrameHeight") (.name "i")) .is (.name "FrameHeight"),
          .assign (.at (.name "RefRenderWidth") (.name "i")) .is (.name "RenderWidth"),
          .assign (.at (.name "RefRenderHeight") (.name "i")) .is (.name "RenderHeight"),
          .assign (.at (.name "RefMiCols") (.name "i")) .is (.name "MiCols"),
          .assign (.at (.name "RefMiRows") (.name "i")) .is (.name "MiRows"),
          .assign (.at (.name "RefFrameType") (.name "i")) .is (.name "frame_type"),
          .assign (.at (.name "RefSubsamplingX") (.name "i")) .is (.name "subsampling_x"),
          .assign (.at (.name "RefSubsamplingY") (.name "i")) .is (.name "subsampling_y"),
          .assign (.at (.name "RefBitDepth") (.name "i")) .is (.name "BitDepth"),
          .assign (.at (.name "RefOrderHint") (.name "i")) .is (.name "OrderHint"),
          .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "REFS_PER_FRAME") (.num 1))) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "SavedOrderHints") (.name "i")) (.between .plus (.name "j") (.name "LAST_FRAME"))) .is (.at (.name "OrderHints") (.between .plus (.name "j") (.name "LAST_FRAME")))]),
          .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "UpscaledWidth") (.num 1))) (.step (.after (.name "x") true))
            (.block [
              .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "FrameHeight") (.num 1))) (.step (.after (.name "y") true))
                (.block [
                  .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.num 0)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.num 0)) (.name "y")) (.name "x"))])]),
          .forLoop (.assign (.name "plane") .is (.num 1)) (.between .le (.name "plane") (.num 2)) (.step (.after (.name "plane") true))
            (.block [
              .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "UpscaledWidth") (.name "subsampling_x"))) (.name "subsampling_x"))) (.num 1))) (.step (.after (.name "x") true))
                (.block [
                  .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.name "subsampling_y"))) (.name "subsampling_y"))) (.num 1))) (.step (.after (.name "y") true))
                    (.block [
                      .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.name "plane")) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.name "plane")) (.name "y")) (.name "x"))])])]),
          .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
            (.block [
              .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                (.block [
                  .assign (.at (.at (.at (.name "SavedRefFrames") (.name "i")) (.name "row")) (.name "col")) .is (.at (.at (.name "MfRefFrames") (.name "row")) (.name "col"))])]),
          .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
            (.block [
              .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
                (.block [
                  .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                    (.block [
                      .assign (.at (.at (.at (.at (.name "SavedMvs") (.name "i")) (.name "row")) (.name "col")) (.name "comp")) .is (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.name "comp"))])])]),
          .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 5)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "SavedGmParams") (.name "i")) (.name "ref")) (.name "j")) .is (.at (.at (.name "gm_params") (.name "ref")) (.name "j"))])]),
          .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
            (.block [
              .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                (.block [
                  .assign (.at (.at (.at (.name "SavedSegmentIds") (.name "i")) (.name "row")) (.name "col")) .is (.at (.at (.name "SegmentIds") (.name "row")) (.name "col"))])]),
          .step (.call "save_cdfs" [.name "i"]),
          .branch (.between .eq (.name "film_grain_params_present") (.num 1))
            (.block [
              .step (.call "save_grain_params" [.name "i"])]) .skip,
          .step (.call "save_loop_filter_params" [.name "i"]),
          .step (.call "save_segmentation_params" [.name "i"])]) .skip)]

end Codecs.Av1
