-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 8.2 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 8.2.2, from its words. -/
def process_8_2_2 : Function where
  name := "process_8_2_2"
  «section» := "8.2.2"
  parameters := ["sz"]
  body := [
    .assign (.name "numBits") .is (.call "Min" [.between .times (.name "sz") (.num 8), .num 15]),
    .assign (.name "buf") .is (.call "f" [.name "numBits"]),
    .assign (.name "paddedBuf") .is (.paren (.between .left (.name "buf") (.paren (.between .minus (.num 15) (.name "numBits"))))),
    .assign (.name "SymbolValue") .is (.between .bitXor (.paren (.between .minus (.paren (.between .left (.num 1) (.num 15))) (.num 1))) (.name "paddedBuf")),
    .assign (.name "SymbolRange") .is (.between .left (.num 1) (.num 15)),
    .assign (.name "SymbolMaxBits") .is (.between .minus (.between .times (.num 8) (.name "sz")) (.num 15)),
    .assign (.name "TileIntraFrameYModeCdf") .is (.name "Default_Intra_Frame_Y_Mode_Cdf"),
    .assign (.name "TileYModeCdf") .is (.name "YModeCdf"),
    .assign (.name "TileUVModeCflNotAllowedCdf") .is (.name "UVModeCflNotAllowedCdf"),
    .assign (.name "TileUVModeCflAllowedCdf") .is (.name "UVModeCflAllowedCdf"),
    .assign (.name "TileAngleDeltaCdf") .is (.name "AngleDeltaCdf"),
    .assign (.name "TileIntrabcCdf") .is (.name "IntrabcCdf"),
    .assign (.name "TilePartitionW8Cdf") .is (.name "PartitionW8Cdf"),
    .assign (.name "TilePartitionW16Cdf") .is (.name "PartitionW16Cdf"),
    .assign (.name "TilePartitionW32Cdf") .is (.name "PartitionW32Cdf"),
    .assign (.name "TilePartitionW64Cdf") .is (.name "PartitionW64Cdf"),
    .assign (.name "TilePartitionW128Cdf") .is (.name "PartitionW128Cdf"),
    .assign (.name "TileSegmentIdCdf") .is (.name "SegmentIdCdf"),
    .assign (.name "TileSegmentIdPredictedCdf") .is (.name "SegmentIdPredictedCdf"),
    .assign (.name "TileTx8x8Cdf") .is (.name "Tx8x8Cdf"),
    .assign (.name "TileTx16x16Cdf") .is (.name "Tx16x16Cdf"),
    .assign (.name "TileTx32x32Cdf") .is (.name "Tx32x32Cdf"),
    .assign (.name "TileTx64x64Cdf") .is (.name "Tx64x64Cdf"),
    .assign (.name "TileTxfmSplitCdf") .is (.name "TxfmSplitCdf"),
    .assign (.name "TileFilterIntraModeCdf") .is (.name "FilterIntraModeCdf"),
    .assign (.name "TileFilterIntraCdf") .is (.name "FilterIntraCdf"),
    .assign (.name "TileInterpFilterCdf") .is (.name "InterpFilterCdf"),
    .assign (.name "TileMotionModeCdf") .is (.name "MotionModeCdf"),
    .assign (.name "TileNewMvCdf") .is (.name "NewMvCdf"),
    .assign (.name "TileZeroMvCdf") .is (.name "ZeroMvCdf"),
    .assign (.name "TileRefMvCdf") .is (.name "RefMvCdf"),
    .assign (.name "TileCompoundModeCdf") .is (.name "CompoundModeCdf"),
    .assign (.name "TileDrlModeCdf") .is (.name "DrlModeCdf"),
    .assign (.name "TileIsInterCdf") .is (.name "IsInterCdf"),
    .assign (.name "TileCompModeCdf") .is (.name "CompModeCdf"),
    .assign (.name "TileSkipModeCdf") .is (.name "SkipModeCdf"),
    .assign (.name "TileSkipCdf") .is (.name "SkipCdf"),
    .assign (.name "TileCompRefCdf") .is (.name "CompRefCdf"),
    .assign (.name "TileCompBwdRefCdf") .is (.name "CompBwdRefCdf"),
    .assign (.name "TileSingleRefCdf") .is (.name "SingleRefCdf"),
    .assign (.name "TileMvJointCdf") .is (.name "MvJointCdf"),
    .assign (.name "TileMvClassCdf") .is (.name "MvClassCdf"),
    .assign (.name "TileMvClass0BitCdf") .is (.name "MvClass0BitCdf"),
    .assign (.name "TileMvFrCdf") .is (.name "MvFrCdf"),
    .assign (.name "TileMvClass0FrCdf") .is (.name "MvClass0FrCdf"),
    .assign (.name "TileMvClass0HpCdf") .is (.name "MvClass0HpCdf"),
    .assign (.name "TileMvSignCdf") .is (.name "MvSignCdf"),
    .assign (.name "TileMvBitCdf") .is (.name "MvBitCdf"),
    .assign (.name "TileMvHpCdf") .is (.name "MvHpCdf"),
    .assign (.name "TilePaletteYModeCdf") .is (.name "PaletteYModeCdf"),
    .assign (.name "TilePaletteUVModeCdf") .is (.name "PaletteUVModeCdf"),
    .assign (.name "TilePaletteYSizeCdf") .is (.name "PaletteYSizeCdf"),
    .assign (.name "TilePaletteUVSizeCdf") .is (.name "PaletteUVSizeCdf"),
    .assign (.name "TilePaletteSize2YColorCdf") .is (.name "PaletteSize2YColorCdf"),
    .assign (.name "TilePaletteSize2UVColorCdf") .is (.name "PaletteSize2UVColorCdf"),
    .assign (.name "TilePaletteSize3YColorCdf") .is (.name "PaletteSize3YColorCdf"),
    .assign (.name "TilePaletteSize3UVColorCdf") .is (.name "PaletteSize3UVColorCdf"),
    .assign (.name "TilePaletteSize4YColorCdf") .is (.name "PaletteSize4YColorCdf"),
    .assign (.name "TilePaletteSize4UVColorCdf") .is (.name "PaletteSize4UVColorCdf"),
    .assign (.name "TilePaletteSize5YColorCdf") .is (.name "PaletteSize5YColorCdf"),
    .assign (.name "TilePaletteSize5UVColorCdf") .is (.name "PaletteSize5UVColorCdf"),
    .assign (.name "TilePaletteSize6YColorCdf") .is (.name "PaletteSize6YColorCdf"),
    .assign (.name "TilePaletteSize6UVColorCdf") .is (.name "PaletteSize6UVColorCdf"),
    .assign (.name "TilePaletteSize7YColorCdf") .is (.name "PaletteSize7YColorCdf"),
    .assign (.name "TilePaletteSize7UVColorCdf") .is (.name "PaletteSize7UVColorCdf"),
    .assign (.name "TilePaletteSize8YColorCdf") .is (.name "PaletteSize8YColorCdf"),
    .assign (.name "TilePaletteSize8UVColorCdf") .is (.name "PaletteSize8UVColorCdf"),
    .assign (.name "TileDeltaQCdf") .is (.name "DeltaQCdf"),
    .assign (.name "TileDeltaLFCdf") .is (.name "DeltaLFCdf"),
    .assign (.name "TileDeltaLFMultiCdf") .is (.name "DeltaLFMultiCdf"),
    .assign (.name "TileIntraTxTypeSet1Cdf") .is (.name "IntraTxTypeSet1Cdf"),
    .assign (.name "TileIntraTxTypeSet2Cdf") .is (.name "IntraTxTypeSet2Cdf"),
    .assign (.name "TileInterTxTypeSet1Cdf") .is (.name "InterTxTypeSet1Cdf"),
    .assign (.name "TileInterTxTypeSet2Cdf") .is (.name "InterTxTypeSet2Cdf"),
    .assign (.name "TileInterTxTypeSet3Cdf") .is (.name "InterTxTypeSet3Cdf"),
    .assign (.name "TileUseObmcCdf") .is (.name "UseObmcCdf"),
    .assign (.name "TileInterIntraCdf") .is (.name "InterIntraCdf"),
    .assign (.name "TileCompRefTypeCdf") .is (.name "CompRefTypeCdf"),
    .assign (.name "TileCflSignCdf") .is (.name "CflSignCdf"),
    .assign (.name "TileUniCompRefCdf") .is (.name "UniCompRefCdf"),
    .assign (.name "TileWedgeInterIntraCdf") .is (.name "WedgeInterIntraCdf"),
    .assign (.name "TileCompGroupIdxCdf") .is (.name "CompGroupIdxCdf"),
    .assign (.name "TileCompoundIdxCdf") .is (.name "CompoundIdxCdf"),
    .assign (.name "TileCompoundTypeCdf") .is (.name "CompoundTypeCdf"),
    .assign (.name "TileInterIntraModeCdf") .is (.name "InterIntraModeCdf"),
    .assign (.name "TileWedgeIndexCdf") .is (.name "WedgeIndexCdf"),
    .assign (.name "TileCflAlphaCdf") .is (.name "CflAlphaCdf"),
    .assign (.name "TileUseWienerCdf") .is (.name "UseWienerCdf"),
    .assign (.name "TileUseSgrprojCdf") .is (.name "UseSgrprojCdf"),
    .assign (.name "TileRestorationTypeCdf") .is (.name "RestorationTypeCdf"),
    .assign (.name "TileTxbSkipCdf") .is (.name "TxbSkipCdf"),
    .assign (.name "TileEobPt16Cdf") .is (.name "EobPt16Cdf"),
    .assign (.name "TileEobPt32Cdf") .is (.name "EobPt32Cdf"),
    .assign (.name "TileEobPt64Cdf") .is (.name "EobPt64Cdf"),
    .assign (.name "TileEobPt128Cdf") .is (.name "EobPt128Cdf"),
    .assign (.name "TileEobPt256Cdf") .is (.name "EobPt256Cdf"),
    .assign (.name "TileEobPt512Cdf") .is (.name "EobPt512Cdf"),
    .assign (.name "TileEobPt1024Cdf") .is (.name "EobPt1024Cdf"),
    .assign (.name "TileEobExtraCdf") .is (.name "EobExtraCdf"),
    .assign (.name "TileDcSignCdf") .is (.name "DcSignCdf"),
    .assign (.name "TileCoeffBaseEobCdf") .is (.name "CoeffBaseEobCdf"),
    .assign (.name "TileCoeffBaseCdf") .is (.name "CoeffBaseCdf"),
    .assign (.name "TileCoeffBrCdf") .is (.name "CoeffBrCdf")]

/-- Av1 8.2.3, from its words. -/
def process_8_2_3 : Function where
  name := "process_8_2_3"
  «section» := "8.2.3"
  parameters := []
  body := [
    .assign (.at (.name "cdf") (.num 0)) .is (.between .left (.num 1) (.num 14)),
    .assign (.at (.name "cdf") (.num 1)) .is (.between .left (.num 1) (.num 15)),
    .assign (.at (.name "cdf") (.num 2)) .is (.num 0),
    .give (some (.call "read_symbol" [.name "cdf"]))]

/-- Av1 8.2.4, from its words. -/
def process_8_2_4 : Function where
  name := "process_8_2_4"
  «section» := "8.2.4"
  parameters := []
  body := [
    .require (.between .ge (.name "SymbolMaxBits") (.before .minus (.num 14))),
    .assign (.name "trailingBitPosition") .is (.between .minus (.call "get_position" []) (.call "Min" [.num 15, .between .plus (.name "SymbolMaxBits") (.num 15)])),
    .step (.call "advance" [.call "Max" [.num 0, .name "SymbolMaxBits"]]),
    .assign (.name "paddingEndPosition") .is (.call "get_position" []),
    .require (.between .eq (.call "bit_at" [.name "trailingBitPosition"]) (.num 1)),
    .forLoop (.assign (.name "x") .is (.between .plus (.name "trailingBitPosition") (.num 1))) (.between .lt (.name "x") (.name "paddingEndPosition")) (.step (.after (.name "x") true))
      (.require (.between .eq (.call "bit_at" [.name "x"]) (.num 0))),
    .branch (.between .and (.between .eq (.name "disable_frame_end_update_cdf") (.num 0)) (.between .eq (.name "TileNum") (.name "context_update_tile_id")))
      (.block [
        .assign (.name "SavedYModeCdf") .is (.name "TileYModeCdf"),
        .assign (.name "SavedUVModeCflNotAllowedCdf") .is (.name "TileUVModeCflNotAllowedCdf"),
        .assign (.name "SavedUVModeCflAllowedCdf") .is (.name "TileUVModeCflAllowedCdf"),
        .assign (.name "SavedAngleDeltaCdf") .is (.name "TileAngleDeltaCdf"),
        .assign (.name "SavedIntrabcCdf") .is (.name "TileIntrabcCdf"),
        .assign (.name "SavedPartitionW8Cdf") .is (.name "TilePartitionW8Cdf"),
        .assign (.name "SavedPartitionW16Cdf") .is (.name "TilePartitionW16Cdf"),
        .assign (.name "SavedPartitionW32Cdf") .is (.name "TilePartitionW32Cdf"),
        .assign (.name "SavedPartitionW64Cdf") .is (.name "TilePartitionW64Cdf"),
        .assign (.name "SavedPartitionW128Cdf") .is (.name "TilePartitionW128Cdf"),
        .assign (.name "SavedSegmentIdCdf") .is (.name "TileSegmentIdCdf"),
        .assign (.name "SavedSegmentIdPredictedCdf") .is (.name "TileSegmentIdPredictedCdf"),
        .assign (.name "SavedTx8x8Cdf") .is (.name "TileTx8x8Cdf"),
        .assign (.name "SavedTx16x16Cdf") .is (.name "TileTx16x16Cdf"),
        .assign (.name "SavedTx32x32Cdf") .is (.name "TileTx32x32Cdf"),
        .assign (.name "SavedTx64x64Cdf") .is (.name "TileTx64x64Cdf"),
        .assign (.name "SavedTxfmSplitCdf") .is (.name "TileTxfmSplitCdf"),
        .assign (.name "SavedFilterIntraModeCdf") .is (.name "TileFilterIntraModeCdf"),
        .assign (.name "SavedFilterIntraCdf") .is (.name "TileFilterIntraCdf"),
        .assign (.name "SavedInterpFilterCdf") .is (.name "TileInterpFilterCdf"),
        .assign (.name "SavedMotionModeCdf") .is (.name "TileMotionModeCdf"),
        .assign (.name "SavedNewMvCdf") .is (.name "TileNewMvCdf"),
        .assign (.name "SavedZeroMvCdf") .is (.name "TileZeroMvCdf"),
        .assign (.name "SavedRefMvCdf") .is (.name "TileRefMvCdf"),
        .assign (.name "SavedCompoundModeCdf") .is (.name "TileCompoundModeCdf"),
        .assign (.name "SavedDrlModeCdf") .is (.name "TileDrlModeCdf"),
        .assign (.name "SavedIsInterCdf") .is (.name "TileIsInterCdf"),
        .assign (.name "SavedCompModeCdf") .is (.name "TileCompModeCdf"),
        .assign (.name "SavedSkipModeCdf") .is (.name "TileSkipModeCdf"),
        .assign (.name "SavedSkipCdf") .is (.name "TileSkipCdf"),
        .assign (.name "SavedCompRefCdf") .is (.name "TileCompRefCdf"),
        .assign (.name "SavedCompBwdRefCdf") .is (.name "TileCompBwdRefCdf"),
        .assign (.name "SavedSingleRefCdf") .is (.name "TileSingleRefCdf"),
        .assign (.name "SavedMvJointCdf") .is (.name "TileMvJointCdf"),
        .assign (.name "SavedMvClassCdf") .is (.name "TileMvClassCdf"),
        .assign (.name "SavedMvClass0BitCdf") .is (.name "TileMvClass0BitCdf"),
        .assign (.name "SavedMvFrCdf") .is (.name "TileMvFrCdf"),
        .assign (.name "SavedMvClass0FrCdf") .is (.name "TileMvClass0FrCdf"),
        .assign (.name "SavedMvClass0HpCdf") .is (.name "TileMvClass0HpCdf"),
        .assign (.name "SavedMvSignCdf") .is (.name "TileMvSignCdf"),
        .assign (.name "SavedMvBitCdf") .is (.name "TileMvBitCdf"),
        .assign (.name "SavedMvHpCdf") .is (.name "TileMvHpCdf"),
        .assign (.name "SavedPaletteYModeCdf") .is (.name "TilePaletteYModeCdf"),
        .assign (.name "SavedPaletteUVModeCdf") .is (.name "TilePaletteUVModeCdf"),
        .assign (.name "SavedPaletteYSizeCdf") .is (.name "TilePaletteYSizeCdf"),
        .assign (.name "SavedPaletteUVSizeCdf") .is (.name "TilePaletteUVSizeCdf"),
        .assign (.name "SavedPaletteSize2YColorCdf") .is (.name "TilePaletteSize2YColorCdf"),
        .assign (.name "SavedPaletteSize2UVColorCdf") .is (.name "TilePaletteSize2UVColorCdf"),
        .assign (.name "SavedPaletteSize3YColorCdf") .is (.name "TilePaletteSize3YColorCdf"),
        .assign (.name "SavedPaletteSize3UVColorCdf") .is (.name "TilePaletteSize3UVColorCdf"),
        .assign (.name "SavedPaletteSize4YColorCdf") .is (.name "TilePaletteSize4YColorCdf"),
        .assign (.name "SavedPaletteSize4UVColorCdf") .is (.name "TilePaletteSize4UVColorCdf"),
        .assign (.name "SavedPaletteSize5YColorCdf") .is (.name "TilePaletteSize5YColorCdf"),
        .assign (.name "SavedPaletteSize5UVColorCdf") .is (.name "TilePaletteSize5UVColorCdf"),
        .assign (.name "SavedPaletteSize6YColorCdf") .is (.name "TilePaletteSize6YColorCdf"),
        .assign (.name "SavedPaletteSize6UVColorCdf") .is (.name "TilePaletteSize6UVColorCdf"),
        .assign (.name "SavedPaletteSize7YColorCdf") .is (.name "TilePaletteSize7YColorCdf"),
        .assign (.name "SavedPaletteSize7UVColorCdf") .is (.name "TilePaletteSize7UVColorCdf"),
        .assign (.name "SavedPaletteSize8YColorCdf") .is (.name "TilePaletteSize8YColorCdf"),
        .assign (.name "SavedPaletteSize8UVColorCdf") .is (.name "TilePaletteSize8UVColorCdf"),
        .assign (.name "SavedDeltaQCdf") .is (.name "TileDeltaQCdf"),
        .assign (.name "SavedDeltaLFCdf") .is (.name "TileDeltaLFCdf"),
        .assign (.name "SavedDeltaLFMultiCdf") .is (.name "TileDeltaLFMultiCdf"),
        .assign (.name "SavedIntraTxTypeSet1Cdf") .is (.name "TileIntraTxTypeSet1Cdf"),
        .assign (.name "SavedIntraTxTypeSet2Cdf") .is (.name "TileIntraTxTypeSet2Cdf"),
        .assign (.name "SavedInterTxTypeSet1Cdf") .is (.name "TileInterTxTypeSet1Cdf"),
        .assign (.name "SavedInterTxTypeSet2Cdf") .is (.name "TileInterTxTypeSet2Cdf"),
        .assign (.name "SavedInterTxTypeSet3Cdf") .is (.name "TileInterTxTypeSet3Cdf"),
        .assign (.name "SavedUseObmcCdf") .is (.name "TileUseObmcCdf"),
        .assign (.name "SavedInterIntraCdf") .is (.name "TileInterIntraCdf"),
        .assign (.name "SavedCompRefTypeCdf") .is (.name "TileCompRefTypeCdf"),
        .assign (.name "SavedCflSignCdf") .is (.name "TileCflSignCdf"),
        .assign (.name "SavedUniCompRefCdf") .is (.name "TileUniCompRefCdf"),
        .assign (.name "SavedWedgeInterIntraCdf") .is (.name "TileWedgeInterIntraCdf"),
        .assign (.name "SavedCompGroupIdxCdf") .is (.name "TileCompGroupIdxCdf"),
        .assign (.name "SavedCompoundIdxCdf") .is (.name "TileCompoundIdxCdf"),
        .assign (.name "SavedCompoundTypeCdf") .is (.name "TileCompoundTypeCdf"),
        .assign (.name "SavedInterIntraModeCdf") .is (.name "TileInterIntraModeCdf"),
        .assign (.name "SavedWedgeIndexCdf") .is (.name "TileWedgeIndexCdf"),
        .assign (.name "SavedCflAlphaCdf") .is (.name "TileCflAlphaCdf"),
        .assign (.name "SavedUseWienerCdf") .is (.name "TileUseWienerCdf"),
        .assign (.name "SavedUseSgrprojCdf") .is (.name "TileUseSgrprojCdf"),
        .assign (.name "SavedRestorationTypeCdf") .is (.name "TileRestorationTypeCdf"),
        .assign (.name "SavedTxbSkipCdf") .is (.name "TileTxbSkipCdf"),
        .assign (.name "SavedEobPt16Cdf") .is (.name "TileEobPt16Cdf"),
        .assign (.name "SavedEobPt32Cdf") .is (.name "TileEobPt32Cdf"),
        .assign (.name "SavedEobPt64Cdf") .is (.name "TileEobPt64Cdf"),
        .assign (.name "SavedEobPt128Cdf") .is (.name "TileEobPt128Cdf"),
        .assign (.name "SavedEobPt256Cdf") .is (.name "TileEobPt256Cdf"),
        .assign (.name "SavedEobPt512Cdf") .is (.name "TileEobPt512Cdf"),
        .assign (.name "SavedEobPt1024Cdf") .is (.name "TileEobPt1024Cdf"),
        .assign (.name "SavedEobExtraCdf") .is (.name "TileEobExtraCdf"),
        .assign (.name "SavedDcSignCdf") .is (.name "TileDcSignCdf"),
        .assign (.name "SavedCoeffBaseEobCdf") .is (.name "TileCoeffBaseEobCdf"),
        .assign (.name "SavedCoeffBaseCdf") .is (.name "TileCoeffBaseCdf"),
        .assign (.name "SavedCoeffBrCdf") .is (.name "TileCoeffBrCdf")]) .skip]

/-- Av1 8.2.5, from its words. -/
def process_8_2_5 : Function where
  name := "process_8_2_5"
  «section» := "8.2.5"
  parameters := ["n"]
  body := [
    .assign (.name "x") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "x") .is (.between .plus (.between .times (.num 2) (.name "x")) (.call "read_bool" []))])]

/-- Av1 8.2.6, from its words. -/
def process_8_2_6 : Function where
  name := "process_8_2_6"
  «section» := "8.2.6"
  parameters := ["cdf"]
  body := [
    .assign (.name "N") .is (.between .minus (.call "length" [.name "cdf"]) (.num 1)),
    .assign (.name "cur") .is (.name "SymbolRange"),
    .assign (.name "symbol") .is (.before .minus (.num 1)),
    .doLoop
      (.block [
        .step (.after (.name "symbol") true),
        .assign (.name "prev") .is (.name "cur"),
        .assign (.name "f") .is (.between .minus (.paren (.between .left (.num 1) (.num 15))) (.at (.name "cdf") (.name "symbol"))),
        .assign (.name "cur") .is (.between .right (.paren (.between .times (.paren (.between .right (.name "SymbolRange") (.num 8))) (.paren (.between .right (.name "f") (.name "EC_PROB_SHIFT"))))) (.paren (.between .minus (.num 7) (.name "EC_PROB_SHIFT")))),
        .assign (.name "cur") .plus (.between .times (.name "EC_MIN_PROB") (.paren (.between .minus (.between .minus (.name "N") (.name "symbol")) (.num 1))))])
      (.between .lt (.name "SymbolValue") (.name "cur")),
    .assign (.name "SymbolRange") .is (.between .minus (.name "prev") (.name "cur")),
    .assign (.name "SymbolValue") .is (.between .minus (.name "SymbolValue") (.name "cur")),
    .assign (.name "bits") .is (.between .minus (.num 15) (.call "FloorLog2" [.name "SymbolRange"])),
    .assign (.name "SymbolRange") .is (.between .left (.name "SymbolRange") (.name "bits")),
    .assign (.name "numBits") .is (.call "Min" [.name "bits", .call "Max" [.num 0, .name "SymbolMaxBits"]]),
    .assign (.name "newData") .is (.call "f" [.name "numBits"]),
    .assign (.name "paddedData") .is (.between .left (.name "newData") (.paren (.between .minus (.name "bits") (.name "numBits")))),
    .assign (.name "SymbolValue") .is (.between .bitXor (.name "paddedData") (.paren (.between .minus (.paren (.between .left (.paren (.between .plus (.name "SymbolValue") (.num 1))) (.name "bits"))) (.num 1)))),
    .assign (.name "SymbolMaxBits") .is (.between .minus (.name "SymbolMaxBits") (.name "bits")),
    .branch (.between .eq (.name "disable_cdf_update") (.num 0))
      (.block [
        .assign (.name "rate") .is (.between .plus (.between .plus (.between .plus (.num 3) (.paren (.between .gt (.at (.name "cdf") (.name "N")) (.num 15)))) (.paren (.between .gt (.at (.name "cdf") (.name "N")) (.num 31)))) (.call "Min" [.call "FloorLog2" [.name "N"], .num 2])),
        .assign (.name "tmp") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .minus (.name "N") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "tmp") .is (.choice (.paren (.between .eq (.name "i") (.name "symbol"))) (.paren (.between .left (.num 1) (.num 15))) (.name "tmp")),
            .branch (.between .lt (.name "tmp") (.at (.name "cdf") (.name "i")))
              (.block [
                .assign (.at (.name "cdf") (.name "i")) .minus (.paren (.between .right (.paren (.between .minus (.at (.name "cdf") (.name "i")) (.name "tmp"))) (.name "rate")))])
              (.block [
                .assign (.at (.name "cdf") (.name "i")) .plus (.paren (.between .right (.paren (.between .minus (.name "tmp") (.at (.name "cdf") (.name "i")))) (.name "rate")))])]),
        .assign (.at (.name "cdf") (.name "N")) .plus (.paren (.between .lt (.at (.name "cdf") (.name "N")) (.num 32)))]) .skip]

end Codecs.Av1
