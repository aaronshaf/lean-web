-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Gen.Av1.SE_4
import Codecs.Gen.Av1.SE_5
import Codecs.Notation.Cell

/-! # AV1, what printed tables say, and formulas about time -/

namespace Codecs.Av1

open Codecs.Notation

/-- What some printed tables say to a program, a list for each row, by their units. -/
def printed : List (String × List (List Cell)) := [
  ("4.10.7/table-1", [
    [.number 0 0, .bits 0 3, .bits 0 2, .blank],
    [.number 1 0, .bits 1 3, .bits 1 2, .blank],
    [.number 2 0, .bits 2 3, .bits 2 2, .blank],
    [.number 3 0, .bits 3 3, .bits 6 3, .blank],
    [.number 4 0, .bits 4 3, .bits 7 3, .blank]]),
  ("6.7.5/table-1", [
    [.number 0 0, .name "SCALABILITY_L1T2"],
    [.number 1 0, .name "SCALABILITY_L1T3"],
    [.number 2 0, .name "SCALABILITY_L2T1"],
    [.number 3 0, .name "SCALABILITY_L2T2"],
    [.number 4 0, .name "SCALABILITY_L2T3"],
    [.number 5 0, .name "SCALABILITY_S2T1"],
    [.number 6 0, .name "SCALABILITY_S2T2"],
    [.number 7 0, .name "SCALABILITY_S2T3"],
    [.number 8 0, .name "SCALABILITY_L2T1h"],
    [.number 9 0, .name "SCALABILITY_L2T2h"],
    [.number 10 0, .name "SCALABILITY_L2T3h"],
    [.number 11 0, .name "SCALABILITY_S2T1h"],
    [.number 12 0, .name "SCALABILITY_S2T2h"],
    [.number 13 0, .name "SCALABILITY_S2T3h"],
    [.number 14 0, .name "SCALABILITY_SS"],
    [.number 15 0, .name "SCALABILITY_L3T1"],
    [.number 16 0, .name "SCALABILITY_L3T2"],
    [.number 17 0, .name "SCALABILITY_L3T3"],
    [.number 18 0, .name "SCALABILITY_S3T1"],
    [.number 19 0, .name "SCALABILITY_S3T2"],
    [.number 20 0, .name "SCALABILITY_S3T3"],
    [.number 21 0, .name "SCALABILITY_L3T2_KEY"],
    [.number 22 0, .name "SCALABILITY_L3T3_KEY"],
    [.number 23 0, .name "SCALABILITY_L4T5_KEY"],
    [.number 24 0, .name "SCALABILITY_L4T7_KEY"],
    [.number 25 0, .name "SCALABILITY_L3T2_KEY_SHIFT"],
    [.number 26 0, .name "SCALABILITY_L3T3_KEY_SHIFT"],
    [.number 27 0, .name "SCALABILITY_L4T5_KEY_SHIFT"],
    [.number 28 0, .name "SCALABILITY_L4T7_KEY_SHIFT"]]),
  ("6.7.5/table-2", [
    [.name "SCALABILITY_L1T2", .number 1 0, .blank, .number 2 0, .blank],
    [.name "SCALABILITY_L1T3", .number 1 0, .blank, .number 3 0, .blank],
    [.name "SCALABILITY_L2T1", .number 2 0, .number 2 0, .number 1 0, .truth true],
    [.name "SCALABILITY_L2T2", .number 2 0, .number 2 0, .number 2 0, .truth true],
    [.name "SCALABILITY_L2T3", .number 2 0, .number 2 0, .number 3 0, .truth true],
    [.name "SCALABILITY_S2T1", .number 2 0, .number 2 0, .number 1 0, .truth false],
    [.name "SCALABILITY_S2T2", .number 2 0, .number 2 0, .number 2 0, .truth false],
    [.name "SCALABILITY_S2T3", .number 2 0, .number 2 0, .number 3 0, .truth false],
    [.name "SCALABILITY_L2T1h", .number 2 0, .number 15 1, .number 1 0, .truth true],
    [.name "SCALABILITY_L2T2h", .number 2 0, .number 15 1, .number 2 0, .truth true],
    [.name "SCALABILITY_L2T3h", .number 2 0, .number 15 1, .number 3 0, .truth true],
    [.name "SCALABILITY_S2T1h", .number 2 0, .number 15 1, .number 1 0, .truth false],
    [.name "SCALABILITY_S2T2h", .number 2 0, .number 15 1, .number 2 0, .truth false],
    [.name "SCALABILITY_S2T3h", .number 2 0, .number 15 1, .number 3 0, .truth false],
    [.name "SCALABILITY_L3T1", .number 3 0, .number 2 0, .number 1 0, .truth true],
    [.name "SCALABILITY_L3T2", .number 3 0, .number 2 0, .number 2 0, .truth true],
    [.name "SCALABILITY_L3T3", .number 3 0, .number 2 0, .number 3 0, .truth true],
    [.name "SCALABILITY_S3T1", .number 3 0, .number 2 0, .number 1 0, .truth false],
    [.name "SCALABILITY_S3T2", .number 3 0, .number 2 0, .number 2 0, .truth false],
    [.name "SCALABILITY_S3T3", .number 3 0, .number 2 0, .number 3 0, .truth false],
    [.name "SCALABILITY_L3T2_KEY", .number 3 0, .number 2 0, .number 2 0, .truth true],
    [.name "SCALABILITY_L3T3_KEY", .number 3 0, .number 2 0, .number 3 0, .truth true],
    [.name "SCALABILITY_L4T5_KEY", .number 4 0, .number 2 0, .number 5 0, .truth true],
    [.name "SCALABILITY_L4T7_KEY", .number 4 0, .number 2 0, .number 7 0, .truth true],
    [.name "SCALABILITY_L3T2_KEY_SHIFT", .number 3 0, .number 2 0, .number 2 0, .truth true],
    [.name "SCALABILITY_L3T3_KEY_SHIFT", .number 3 0, .number 2 0, .number 3 0, .truth true],
    [.name "SCALABILITY_L4T5_KEY_SHIFT", .number 4 0, .number 2 0, .number 5 0, .truth true],
    [.name "SCALABILITY_L4T7_KEY_SHIFT", .number 4 0, .number 2 0, .number 7 0, .truth true]]),
  ("9.2/table-1", [
    [.name "Default_Scan_4x8", .name "Default_Scan_8x4", .blank],
    [.name "Default_Scan_16x32", .name "Default_Scan_32x16", .blank],
    [.name "Default_Scan_16x4", .name "Default_Scan_4x16", .blank],
    [.name "Default_Scan_16x8", .name "Default_Scan_8x16", .blank],
    [.name "Default_Scan_32x8", .name "Default_Scan_8x32", .blank],
    [.name "Mcol_Scan_4x4", .name "Mrow_Scan_4x4", .blank],
    [.name "Mcol_Scan_4x8", .name "Mrow_Scan_8x4", .blank],
    [.name "Mcol_Scan_8x8", .name "Mrow_Scan_8x8", .blank],
    [.name "Mcol_Scan_16x8", .name "Mrow_Scan_8x16", .blank],
    [.name "Mcol_Scan_16x16", .name "Mrow_Scan_16x16", .blank],
    [.name "Mcol_Scan_16x4", .name "Mrow_Scan_4x16", .blank],
    [.name "Mrow_Scan_4x4", .name "Mcol_Scan_4x4", .blank],
    [.name "Mrow_Scan_4x8", .name "Mcol_Scan_8x4", .blank],
    [.name "Mrow_Scan_8x8", .name "Mcol_Scan_8x8", .blank],
    [.name "Mrow_Scan_16x8", .name "Mcol_Scan_8x16", .blank],
    [.name "Mrow_Scan_16x16", .name "Mcol_Scan_16x16", .blank],
    [.name "Mrow_Scan_16x4", .name "Mcol_Scan_4x16", .blank]]),
  ("A.3/table-1", [
    [.number 0 0, .number 20 1],
    [.number 1 0, .number 21 1],
    [.number 2 0, .number 22 1],
    [.number 3 0, .number 23 1],
    [.number 4 0, .number 30 1],
    [.number 5 0, .number 31 1],
    [.number 6 0, .number 32 1],
    [.number 7 0, .number 33 1],
    [.number 8 0, .number 40 1],
    [.number 9 0, .number 41 1],
    [.number 10 0, .number 42 1],
    [.number 11 0, .number 43 1],
    [.number 12 0, .number 50 1],
    [.number 13 0, .number 51 1],
    [.number 14 0, .number 52 1],
    [.number 15 0, .number 53 1],
    [.number 16 0, .number 60 1],
    [.number 17 0, .number 61 1],
    [.number 18 0, .number 62 1],
    [.number 19 0, .number 63 1],
    [.number 20 0, .number 70 1],
    [.number 21 0, .number 71 1],
    [.number 22 0, .number 72 1],
    [.number 23 0, .number 73 1],
    [.number 31 0, .blank]]),
  ("A.3/table-2", [
    [.number 20 1, .number 147456 0, .number 2048 0, .number 1152 0, .number 4423680 0, .number 5529600 0],
    [.number 21 1, .number 278784 0, .number 2816 0, .number 1584 0, .number 8363520 0, .number 10454400 0],
    [.number 30 1, .number 665856 0, .number 4352 0, .number 2448 0, .number 19975680 0, .number 24969600 0],
    [.number 31 1, .number 1065024 0, .number 5504 0, .number 3096 0, .number 31950720 0, .number 39938400 0],
    [.number 40 1, .number 2359296 0, .number 6144 0, .number 3456 0, .number 70778880 0, .number 77856768 0],
    [.number 41 1, .number 2359296 0, .number 6144 0, .number 3456 0, .number 141557760 0, .number 155713536 0],
    [.number 50 1, .number 8912896 0, .number 8192 0, .number 4352 0, .number 267386880 0, .number 273715200 0],
    [.number 51 1, .number 8912896 0, .number 8192 0, .number 4352 0, .number 534773760 0, .number 547430400 0],
    [.number 52 1, .number 8912896 0, .number 8192 0, .number 4352 0, .number 1069547520 0, .number 1094860800 0],
    [.number 53 1, .number 8912896 0, .number 8192 0, .number 4352 0, .number 1069547520 0, .number 1176502272 0],
    [.number 60 1, .number 35651584 0, .number 16384 0, .number 8704 0, .number 1069547520 0, .number 1176502272 0],
    [.number 61 1, .number 35651584 0, .number 16384 0, .number 8704 0, .number 2139095040 0, .number 2189721600 0],
    [.number 62 1, .number 35651584 0, .number 16384 0, .number 8704 0, .number 4278190080 0, .number 4379443200 0],
    [.number 63 1, .number 35651584 0, .number 16384 0, .number 8704 0, .number 4278190080 0, .number 4706009088 0]]),
  ("A.3/table-3", [
    [.number 20 1, .number 150 0, .number 15 1, .blank, .number 2 0, .blank, .number 8 0, .number 4 0, .blank],
    [.number 21 1, .number 150 0, .number 30 1, .blank, .number 2 0, .blank, .number 8 0, .number 4 0, .blank],
    [.number 30 1, .number 150 0, .number 60 1, .blank, .number 2 0, .blank, .number 16 0, .number 6 0, .blank],
    [.number 31 1, .number 150 0, .number 100 1, .blank, .number 2 0, .blank, .number 16 0, .number 6 0, .blank],
    [.number 40 1, .number 300 0, .number 120 1, .number 300 1, .number 4 0, .number 4 0, .number 32 0, .number 8 0, .blank],
    [.number 41 1, .number 300 0, .number 200 1, .number 500 1, .number 4 0, .number 4 0, .number 32 0, .number 8 0, .blank],
    [.number 50 1, .number 300 0, .number 300 1, .number 1000 1, .number 6 0, .number 4 0, .number 64 0, .number 8 0, .blank],
    [.number 51 1, .number 300 0, .number 400 1, .number 1600 1, .number 8 0, .number 4 0, .number 64 0, .number 8 0, .blank],
    [.number 52 1, .number 300 0, .number 600 1, .number 2400 1, .number 8 0, .number 4 0, .number 64 0, .number 8 0, .blank],
    [.number 53 1, .number 300 0, .number 600 1, .number 2400 1, .number 8 0, .number 4 0, .number 64 0, .number 8 0, .blank],
    [.number 60 1, .number 300 0, .number 600 1, .number 2400 1, .number 8 0, .number 4 0, .number 128 0, .number 16 0, .blank],
    [.number 61 1, .number 300 0, .number 1000 1, .number 4800 1, .number 8 0, .number 4 0, .number 128 0, .number 16 0, .blank],
    [.number 62 1, .number 300 0, .number 1600 1, .number 8000 1, .number 8 0, .number 4 0, .number 128 0, .number 16 0, .blank],
    [.number 63 1, .number 300 0, .number 1600 1, .number 8000 1, .number 8 0, .number 4 0, .number 128 0, .number 16 0, .blank]])]

/-- Formulas about time, by their units. -/
def formulas : List (String × List Stmt) := [
  ("6.4.3/steps-1", [
    .assign (.name "DispCT") .is (.between .real (.name "num_units_in_display_tick") (.name "time_scale"))]),
  ("6.4.4/steps-1", [
    .assign (.name "DecCT") .is (.between .real (.name "num_units_in_decoding_tick") (.name "time_scale"))]),
  ("A.3/steps-1", [
    .assign (.name "NumIndependent") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "temporal_group_size")) (.step (.after (.name "i") true))
      (.block [
        .branch (.at (.name "temporal_group_temporal_id") (.name "i"))
          (.block [
            .assign (.name "independent") .is (.num 1),
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.at (.name "temporal_group_ref_cnt") (.name "i"))) (.step (.after (.name "j") true))
              (.block [
                .assign (.name "ref") .is (.between .mod (.paren (.between .plus (.between .minus (.name "i") (.at (.at (.name "temporal_group_ref_pic_diff") (.name "i")) (.name "j"))) (.name "temporal_group_size"))) (.name "temporal_group_size")),
                .branch (.between .eq (.at (.name "temporal_group_temporal_id") (.name "ref")) (.at (.name "temporal_group_temporal_id") (.name "i")))
                  (.assign (.name "independent") .is (.num 0)) .skip]),
            .assign (.name "NumIndependent") .plus (.name "independent")]) .skip]),
    .assign (.name "TemporalParallelNum") .is (.name "temporal_group_size"),
    .assign (.name "TemporalParallelDen") .is (.between .minus (.name "temporal_group_size") (.name "NumIndependent"))]),
  ("E.4.1/steps-1", [
    .assign (.at (.name "FirstBitArrival") (.name "i")) .is (.call "max" [.at (.name "LastBitArrival") (.between .minus (.name "i") (.num 1)), .at (.name "LatestArrivalTime") (.name "i")])]),
  ("E.4.1/steps-2", [
    .assign (.at (.name "LatestArrivalTime") (.name "i")) .is (.between .minus (.at (.name "ScheduledRemoval") (.name "i")) (.between .real (.paren (.between .plus (.name "encoder_buffer_delay") (.name "decoder_buffer_delay"))) (.num 90000)))]),
  ("E.4.2/steps-1", [
    .assign (.at (.name "LastBitArrival") (.name "i")) .is (.between .plus (.at (.name "FirstBitArrival") (.name "i")) (.between .real (.at (.name "CodedBits") (.name "i")) (.name "BitRate")))]),
  ("E.4.3/steps-1", [
    .assign (.at (.name "ScheduledRemoval") (.name "i")) .is (.at (.name "ScheduledRemovalTiming") (.name "i"))]),
  ("E.4.3/steps-2", [
    .assign (.at (.name "ScheduledRemoval") (.name "i")) .is (.at (.name "ScheduledRemovalResource") (.name "i"))]),
  ("E.4.4/steps-1", [
    .assign (.at (.name "ScheduledRemovalTiming") (.num 0)) .is (.between .real (.name "decoder_buffer_delay") (.num 90000)),
    .assign (.at (.name "ScheduledRemovalTiming") (.name "i")) .is (.between .plus (.at (.name "ScheduledRemovalTiming") (.name "PrevRap")) (.between .times (.at (.name "buffer_removal_time") (.name "i")) (.name "DecCT")))]),
  ("E.4.4/steps-2", [
    .assign (.at (.name "Removal") (.name "i")) .is (.at (.name "ScheduledRemovalTiming") (.name "i"))]),
  ("E.4.4/steps-3", [
    .assign (.at (.name "Removal") (.name "i")) .is (.between .times (.call "ceil" [.between .real (.at (.name "LastBitArrival") (.name "i")) (.name "DecCT")]) (.name "DecCT"))]),
  ("E.4.4/steps-4", [
    .assign (.at (.name "Removal") (.name "i")) .is (.at (.name "ScheduledRemovalTiming") (.name "i"))]),
  ("E.4.7/steps-1", [
    .assign (.name "InitialPresentationDelay") .is (.between .plus (.at (.name "Removal") (.name "initial_display_delay_minus_1")) (.at (.name "TimeToDecode") (.name "initial_display_delay_minus_1")))]),
  ("E.4.7/steps-2", [
    .assign (.at (.name "PresentationTime") (.num 0)) .is (.name "InitialPresentationDelay"),
    .assign (.at (.name "PresentationTime") (.name "j")) .is (.between .plus (.at (.name "PresentationTime") (.name "PrevPresent")) (.between .times (.at (.name "frame_presentation_time") (.name "j")) (.name "DispCT")))]),
  ("E.4.7/steps-3", [
    .assign (.at (.name "PresentationTime") (.num 0)) .is (.name "InitialPresentationDelay"),
    .assign (.at (.name "PresentationTime") (.name "j")) .is (.between .plus (.at (.name "PresentationTime") (.between .minus (.name "j") (.num 1))) (.between .times (.paren (.between .plus (.name "num_ticks_per_picture_minus_1") (.num 1))) (.name "DispCT")))]),
  ("E.4.7/steps-4", [
    .assign (.at (.name "PresentationInterval") (.name "j")) .is (.between .minus (.at (.name "PresentationTime") (.between .plus (.name "j") (.num 1))) (.at (.name "PresentationTime") (.name "j")))]),
  ("E.6.2/steps-1", [
    .assign (.at (.name "TimeDelta") (.name "i")) .is (.between .times (.paren (.between .minus (.at (.name "ScheduledRemoval") (.name "i")) (.at (.name "LastBitArrival") (.between .minus (.name "i") (.num 1))))) (.num 90000))]),
  ("E.6.2/steps-2", [
    .give (some (.between .le (.name "decoder_buffer_delay") (.call "ceil" [.at (.name "TimeDelta") (.name "i")])))]),
  ("E.6.4/steps-1", [
    .give (some (.between .lt (.at (.name "ScheduledRemoval") (.name "i")) (.at (.name "LastBitArrival") (.name "i"))))]),
  ("E.6.5/steps-1", [
    .give (some (.between .ge (.between .minus (.at (.name "ScheduledRemoval") (.between .plus (.name "i") (.num 1))) (.at (.name "Removal") (.name "i"))) (.call "Max" [.at (.name "TimeToDecode") (.name "i"), .between .real (.num 1) (.name "MaxNumFrameHeadersPerSec")])))]),
  ("E.6.6/steps-1", [
    .assign (.name "MinFrameTime") .is (.between .real (.name "MaxTotalDecodedSampleRate") (.paren (.between .times (.name "MaxNumFrameHeadersSec") (.name "MaxTotalDisplaySampleRate")))),
    .give (some (.between .ge (.at (.name "PresentationInterval") (.name "j")) (.call "Max" [.between .real (.name "LumaPels") (.name "MaxTotalDisplaySampleRate"), .name "MinFrameTime"])))]),
  ("E.6.7/steps-1", [
    .give (some (.between .le (.between .plus (.at (.name "Removal") (.name "i")) (.at (.name "TimeToDecode") (.name "i"))) (.at (.name "PresentationTime") (.name "i"))))])]

/-- The functions of the model of a decoder. -/
def modelFunctions : List Function := [time_next_buffer_is_free, time_to_decode_frame, free_buffer, initialize_buffer_pool, get_free_buffer, update_ref_buffers, start_decode_at_removal_time, frames_in_buffer_pool, get_next_frame, decode_process]

end Codecs.Av1
