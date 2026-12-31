import Raster.Sdl

/-!
# AV1 Codec ISO Media File Format Binding

The classes of its boxes, by the section in which each stands. A program writes this from the text.
-/

namespace Mp4.Gen.Av1Isobmff

open Raster.Sdl

/-- av1sampleentry-syntax -/
def AV1SampleEntry : Class where
  name := "AV1SampleEntry"
  parent := some ⟨"VisualSampleEntry", [(none, (.code "av01"))]⟩
  body := [
    .field { kind := (.class_ ⟨"AV1CodecConfigurationBox", []⟩), name := "config" }]

/-- `config` -/
def AV1SampleEntry.config : Name Value := ⟨"config"⟩

/-- av1codecconfigurationbox-syntax -/
def AV1CodecConfigurationBox : Class where
  name := "AV1CodecConfigurationBox"
  parent := some ⟨"Box", [(none, (.code "av1C"))]⟩
  body := [
    .field { kind := (.class_ ⟨"AV1CodecConfigurationRecord", []⟩), name := "av1Config" }]

/-- `av1Config` -/
def AV1CodecConfigurationBox.av1Config : Name Value := ⟨"av1Config"⟩

/-- av1codecconfigurationbox-syntax -/
def AV1CodecConfigurationRecord : Class where
  name := "AV1CodecConfigurationRecord"
  body := [
    .field { kind := (.unsigned (.number 1)), name := "marker", value := some (.number 1) },
    .field { kind := (.unsigned (.number 7)), name := "version", value := some (.number 1) },
    .field { kind := (.unsigned (.number 3)), name := "seq_profile" },
    .field { kind := (.unsigned (.number 5)), name := "seq_level_idx_0" },
    .field { kind := (.unsigned (.number 1)), name := "seq_tier_0" },
    .field { kind := (.unsigned (.number 1)), name := "high_bitdepth" },
    .field { kind := (.unsigned (.number 1)), name := "twelve_bit" },
    .field { kind := (.unsigned (.number 1)), name := "monochrome" },
    .field { kind := (.unsigned (.number 1)), name := "chroma_subsampling_x" },
    .field { kind := (.unsigned (.number 1)), name := "chroma_subsampling_y" },
    .field { kind := (.unsigned (.number 2)), name := "chroma_sample_position" },
    .field { kind := (.unsigned (.number 3)), name := "reserved" },
    .field { kind := (.unsigned (.number 1)), name := "initial_presentation_delay_present" },
    .if_ (.name "initial_presentation_delay_present") [
      .field { kind := (.unsigned (.number 4)), name := "initial_presentation_delay_minus_one" }] [
      .field { kind := (.unsigned (.number 4)), name := "reserved" }],
    .field { kind := (.unsigned (.number 8)), name := "configOBUs", size := some none }]

/-- `marker` -/
def AV1CodecConfigurationRecord.marker : Name Nat := ⟨"marker"⟩

/-- `version` -/
def AV1CodecConfigurationRecord.version : Name Nat := ⟨"version"⟩

/-- `seq_profile` -/
def AV1CodecConfigurationRecord.seq_profile : Name Nat := ⟨"seq_profile"⟩

/-- `seq_level_idx_0` -/
def AV1CodecConfigurationRecord.seq_level_idx_0 : Name Nat := ⟨"seq_level_idx_0"⟩

/-- `seq_tier_0` -/
def AV1CodecConfigurationRecord.seq_tier_0 : Name Nat := ⟨"seq_tier_0"⟩

/-- `high_bitdepth` -/
def AV1CodecConfigurationRecord.high_bitdepth : Name Nat := ⟨"high_bitdepth"⟩

/-- `twelve_bit` -/
def AV1CodecConfigurationRecord.twelve_bit : Name Nat := ⟨"twelve_bit"⟩

/-- `monochrome` -/
def AV1CodecConfigurationRecord.monochrome : Name Nat := ⟨"monochrome"⟩

/-- `chroma_subsampling_x` -/
def AV1CodecConfigurationRecord.chroma_subsampling_x : Name Nat := ⟨"chroma_subsampling_x"⟩

/-- `chroma_subsampling_y` -/
def AV1CodecConfigurationRecord.chroma_subsampling_y : Name Nat := ⟨"chroma_subsampling_y"⟩

/-- `chroma_sample_position` -/
def AV1CodecConfigurationRecord.chroma_sample_position : Name Nat := ⟨"chroma_sample_position"⟩

/-- `reserved` -/
def AV1CodecConfigurationRecord.reserved : Name Nat := ⟨"reserved"⟩

/-- `initial_presentation_delay_present` -/
def AV1CodecConfigurationRecord.initial_presentation_delay_present : Name Nat := ⟨"initial_presentation_delay_present"⟩

/-- `initial_presentation_delay_minus_one` -/
def AV1CodecConfigurationRecord.initial_presentation_delay_minus_one : Name Nat := ⟨"initial_presentation_delay_minus_one"⟩

/-- `configOBUs` -/
def AV1CodecConfigurationRecord.configOBUs : Name ByteArray := ⟨"configOBUs"⟩

/-- forwardkeyframesamplegroupentry-syntax -/
def AV1ForwardKeyFrameSampleGroupEntry : Class where
  name := "AV1ForwardKeyFrameSampleGroupEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "av1f"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "fwd_distance" }]

/-- `fwd_distance` -/
def AV1ForwardKeyFrameSampleGroupEntry.fwd_distance : Name Nat := ⟨"fwd_distance"⟩

/-- multiframesamplegroupentry-syntax -/
def AV1MultiFrameSampleGroupEntry : Class where
  name := "AV1MultiFrameSampleGroupEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "av1m"))]⟩
  body := []

/-- switchframesamplegroupentry-syntax -/
def AV1SwitchFrameSampleGroupEntry : Class where
  name := "AV1SwitchFrameSampleGroupEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "av1s"))]⟩
  body := []

/-- metadatasamplegroupentry-syntax -/
def AV1MetadataSampleGroupEntry : Class where
  name := "AV1MetadataSampleGroupEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "av1M"))]⟩
  body := []

/-- All classes of the text. -/
def classes : List Class := [
  AV1SampleEntry, AV1CodecConfigurationBox, AV1CodecConfigurationRecord, AV1ForwardKeyFrameSampleGroupEntry, AV1MultiFrameSampleGroupEntry,
  AV1SwitchFrameSampleGroupEntry, AV1MetadataSampleGroupEntry]

/-- The functions that they call. -/
def functions : List (String × (List Int → Option Int)) := []

end Mp4.Gen.Av1Isobmff
