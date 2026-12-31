import Raster.Sdl

/-!
# ISO/IEC 14496-12, the ISO base media file format

The classes of its boxes, by the section in which each stands. A program writes this from the text.
-/

namespace Mp4.Gen.Iso14496_12

open Raster.Sdl

/-- 4.2.2 -/
def BoxHeader : Class where
  name := "BoxHeader"
  parameters := ["boxtype", "extended_type"]
  body := [
    .field { kind := (.unsigned (.number 32)), name := "size" },
    .field { kind := (.unsigned (.number 32)), name := "type", value := some (.name "boxtype") },
    .if_ (.two .equal (.name "size") (.number 1)) [
      .field { kind := (.unsigned (.number 64)), name := "largesize" }] [
      .if_ (.two .equal (.name "size") (.number 0)) [] []],
    .if_ (.two .equal (.name "boxtype") (.code "uuid")) [
      .field { kind := (.unsigned (.number 8)), name := "usertype", size := some (some (.number 16)), value := some (.name "extended_type") }] []]

/-- `size` -/
def BoxHeader.size : Name Nat := ⟨"size"⟩

/-- `type` -/
def BoxHeader.type : Name Nat := ⟨"type"⟩

/-- `largesize` -/
def BoxHeader.largesize : Name Nat := ⟨"largesize"⟩

/-- `usertype` -/
def BoxHeader.usertype : Name ByteArray := ⟨"usertype"⟩

/-- 4.2.2 -/
def Box : Class where
  name := "Box"
  parameters := ["boxtype", "extended_type"]
  body := [
    .field { kind := (.class_ ⟨"BoxHeader", [(none, (.name "boxtype")), (none, (.name "extended_type"))]⟩), name := "BoxHeader" }]

/-- `BoxHeader` -/
def Box.BoxHeader : Name Value := ⟨"BoxHeader"⟩

/-- 4.2.2 -/
def FullBoxHeader : Class where
  name := "FullBoxHeader"
  parameters := ["v", "f"]
  body := [
    .field { kind := (.unsigned (.number 8)), name := "version", value := some (.name "v") },
    .field { kind := (.unsigned (.number 24)), name := "flags", value := some (.name "f") }]

/-- `version` -/
def FullBoxHeader.version : Name Nat := ⟨"version"⟩

/-- `flags` -/
def FullBoxHeader.flags : Name Nat := ⟨"flags"⟩

/-- 4.2.2 -/
def FullBox : Class where
  name := "FullBox"
  parameters := ["boxtype", "v", "f", "extended_type"]
  parent := some ⟨"Box", [(none, (.name "boxtype")), (none, (.name "extended_type"))]⟩
  body := [
    .field { kind := (.class_ ⟨"FullBoxHeader", [(none, (.name "v")), (none, (.name "f"))]⟩), name := "FullBoxHeader" }]

/-- `FullBoxHeader` -/
def FullBox.FullBoxHeader : Name Value := ⟨"FullBoxHeader"⟩

/-- 5.2.2 -/
def GeneralTypeBox : Class where
  name := "GeneralTypeBox"
  parameters := ["code"]
  parent := some ⟨"Box", [(none, (.name "code"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "major_brand" },
    .field { kind := (.unsigned (.number 32)), name := "minor_version" },
    .field { kind := (.unsigned (.number 32)), name := "compatible_brands", size := some none }]

/-- `major_brand` -/
def GeneralTypeBox.major_brand : Name Nat := ⟨"major_brand"⟩

/-- `minor_version` -/
def GeneralTypeBox.minor_version : Name Nat := ⟨"minor_version"⟩

/-- `compatible_brands` -/
def GeneralTypeBox.compatible_brands : Name (List Value) := ⟨"compatible_brands"⟩

/-- 5.2.2 -/
def FileTypeBox : Class where
  name := "FileTypeBox"
  parent := some ⟨"GeneralTypeBox", [(none, (.code "ftyp"))]⟩
  body := []

/-- 5.3.2 -/
def TypeCombinationBox : Class where
  name := "TypeCombinationBox"
  parent := some ⟨"Box", [(none, (.code "tyco"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "compatible_brands", size := some none }]

/-- `compatible_brands` -/
def TypeCombinationBox.compatible_brands : Name (List Value) := ⟨"compatible_brands"⟩

/-- 5.3.2 -/
def ExtendedTypeBox : Class where
  name := "ExtendedTypeBox"
  parent := some ⟨"Box", [(none, (.code "etyp"))]⟩
  body := [
    .field { kind := (.class_ ⟨"TypeCombinationBox", []⟩), name := "compatible_combinations", size := some none }]

/-- `compatible_combinations` -/
def ExtendedTypeBox.compatible_combinations : Name (List Value) := ⟨"compatible_combinations"⟩

/-- 8.1.1.2 -/
def MediaDataBox : Class where
  name := "MediaDataBox"
  parent := some ⟨"Box", [(none, (.code "mdat"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `data` -/
def MediaDataBox.data : Name ByteArray := ⟨"data"⟩

/-- 8.1.2.2 -/
def FreeSpaceBox : Class where
  name := "FreeSpaceBox"
  parent := some ⟨"Box", [(none, (.name "free_type"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `data` -/
def FreeSpaceBox.data : Name ByteArray := ⟨"data"⟩

/-- 8.1.3.2 -/
def ProgressiveDownloadInfoBox : Class where
  name := "ProgressiveDownloadInfoBox"
  parent := some ⟨"FullBox", [(none, (.code "pdin")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .for_ "i" (some (.number 0)) none (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "rate" },
      .field { kind := (.unsigned (.number 32)), name := "initial_delay" }]]

/-- `i` -/
def ProgressiveDownloadInfoBox.i : Name (List Fields) := ⟨"i"⟩

/-- `rate` -/
def ProgressiveDownloadInfoBox.rate : Name Nat := ⟨"rate"⟩

/-- `initial_delay` -/
def ProgressiveDownloadInfoBox.initial_delay : Name Nat := ⟨"initial_delay"⟩

/-- 8.1.4.2 -/
def IdentifiedMediaDataBox : Class where
  name := "IdentifiedMediaDataBox"
  parent := some ⟨"Box", [(none, (.code "imda"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "imda_identifier" },
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `imda_identifier` -/
def IdentifiedMediaDataBox.imda_identifier : Name Nat := ⟨"imda_identifier"⟩

/-- `data` -/
def IdentifiedMediaDataBox.data : Name ByteArray := ⟨"data"⟩

/-- 8.2.1.2 -/
def MovieBox : Class where
  name := "MovieBox"
  parent := some ⟨"Box", [(none, (.code "moov"))]⟩
  body := []

/-- 8.2.2.2 -/
def MovieHeaderBox : Class where
  name := "MovieHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "mvhd")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 64)), name := "creation_time" },
      .field { kind := (.unsigned (.number 64)), name := "modification_time" },
      .field { kind := (.unsigned (.number 32)), name := "timescale" },
      .field { kind := (.unsigned (.number 64)), name := "duration" }] [
      .field { kind := (.unsigned (.number 32)), name := "creation_time" },
      .field { kind := (.unsigned (.number 32)), name := "modification_time" },
      .field { kind := (.unsigned (.number 32)), name := "timescale" },
      .field { kind := (.unsigned (.number 32)), name := "duration" }],
    .field { kind := (.signed (.number 32)), name := "rate" },
    .field { kind := (.signed (.number 16)), name := "volume" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.unsigned (.number 32)), name := "reserved", size := some (some (.number 2)) },
    .field { kind := (.signed (.number 32)), name := "matrix", size := some (some (.number 9)) },
    .field { kind := (.unsigned (.number 32)), name := "pre_defined", size := some (some (.number 6)) },
    .field { kind := (.unsigned (.number 32)), name := "next_track_ID" }]

/-- `creation_time` -/
def MovieHeaderBox.creation_time : Name Nat := ⟨"creation_time"⟩

/-- `modification_time` -/
def MovieHeaderBox.modification_time : Name Nat := ⟨"modification_time"⟩

/-- `timescale` -/
def MovieHeaderBox.timescale : Name Nat := ⟨"timescale"⟩

/-- `duration` -/
def MovieHeaderBox.duration : Name Nat := ⟨"duration"⟩

/-- `rate` -/
def MovieHeaderBox.rate : Name Int := ⟨"rate"⟩

/-- `volume` -/
def MovieHeaderBox.volume : Name Int := ⟨"volume"⟩

/-- `reserved` -/
def MovieHeaderBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `matrix` -/
def MovieHeaderBox.matrix : Name (List Value) := ⟨"matrix"⟩

/-- `pre_defined` -/
def MovieHeaderBox.pre_defined : Name (List Value) := ⟨"pre_defined"⟩

/-- `next_track_ID` -/
def MovieHeaderBox.next_track_ID : Name Nat := ⟨"next_track_ID"⟩

/-- 8.3.1.2 -/
def TrackBox : Class where
  name := "TrackBox"
  parent := some ⟨"Box", [(none, (.code "trak"))]⟩
  body := []

/-- 8.3.2.2 -/
def TrackHeaderBox : Class where
  name := "TrackHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "tkhd")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 64)), name := "creation_time" },
      .field { kind := (.unsigned (.number 64)), name := "modification_time" },
      .field { kind := (.unsigned (.number 32)), name := "track_ID" },
      .field { kind := (.unsigned (.number 32)), name := "reserved" },
      .field { kind := (.unsigned (.number 64)), name := "duration" }] [
      .field { kind := (.unsigned (.number 32)), name := "creation_time" },
      .field { kind := (.unsigned (.number 32)), name := "modification_time" },
      .field { kind := (.unsigned (.number 32)), name := "track_ID" },
      .field { kind := (.unsigned (.number 32)), name := "reserved" },
      .field { kind := (.unsigned (.number 32)), name := "duration" }],
    .field { kind := (.unsigned (.number 32)), name := "reserved", size := some (some (.number 2)) },
    .field { kind := (.signed (.number 16)), name := "layer" },
    .field { kind := (.signed (.number 16)), name := "alternate_group" },
    .field { kind := (.signed (.number 16)), name := "volume" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.signed (.number 32)), name := "matrix", size := some (some (.number 9)) },
    .field { kind := (.unsigned (.number 32)), name := "width" },
    .field { kind := (.unsigned (.number 32)), name := "height" }]

/-- `creation_time` -/
def TrackHeaderBox.creation_time : Name Nat := ⟨"creation_time"⟩

/-- `modification_time` -/
def TrackHeaderBox.modification_time : Name Nat := ⟨"modification_time"⟩

/-- `track_ID` -/
def TrackHeaderBox.track_ID : Name Nat := ⟨"track_ID"⟩

/-- `reserved` -/
def TrackHeaderBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `duration` -/
def TrackHeaderBox.duration : Name Nat := ⟨"duration"⟩

/-- `layer` -/
def TrackHeaderBox.layer : Name Int := ⟨"layer"⟩

/-- `alternate_group` -/
def TrackHeaderBox.alternate_group : Name Int := ⟨"alternate_group"⟩

/-- `volume` -/
def TrackHeaderBox.volume : Name Int := ⟨"volume"⟩

/-- `matrix` -/
def TrackHeaderBox.matrix : Name (List Value) := ⟨"matrix"⟩

/-- `width` -/
def TrackHeaderBox.width : Name Nat := ⟨"width"⟩

/-- `height` -/
def TrackHeaderBox.height : Name Nat := ⟨"height"⟩

/-- 8.3.3.2 -/
def TrackReferenceBox : Class where
  name := "TrackReferenceBox"
  parent := some ⟨"Box", [(none, (.code "tref"))]⟩
  body := [
    .field { kind := (.class_ ⟨"TrackReferenceTypeBox", []⟩), name := "TrackReferenceTypeBox", size := some none }]

/-- `TrackReferenceTypeBox` -/
def TrackReferenceBox.TrackReferenceTypeBox : Name (List Value) := ⟨"TrackReferenceTypeBox"⟩

/-- 8.3.3.2 -/
def TrackReferenceTypeBox : Class where
  name := "TrackReferenceTypeBox"
  parameters := ["reference_type"]
  parent := some ⟨"Box", [(none, (.name "reference_type"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "track_IDs", size := some none }]

/-- `track_IDs` -/
def TrackReferenceTypeBox.track_IDs : Name (List Value) := ⟨"track_IDs"⟩

/-- 8.3.4.2 -/
def TrackGroupBox : Class where
  name := "TrackGroupBox"
  parent := some ⟨"Box", [(none, (.code "trgr"))]⟩
  body := [
    .field { kind := (.class_ ⟨"Box", []⟩), name := "boxes", size := some none }]

/-- `boxes` -/
def TrackGroupBox.boxes : Name (List Value) := ⟨"boxes"⟩

/-- 8.3.4.2 -/
def TrackGroupTypeBox : Class where
  name := "TrackGroupTypeBox"
  parameters := ["track_group_type"]
  parent := some ⟨"FullBox", [(none, (.name "track_group_type")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "track_group_id" }]

/-- `track_group_id` -/
def TrackGroupTypeBox.track_group_id : Name Nat := ⟨"track_group_id"⟩

/-- 8.3.4.4.2.2 -/
def StereoVideoGroupBox : Class where
  name := "StereoVideoGroupBox"
  parent := some ⟨"TrackGroupTypeBox", [(none, (.code "ster"))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "left_view_flag" },
    .field { kind := (.unsigned (.number 31)), name := "reserved" }]

/-- `left_view_flag` -/
def StereoVideoGroupBox.left_view_flag : Name Nat := ⟨"left_view_flag"⟩

/-- `reserved` -/
def StereoVideoGroupBox.reserved : Name Nat := ⟨"reserved"⟩

/-- 8.3.5.2 -/
def TrackTypeBox : Class where
  name := "TrackTypeBox"
  parent := some ⟨"GeneralTypeBox", [(none, (.code "ttyp"))]⟩
  body := []

/-- 8.4.1.2 -/
def MediaBox : Class where
  name := "MediaBox"
  parent := some ⟨"Box", [(none, (.code "mdia"))]⟩
  body := []

/-- 8.4.2.2 -/
def MediaHeaderBox : Class where
  name := "MediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "mdhd")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 64)), name := "creation_time" },
      .field { kind := (.unsigned (.number 64)), name := "modification_time" },
      .field { kind := (.unsigned (.number 32)), name := "timescale" },
      .field { kind := (.unsigned (.number 64)), name := "duration" }] [
      .field { kind := (.unsigned (.number 32)), name := "creation_time" },
      .field { kind := (.unsigned (.number 32)), name := "modification_time" },
      .field { kind := (.unsigned (.number 32)), name := "timescale" },
      .field { kind := (.unsigned (.number 32)), name := "duration" }],
    .field { kind := (.unsigned (.number 1)), name := "reserved" },
    .field { kind := (.unsigned (.number 5)), name := "language", size := some (some (.number 3)) },
    .field { kind := (.unsigned (.number 16)), name := "pre_defined" }]

/-- `creation_time` -/
def MediaHeaderBox.creation_time : Name Nat := ⟨"creation_time"⟩

/-- `modification_time` -/
def MediaHeaderBox.modification_time : Name Nat := ⟨"modification_time"⟩

/-- `timescale` -/
def MediaHeaderBox.timescale : Name Nat := ⟨"timescale"⟩

/-- `duration` -/
def MediaHeaderBox.duration : Name Nat := ⟨"duration"⟩

/-- `reserved` -/
def MediaHeaderBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `language` -/
def MediaHeaderBox.language : Name (List Value) := ⟨"language"⟩

/-- `pre_defined` -/
def MediaHeaderBox.pre_defined : Name Nat := ⟨"pre_defined"⟩

/-- 8.4.3.2 -/
def HandlerBox : Class where
  name := "HandlerBox"
  parent := some ⟨"FullBox", [(none, (.code "hdlr")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "pre_defined" },
    .field { kind := (.unsigned (.number 32)), name := "handler_type" },
    .field { kind := (.unsigned (.number 32)), name := "reserved", size := some (some (.number 3)) },
    .field { kind := (.text "utf8string"), name := "name" }]

/-- `pre_defined` -/
def HandlerBox.pre_defined : Name Nat := ⟨"pre_defined"⟩

/-- `handler_type` -/
def HandlerBox.handler_type : Name Nat := ⟨"handler_type"⟩

/-- `reserved` -/
def HandlerBox.reserved : Name (List Value) := ⟨"reserved"⟩

/-- `name` -/
def HandlerBox.name : Name ByteArray := ⟨"name"⟩

/-- 8.4.4.2 -/
def MediaInformationBox : Class where
  name := "MediaInformationBox"
  parent := some ⟨"Box", [(none, (.code "minf"))]⟩
  body := []

/-- 8.4.5.2.2 -/
def NullMediaHeaderBox : Class where
  name := "NullMediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "nmhd")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := []

/-- 8.4.6.2 -/
def ExtendedLanguageBox : Class where
  name := "ExtendedLanguageBox"
  parent := some ⟨"FullBox", [(none, (.code "elng")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "extended_language" }]

/-- `extended_language` -/
def ExtendedLanguageBox.extended_language : Name ByteArray := ⟨"extended_language"⟩

/-- 8.5.1.2 -/
def SampleTableBox : Class where
  name := "SampleTableBox"
  parent := some ⟨"Box", [(none, (.code "stbl"))]⟩
  body := []

/-- 8.5.2.2 -/
def SampleEntry : Class where
  name := "SampleEntry"
  parameters := ["format"]
  parent := some ⟨"Box", [(none, (.name "format"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "reserved", size := some (some (.number 6)) },
    .field { kind := (.unsigned (.number 16)), name := "data_reference_index" }]

/-- `reserved` -/
def SampleEntry.reserved : Name ByteArray := ⟨"reserved"⟩

/-- `data_reference_index` -/
def SampleEntry.data_reference_index : Name Nat := ⟨"data_reference_index"⟩

/-- 8.5.2.2 -/
def BitRateBox : Class where
  name := "BitRateBox"
  parent := some ⟨"Box", [(none, (.code "btrt"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "bufferSizeDB" },
    .field { kind := (.unsigned (.number 32)), name := "maxBitrate" },
    .field { kind := (.unsigned (.number 32)), name := "avgBitrate" }]

/-- `bufferSizeDB` -/
def BitRateBox.bufferSizeDB : Name Nat := ⟨"bufferSizeDB"⟩

/-- `maxBitrate` -/
def BitRateBox.maxBitrate : Name Nat := ⟨"maxBitrate"⟩

/-- `avgBitrate` -/
def BitRateBox.avgBitrate : Name Nat := ⟨"avgBitrate"⟩

/-- 8.5.2.2 -/
def SampleDescriptionBox : Class where
  name := "SampleDescriptionBox"
  parent := some ⟨"FullBox", [(none, (.code "stsd")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .set "i" (.number 0),
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.class_ ⟨"SampleEntry", []⟩), name := "SampleEntry" }]]

/-- `entry_count` -/
def SampleDescriptionBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SampleDescriptionBox.i : Name (List Fields) := ⟨"i"⟩

/-- `SampleEntry` -/
def SampleDescriptionBox.SampleEntry : Name Value := ⟨"SampleEntry"⟩

/-- 8.5.3.2 -/
def DegradationPriorityBox : Class where
  name := "DegradationPriorityBox"
  parent := some ⟨"FullBox", [(none, (.code "stdp")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .set "i" (.number 0),
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "sample_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "priority" }]]

/-- `i` -/
def DegradationPriorityBox.i : Name (List Fields) := ⟨"i"⟩

/-- `priority` -/
def DegradationPriorityBox.priority : Name Nat := ⟨"priority"⟩

/-- 8.6.1.2.2 -/
def TimeToSampleBox : Class where
  name := "TimeToSampleBox"
  parent := some ⟨"FullBox", [(none, (.code "stts")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .set "i" (.number 0),
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "sample_count" },
      .field { kind := (.unsigned (.number 32)), name := "sample_delta" }]]

/-- `entry_count` -/
def TimeToSampleBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def TimeToSampleBox.i : Name (List Fields) := ⟨"i"⟩

/-- `sample_count` -/
def TimeToSampleBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `sample_delta` -/
def TimeToSampleBox.sample_delta : Name Nat := ⟨"sample_delta"⟩

/-- 8.6.1.3.2 -/
def CompositionOffsetBox : Class where
  name := "CompositionOffsetBox"
  parent := some ⟨"FullBox", [(none, (.code "ctts")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .set "i" (.number 0),
    .if_ (.two .equal (.name "version") (.number 0)) [
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "sample_count" },
        .field { kind := (.unsigned (.number 32)), name := "sample_offset" }]] [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
          .field { kind := (.unsigned (.number 32)), name := "sample_count" },
          .field { kind := (.signed (.number 32)), name := "sample_offset" }]] []]]

/-- `entry_count` -/
def CompositionOffsetBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def CompositionOffsetBox.i : Name (List Fields) := ⟨"i"⟩

/-- `sample_count` -/
def CompositionOffsetBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `sample_offset` -/
def CompositionOffsetBox.sample_offset : Name Nat := ⟨"sample_offset"⟩

/-- 8.6.1.4.2 -/
def CompositionToDecodeBox : Class where
  name := "CompositionToDecodeBox"
  parent := some ⟨"FullBox", [(none, (.code "cslg")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.signed (.number 32)), name := "compositionToDTSShift" },
      .field { kind := (.signed (.number 32)), name := "leastDecodeToDisplayDelta" },
      .field { kind := (.signed (.number 32)), name := "greatestDecodeToDisplayDelta" },
      .field { kind := (.signed (.number 32)), name := "compositionStartTime" },
      .field { kind := (.signed (.number 32)), name := "compositionEndTime" }] [
      .field { kind := (.signed (.number 64)), name := "compositionToDTSShift" },
      .field { kind := (.signed (.number 64)), name := "leastDecodeToDisplayDelta" },
      .field { kind := (.signed (.number 64)), name := "greatestDecodeToDisplayDelta" },
      .field { kind := (.signed (.number 64)), name := "compositionStartTime" },
      .field { kind := (.signed (.number 64)), name := "compositionEndTime" }]]

/-- `compositionToDTSShift` -/
def CompositionToDecodeBox.compositionToDTSShift : Name Int := ⟨"compositionToDTSShift"⟩

/-- `leastDecodeToDisplayDelta` -/
def CompositionToDecodeBox.leastDecodeToDisplayDelta : Name Int := ⟨"leastDecodeToDisplayDelta"⟩

/-- `greatestDecodeToDisplayDelta` -/
def CompositionToDecodeBox.greatestDecodeToDisplayDelta : Name Int := ⟨"greatestDecodeToDisplayDelta"⟩

/-- `compositionStartTime` -/
def CompositionToDecodeBox.compositionStartTime : Name Int := ⟨"compositionStartTime"⟩

/-- `compositionEndTime` -/
def CompositionToDecodeBox.compositionEndTime : Name Int := ⟨"compositionEndTime"⟩

/-- 8.6.2.2 -/
def SyncSampleBox : Class where
  name := "SyncSampleBox"
  parent := some ⟨"FullBox", [(none, (.code "stss")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .set "i" (.number 0),
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "sample_number" }]]

/-- `entry_count` -/
def SyncSampleBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SyncSampleBox.i : Name (List Fields) := ⟨"i"⟩

/-- `sample_number` -/
def SyncSampleBox.sample_number : Name Nat := ⟨"sample_number"⟩

/-- 8.6.3.2.2 -/
def ShadowSyncSampleBox : Class where
  name := "ShadowSyncSampleBox"
  parent := some ⟨"FullBox", [(none, (.code "stsh")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .set "i" (.number 0),
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "shadowed_sample_number" },
      .field { kind := (.unsigned (.number 32)), name := "sync_sample_number" }]]

/-- `entry_count` -/
def ShadowSyncSampleBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def ShadowSyncSampleBox.i : Name (List Fields) := ⟨"i"⟩

/-- `shadowed_sample_number` -/
def ShadowSyncSampleBox.shadowed_sample_number : Name Nat := ⟨"shadowed_sample_number"⟩

/-- `sync_sample_number` -/
def ShadowSyncSampleBox.sync_sample_number : Name Nat := ⟨"sync_sample_number"⟩

/-- 8.6.4.2 -/
def SampleDependencyTypeBox : Class where
  name := "SampleDependencyTypeBox"
  parent := some ⟨"FullBox", [(none, (.code "sdtp")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "sample_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 2)), name := "is_leading" },
      .field { kind := (.unsigned (.number 2)), name := "sample_depends_on" },
      .field { kind := (.unsigned (.number 2)), name := "sample_is_depended_on" },
      .field { kind := (.unsigned (.number 2)), name := "sample_has_redundancy" }]]

/-- `i` -/
def SampleDependencyTypeBox.i : Name (List Fields) := ⟨"i"⟩

/-- `is_leading` -/
def SampleDependencyTypeBox.is_leading : Name Nat := ⟨"is_leading"⟩

/-- `sample_depends_on` -/
def SampleDependencyTypeBox.sample_depends_on : Name Nat := ⟨"sample_depends_on"⟩

/-- `sample_is_depended_on` -/
def SampleDependencyTypeBox.sample_is_depended_on : Name Nat := ⟨"sample_is_depended_on"⟩

/-- `sample_has_redundancy` -/
def SampleDependencyTypeBox.sample_has_redundancy : Name Nat := ⟨"sample_has_redundancy"⟩

/-- 8.6.5.2 -/
def EditBox : Class where
  name := "EditBox"
  parent := some ⟨"Box", [(none, (.code "edts"))]⟩
  body := []

/-- 8.6.6.2 -/
def EditListBox : Class where
  name := "EditListBox"
  parent := some ⟨"FullBox", [(none, (.code "elst")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .field { kind := (.unsigned (.number 64)), name := "edit_duration" },
        .field { kind := (.signed (.number 64)), name := "media_time" }] [
        .field { kind := (.unsigned (.number 32)), name := "edit_duration" },
        .field { kind := (.signed (.number 32)), name := "media_time" }],
      .field { kind := (.signed (.number 16)), name := "media_rate_integer" },
      .field { kind := (.signed (.number 16)), name := "media_rate_fraction" }]]

/-- `entry_count` -/
def EditListBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def EditListBox.i : Name (List Fields) := ⟨"i"⟩

/-- `edit_duration` -/
def EditListBox.edit_duration : Name Nat := ⟨"edit_duration"⟩

/-- `media_time` -/
def EditListBox.media_time : Name Int := ⟨"media_time"⟩

/-- `media_rate_integer` -/
def EditListBox.media_rate_integer : Name Int := ⟨"media_rate_integer"⟩

/-- `media_rate_fraction` -/
def EditListBox.media_rate_fraction : Name Int := ⟨"media_rate_fraction"⟩

/-- 8.7.1.2 -/
def DataInformationBox : Class where
  name := "DataInformationBox"
  parent := some ⟨"Box", [(none, (.code "dinf"))]⟩
  body := []

/-- 8.7.2.2 -/
def DataEntryBaseBox : Class where
  name := "DataEntryBaseBox"
  parameters := ["entry_type", "flags"]
  parent := some ⟨"FullBox", [(none, (.name "entry_type")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := []

/-- 8.7.2.2 -/
def DataEntryUrlBox : Class where
  name := "DataEntryUrlBox"
  parameters := ["flags"]
  parent := some ⟨"DataEntryBaseBox", [(none, (.code "url ")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "location" }]

/-- `location` -/
def DataEntryUrlBox.location : Name ByteArray := ⟨"location"⟩

/-- 8.7.2.2 -/
def DataEntryUrnBox : Class where
  name := "DataEntryUrnBox"
  parameters := ["flags"]
  parent := some ⟨"DataEntryBaseBox", [(none, (.code "urn ")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "name" },
    .field { kind := (.text "utf8string"), name := "location" }]

/-- `name` -/
def DataEntryUrnBox.name : Name ByteArray := ⟨"name"⟩

/-- `location` -/
def DataEntryUrnBox.location : Name ByteArray := ⟨"location"⟩

/-- 8.7.2.2 -/
def DataEntryImdaBox : Class where
  name := "DataEntryImdaBox"
  parameters := ["flags"]
  parent := some ⟨"DataEntryBaseBox", [(none, (.code "imdt")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "imda_ref_identifier" }]

/-- `imda_ref_identifier` -/
def DataEntryImdaBox.imda_ref_identifier : Name Nat := ⟨"imda_ref_identifier"⟩

/-- 8.7.2.2 -/
def DataEntrySeqNumImdaBox : Class where
  name := "DataEntrySeqNumImdaBox"
  parameters := ["flags"]
  parent := some ⟨"DataEntryBaseBox", [(none, (.code "snim")), (none, (.name "flags"))]⟩
  body := []

/-- 8.7.2.2 -/
def DataReferenceBox : Class where
  name := "DataReferenceBox"
  parent := some ⟨"FullBox", [(none, (.code "dref")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.class_ ⟨"DataEntryBaseBox", [(none, (.name "entry_type")), (none, (.name "entry_flags"))]⟩), name := "data_entry" }]]

/-- `entry_count` -/
def DataReferenceBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def DataReferenceBox.i : Name (List Fields) := ⟨"i"⟩

/-- `data_entry` -/
def DataReferenceBox.data_entry : Name Value := ⟨"data_entry"⟩

/-- 8.7.3.2.1 -/
def SampleSizeBox : Class where
  name := "SampleSizeBox"
  parent := some ⟨"FullBox", [(none, (.code "stsz")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sample_size" },
    .field { kind := (.unsigned (.number 32)), name := "sample_count" },
    .if_ (.two .equal (.name "sample_size") (.number 0)) [
      .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "sample_count"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "entry_size" }]] []]

/-- `sample_size` -/
def SampleSizeBox.sample_size : Name Nat := ⟨"sample_size"⟩

/-- `sample_count` -/
def SampleSizeBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `i` -/
def SampleSizeBox.i : Name (List Fields) := ⟨"i"⟩

/-- `entry_size` -/
def SampleSizeBox.entry_size : Name Nat := ⟨"entry_size"⟩

/-- 8.7.3.3.1 -/
def CompactSampleSizeBox : Class where
  name := "CompactSampleSizeBox"
  parent := some ⟨"FullBox", [(none, (.code "stz2")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 24)), name := "reserved" },
    .field { kind := (.unsigned (.number 8)), name := "field_size" },
    .field { kind := (.unsigned (.number 32)), name := "sample_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "sample_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.name "field_size")), name := "entry_size" }]]

/-- `reserved` -/
def CompactSampleSizeBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `field_size` -/
def CompactSampleSizeBox.field_size : Name Nat := ⟨"field_size"⟩

/-- `sample_count` -/
def CompactSampleSizeBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `i` -/
def CompactSampleSizeBox.i : Name (List Fields) := ⟨"i"⟩

/-- `entry_size` -/
def CompactSampleSizeBox.entry_size : Name Nat := ⟨"entry_size"⟩

/-- 8.7.4.2 -/
def SampleToChunkBox : Class where
  name := "SampleToChunkBox"
  parent := some ⟨"FullBox", [(none, (.code "stsc")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "first_chunk" },
      .field { kind := (.unsigned (.number 32)), name := "samples_per_chunk" },
      .field { kind := (.unsigned (.number 32)), name := "sample_description_index" }]]

/-- `entry_count` -/
def SampleToChunkBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SampleToChunkBox.i : Name (List Fields) := ⟨"i"⟩

/-- `first_chunk` -/
def SampleToChunkBox.first_chunk : Name Nat := ⟨"first_chunk"⟩

/-- `samples_per_chunk` -/
def SampleToChunkBox.samples_per_chunk : Name Nat := ⟨"samples_per_chunk"⟩

/-- `sample_description_index` -/
def SampleToChunkBox.sample_description_index : Name Nat := ⟨"sample_description_index"⟩

/-- 8.7.5.2 -/
def ChunkOffsetBox : Class where
  name := "ChunkOffsetBox"
  parent := some ⟨"FullBox", [(none, (.code "stco")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "chunk_offset" }]]

/-- `entry_count` -/
def ChunkOffsetBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def ChunkOffsetBox.i : Name (List Fields) := ⟨"i"⟩

/-- `chunk_offset` -/
def ChunkOffsetBox.chunk_offset : Name Nat := ⟨"chunk_offset"⟩

/-- 8.7.5.2 -/
def ChunkLargeOffsetBox : Class where
  name := "ChunkLargeOffsetBox"
  parent := some ⟨"FullBox", [(none, (.code "co64")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 64)), name := "chunk_offset" }]]

/-- `entry_count` -/
def ChunkLargeOffsetBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def ChunkLargeOffsetBox.i : Name (List Fields) := ⟨"i"⟩

/-- `chunk_offset` -/
def ChunkLargeOffsetBox.chunk_offset : Name Nat := ⟨"chunk_offset"⟩

/-- 8.7.6.2 -/
def PaddingBitsBox : Class where
  name := "PaddingBitsBox"
  parent := some ⟨"FullBox", [(none, (.code "padb")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sample_count" },
    .set "i" (.number 0),
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.call "floor" [(.two .over (.two .plus (.name "sample_count") (.number 1)) (.number 2))]))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 1)), name := "reserved" },
      .field { kind := (.unsigned (.number 3)), name := "pad1" },
      .field { kind := (.unsigned (.number 1)), name := "reserved" },
      .field { kind := (.unsigned (.number 3)), name := "pad2" }]]

/-- `sample_count` -/
def PaddingBitsBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `i` -/
def PaddingBitsBox.i : Name (List Fields) := ⟨"i"⟩

/-- `reserved` -/
def PaddingBitsBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `pad1` -/
def PaddingBitsBox.pad1 : Name Nat := ⟨"pad1"⟩

/-- `pad2` -/
def PaddingBitsBox.pad2 : Name Nat := ⟨"pad2"⟩

/-- 8.7.7.2 -/
def SubSampleInformationBox : Class where
  name := "SubSampleInformationBox"
  parent := some ⟨"FullBox", [(none, (.code "subs")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .set "reference_length" (.number 0),
    .if_ (.two .equal (.name "version") (.number 2)) [
      .field { kind := (.unsigned (.number 1)), name := "is_size_16_bits" },
      .field { kind := (.unsigned (.number 1)), name := "is_short_ref" },
      .if_ (.name "is_short_ref") [
        .set "reference_length" (.number 7)] [
        .set "reference_length" (.number 15)],
      .field { kind := (.unsigned (.number 6)), name := "reserved" }] [],
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "sample_delta" },
      .field { kind := (.unsigned (.number 16)), name := "subsample_count" },
      .if_ (.two .more (.name "subsample_count") (.number 0)) [
        .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "subsample_count"))) (some (.two .plus (.name "j") (.number 1))) [
          .if_ (.two .equal (.name "version") (.number 2)) [
            .if_ (.name "is_size_16_bits") [
              .field { kind := (.unsigned (.number 16)), name := "subsample_size" }] [
              .field { kind := (.unsigned (.number 32)), name := "subsample_size" }],
            .field { kind := (.unsigned (.number 1)), name := "has_reference" },
            .if_ (.name "has_reference") [
              .field { kind := (.unsigned (.name "reference_length")), name := "reference_idx" }] [
              .field { kind := (.unsigned (.number 1)), name := "discardable" },
              .field { kind := (.unsigned (.number 1)), name := "has_subsample_priority" },
              .field { kind := (.unsigned (.number 1)), name := "is_csp_present" },
              .field { kind := (.unsigned (.number 2)), name := "csp_length_minus_1" },
              .field { kind := (.unsigned (.number 2)), name := "reserved" },
              .if_ (.name "has_subsample_priority") [
                .field { kind := (.unsigned (.number 8)), name := "subsample_priority" }] [],
              .if_ (.name "is_csp_present") [
                .field { kind := (.unsigned (.two .times (.number 8) (.two .plus (.name "csp_length_minus_1") (.number 1)))), name := "codec_specific_parameters" }] []]] [
            .if_ (.two .equal (.name "version") (.number 1)) [
              .field { kind := (.unsigned (.number 32)), name := "subsample_size" }] [
              .field { kind := (.unsigned (.number 16)), name := "subsample_size" }],
            .field { kind := (.unsigned (.number 8)), name := "subsample_priority" },
            .field { kind := (.unsigned (.number 8)), name := "discardable" },
            .field { kind := (.unsigned (.number 32)), name := "codec_specific_parameters" }]]] []]]

/-- `entry_count` -/
def SubSampleInformationBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `is_size_16_bits` -/
def SubSampleInformationBox.is_size_16_bits : Name Nat := ⟨"is_size_16_bits"⟩

/-- `is_short_ref` -/
def SubSampleInformationBox.is_short_ref : Name Nat := ⟨"is_short_ref"⟩

/-- `reserved` -/
def SubSampleInformationBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `i` -/
def SubSampleInformationBox.i : Name (List Fields) := ⟨"i"⟩

/-- `sample_delta` -/
def SubSampleInformationBox.sample_delta : Name Nat := ⟨"sample_delta"⟩

/-- `subsample_count` -/
def SubSampleInformationBox.subsample_count : Name Nat := ⟨"subsample_count"⟩

/-- `j` -/
def SubSampleInformationBox.j : Name (List Fields) := ⟨"j"⟩

/-- `subsample_size` -/
def SubSampleInformationBox.subsample_size : Name Nat := ⟨"subsample_size"⟩

/-- `has_reference` -/
def SubSampleInformationBox.has_reference : Name Nat := ⟨"has_reference"⟩

/-- `reference_idx` -/
def SubSampleInformationBox.reference_idx : Name Nat := ⟨"reference_idx"⟩

/-- `discardable` -/
def SubSampleInformationBox.discardable : Name Nat := ⟨"discardable"⟩

/-- `has_subsample_priority` -/
def SubSampleInformationBox.has_subsample_priority : Name Nat := ⟨"has_subsample_priority"⟩

/-- `is_csp_present` -/
def SubSampleInformationBox.is_csp_present : Name Nat := ⟨"is_csp_present"⟩

/-- `csp_length_minus_1` -/
def SubSampleInformationBox.csp_length_minus_1 : Name Nat := ⟨"csp_length_minus_1"⟩

/-- `subsample_priority` -/
def SubSampleInformationBox.subsample_priority : Name Nat := ⟨"subsample_priority"⟩

/-- `codec_specific_parameters` -/
def SubSampleInformationBox.codec_specific_parameters : Name Nat := ⟨"codec_specific_parameters"⟩

/-- 8.7.8.2 -/
def SampleAuxiliaryInformationSizesBox : Class where
  name := "SampleAuxiliaryInformationSizesBox"
  parent := some ⟨"FullBox", [(none, (.code "saiz")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .if_ (.two .bitAnd (.name "flags") (.number 1)) [
        .field { kind := (.unsigned (.number 32)), name := "aux_info_type" },
        .field { kind := (.unsigned (.number 32)), name := "aux_info_type_parameter" }] [],
      .field { kind := (.unsigned (.number 8)), name := "default_sample_info_size" },
      .field { kind := (.unsigned (.number 32)), name := "sample_count" },
      .if_ (.two .equal (.name "default_sample_info_size") (.number 0)) [
        .field { kind := (.unsigned (.number 8)), name := "sample_info_size", size := some (some (.name "sample_count")) }] []] [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .if_ (.two .bitAnd (.name "flags") (.number 1)) [
          .field { kind := (.unsigned (.number 32)), name := "aux_info_type" },
          .field { kind := (.unsigned (.number 32)), name := "aux_info_type_parameter" }] [],
        .field { kind := (.unsigned (.number 16)), name := "default_sample_info_size" },
        .field { kind := (.unsigned (.number 32)), name := "sample_count" },
        .if_ (.two .equal (.name "default_sample_info_size") (.number 0)) [
          .field { kind := (.unsigned (.number 16)), name := "sample_info_size", size := some (some (.name "sample_count")) }] []] [
        .if_ (.two .equal (.name "version") (.number 2)) [
          .if_ (.two .bitAnd (.name "flags") (.number 1)) [
            .field { kind := (.unsigned (.number 32)), name := "aux_info_type" },
            .field { kind := (.unsigned (.number 32)), name := "aux_info_type_parameter" }] [],
          .field { kind := (.unsigned (.number 32)), name := "default_sample_info_size" },
          .field { kind := (.unsigned (.number 32)), name := "sample_count" },
          .if_ (.two .equal (.name "default_sample_info_size") (.number 0)) [
            .field { kind := (.unsigned (.number 32)), name := "sample_info_size", size := some (some (.name "sample_count")) }] []] []]]]

/-- `aux_info_type` -/
def SampleAuxiliaryInformationSizesBox.aux_info_type : Name Nat := ⟨"aux_info_type"⟩

/-- `aux_info_type_parameter` -/
def SampleAuxiliaryInformationSizesBox.aux_info_type_parameter : Name Nat := ⟨"aux_info_type_parameter"⟩

/-- `default_sample_info_size` -/
def SampleAuxiliaryInformationSizesBox.default_sample_info_size : Name Nat := ⟨"default_sample_info_size"⟩

/-- `sample_count` -/
def SampleAuxiliaryInformationSizesBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `sample_info_size` -/
def SampleAuxiliaryInformationSizesBox.sample_info_size : Name ByteArray := ⟨"sample_info_size"⟩

/-- 8.7.9.2 -/
def SampleAuxiliaryInformationOffsetsBox : Class where
  name := "SampleAuxiliaryInformationOffsetsBox"
  parent := some ⟨"FullBox", [(none, (.code "saio")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .bitAnd (.name "flags") (.number 1)) [
      .field { kind := (.unsigned (.number 32)), name := "aux_info_type" },
      .field { kind := (.unsigned (.number 32)), name := "aux_info_type_parameter" }] [],
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 32)), name := "offset", size := some (some (.name "entry_count")) }] [
      .field { kind := (.unsigned (.number 64)), name := "offset", size := some (some (.name "entry_count")) }]]

/-- `aux_info_type` -/
def SampleAuxiliaryInformationOffsetsBox.aux_info_type : Name Nat := ⟨"aux_info_type"⟩

/-- `aux_info_type_parameter` -/
def SampleAuxiliaryInformationOffsetsBox.aux_info_type_parameter : Name Nat := ⟨"aux_info_type_parameter"⟩

/-- `entry_count` -/
def SampleAuxiliaryInformationOffsetsBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `offset` -/
def SampleAuxiliaryInformationOffsetsBox.offset : Name (List Value) := ⟨"offset"⟩

/-- 8.7.10.2 -/
def SubSampleReferenceTableBox : Class where
  name := "SubSampleReferenceTableBox"
  parent := some ⟨"FullBox", [(none, (.code "ssrt")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "is_short_ref" },
    .set "reference_length" (.number 0),
    .if_ (.name "is_short_ref") [
      .set "reference_length" (.number 7)] [
      .set "reference_length" (.number 15)],
    .field { kind := (.unsigned (.name "reference_length")), name := "entry_count" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 1)), name := "discardable" },
      .field { kind := (.unsigned (.number 1)), name := "has_subsample_priority" },
      .field { kind := (.unsigned (.number 1)), name := "is_csp_present" },
      .field { kind := (.unsigned (.number 2)), name := "csp_length_minus_1" },
      .field { kind := (.unsigned (.number 3)), name := "reserved" },
      .if_ (.name "has_subsample_priority") [
        .field { kind := (.unsigned (.number 8)), name := "subsample_priority" }] [],
      .if_ (.name "is_csp_present") [
        .field { kind := (.unsigned (.two .times (.number 8) (.two .plus (.name "csp_length_minus_1") (.number 1)))), name := "codec_specific_parameters" }] []]]

/-- `is_short_ref` -/
def SubSampleReferenceTableBox.is_short_ref : Name Nat := ⟨"is_short_ref"⟩

/-- `entry_count` -/
def SubSampleReferenceTableBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SubSampleReferenceTableBox.i : Name (List Fields) := ⟨"i"⟩

/-- `discardable` -/
def SubSampleReferenceTableBox.discardable : Name Nat := ⟨"discardable"⟩

/-- `has_subsample_priority` -/
def SubSampleReferenceTableBox.has_subsample_priority : Name Nat := ⟨"has_subsample_priority"⟩

/-- `is_csp_present` -/
def SubSampleReferenceTableBox.is_csp_present : Name Nat := ⟨"is_csp_present"⟩

/-- `csp_length_minus_1` -/
def SubSampleReferenceTableBox.csp_length_minus_1 : Name Nat := ⟨"csp_length_minus_1"⟩

/-- `reserved` -/
def SubSampleReferenceTableBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `subsample_priority` -/
def SubSampleReferenceTableBox.subsample_priority : Name Nat := ⟨"subsample_priority"⟩

/-- `codec_specific_parameters` -/
def SubSampleReferenceTableBox.codec_specific_parameters : Name Nat := ⟨"codec_specific_parameters"⟩

/-- 8.8.1.2 -/
def MovieExtendsBox : Class where
  name := "MovieExtendsBox"
  parent := some ⟨"Box", [(none, (.code "mvex"))]⟩
  body := []

/-- 8.8.2.2 -/
def MovieExtendsHeaderBox : Class where
  name := "MovieExtendsHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "mehd")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 64)), name := "fragment_duration" }] [
      .field { kind := (.unsigned (.number 32)), name := "fragment_duration" }]]

/-- `fragment_duration` -/
def MovieExtendsHeaderBox.fragment_duration : Name Nat := ⟨"fragment_duration"⟩

/-- 8.8.3.2 -/
def TrackExtendsBox : Class where
  name := "TrackExtendsBox"
  parent := some ⟨"FullBox", [(none, (.code "trex")), (none, (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "track_ID" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_description_index" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_duration" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_size" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_flags" }]

/-- `track_ID` -/
def TrackExtendsBox.track_ID : Name Nat := ⟨"track_ID"⟩

/-- `default_sample_description_index` -/
def TrackExtendsBox.default_sample_description_index : Name Nat := ⟨"default_sample_description_index"⟩

/-- `default_sample_duration` -/
def TrackExtendsBox.default_sample_duration : Name Nat := ⟨"default_sample_duration"⟩

/-- `default_sample_size` -/
def TrackExtendsBox.default_sample_size : Name Nat := ⟨"default_sample_size"⟩

/-- `default_sample_flags` -/
def TrackExtendsBox.default_sample_flags : Name Nat := ⟨"default_sample_flags"⟩

/-- 8.8.4.2 -/
def MovieFragmentBox : Class where
  name := "MovieFragmentBox"
  parent := some ⟨"Box", [(none, (.code "moof"))]⟩
  body := []

/-- 8.8.5.2 -/
def MovieFragmentHeaderBox : Class where
  name := "MovieFragmentHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "mfhd")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sequence_number" }]

/-- `sequence_number` -/
def MovieFragmentHeaderBox.sequence_number : Name Nat := ⟨"sequence_number"⟩

/-- 8.8.6.2 -/
def TrackFragmentBox : Class where
  name := "TrackFragmentBox"
  parent := some ⟨"Box", [(none, (.code "traf"))]⟩
  body := []

/-- 8.8.7.2 -/
def TrackFragmentHeaderBox : Class where
  name := "TrackFragmentHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "tfhd")), (none, (.number 0)), (none, (.name "tf_flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "track_ID" },
    .field { kind := (.unsigned (.number 64)), name := "base_data_offset" },
    .field { kind := (.unsigned (.number 32)), name := "sample_description_index" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_duration" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_size" },
    .field { kind := (.unsigned (.number 32)), name := "default_sample_flags" }]

/-- `track_ID` -/
def TrackFragmentHeaderBox.track_ID : Name Nat := ⟨"track_ID"⟩

/-- `base_data_offset` -/
def TrackFragmentHeaderBox.base_data_offset : Name Nat := ⟨"base_data_offset"⟩

/-- `sample_description_index` -/
def TrackFragmentHeaderBox.sample_description_index : Name Nat := ⟨"sample_description_index"⟩

/-- `default_sample_duration` -/
def TrackFragmentHeaderBox.default_sample_duration : Name Nat := ⟨"default_sample_duration"⟩

/-- `default_sample_size` -/
def TrackFragmentHeaderBox.default_sample_size : Name Nat := ⟨"default_sample_size"⟩

/-- `default_sample_flags` -/
def TrackFragmentHeaderBox.default_sample_flags : Name Nat := ⟨"default_sample_flags"⟩

/-- 8.8.8.2 -/
def TrackRunBox : Class where
  name := "TrackRunBox"
  parent := some ⟨"FullBox", [(none, (.code "trun")), (none, (.name "version")), (none, (.name "tr_flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sample_count" },
    .field { kind := (.signed (.number 32)), name := "data_offset" },
    .field { kind := (.unsigned (.number 32)), name := "first_sample_flags" },
    .repeat_ [
      .field { kind := (.unsigned (.number 32)), name := "sample_duration" },
      .field { kind := (.unsigned (.number 32)), name := "sample_size" },
      .field { kind := (.unsigned (.number 32)), name := "sample_flags" },
      .if_ (.two .equal (.name "version") (.number 0)) [
        .field { kind := (.unsigned (.number 32)), name := "sample_composition_time_offset" }] [
        .field { kind := (.signed (.number 32)), name := "sample_composition_time_offset" }]] (.name "sample_count")]

/-- `sample_count` -/
def TrackRunBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `data_offset` -/
def TrackRunBox.data_offset : Name Int := ⟨"data_offset"⟩

/-- `first_sample_flags` -/
def TrackRunBox.first_sample_flags : Name Nat := ⟨"first_sample_flags"⟩

/-- `sample_duration` -/
def TrackRunBox.sample_duration : Name Nat := ⟨"sample_duration"⟩

/-- `sample_size` -/
def TrackRunBox.sample_size : Name Nat := ⟨"sample_size"⟩

/-- `sample_flags` -/
def TrackRunBox.sample_flags : Name Nat := ⟨"sample_flags"⟩

/-- `sample_composition_time_offset` -/
def TrackRunBox.sample_composition_time_offset : Name Nat := ⟨"sample_composition_time_offset"⟩

/-- 8.8.9.2 -/
def MovieFragmentRandomAccessBox : Class where
  name := "MovieFragmentRandomAccessBox"
  parent := some ⟨"Box", [(none, (.code "mfra"))]⟩
  body := []

/-- 8.8.10.2 -/
def TrackFragmentRandomAccessBox : Class where
  name := "TrackFragmentRandomAccessBox"
  parent := some ⟨"FullBox", [(none, (.code "tfra")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "track_ID" },
    .field { kind := (.unsigned (.number 26)), name := "reserved" },
    .field { kind := (.unsigned (.number 2)), name := "length_size_of_traf_num" },
    .field { kind := (.unsigned (.number 2)), name := "length_size_of_trun_num" },
    .field { kind := (.unsigned (.number 2)), name := "length_size_of_sample_num" },
    .field { kind := (.unsigned (.number 32)), name := "number_of_entry" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "number_of_entry"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .field { kind := (.unsigned (.number 64)), name := "time" },
        .field { kind := (.unsigned (.number 64)), name := "moof_offset" }] [
        .field { kind := (.unsigned (.number 32)), name := "time" },
        .field { kind := (.unsigned (.number 32)), name := "moof_offset" }],
      .field { kind := (.unsigned (.two .times (.two .plus (.name "length_size_of_traf_num") (.number 1)) (.number 8))), name := "traf_number" },
      .field { kind := (.unsigned (.two .times (.two .plus (.name "length_size_of_trun_num") (.number 1)) (.number 8))), name := "trun_number" },
      .field { kind := (.unsigned (.two .times (.two .plus (.name "length_size_of_sample_num") (.number 1)) (.number 8))), name := "sample_delta" }]]

/-- `track_ID` -/
def TrackFragmentRandomAccessBox.track_ID : Name Nat := ⟨"track_ID"⟩

/-- `reserved` -/
def TrackFragmentRandomAccessBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `length_size_of_traf_num` -/
def TrackFragmentRandomAccessBox.length_size_of_traf_num : Name Nat := ⟨"length_size_of_traf_num"⟩

/-- `length_size_of_trun_num` -/
def TrackFragmentRandomAccessBox.length_size_of_trun_num : Name Nat := ⟨"length_size_of_trun_num"⟩

/-- `length_size_of_sample_num` -/
def TrackFragmentRandomAccessBox.length_size_of_sample_num : Name Nat := ⟨"length_size_of_sample_num"⟩

/-- `number_of_entry` -/
def TrackFragmentRandomAccessBox.number_of_entry : Name Nat := ⟨"number_of_entry"⟩

/-- `i` -/
def TrackFragmentRandomAccessBox.i : Name (List Fields) := ⟨"i"⟩

/-- `time` -/
def TrackFragmentRandomAccessBox.time : Name Nat := ⟨"time"⟩

/-- `moof_offset` -/
def TrackFragmentRandomAccessBox.moof_offset : Name Nat := ⟨"moof_offset"⟩

/-- `traf_number` -/
def TrackFragmentRandomAccessBox.traf_number : Name Nat := ⟨"traf_number"⟩

/-- `trun_number` -/
def TrackFragmentRandomAccessBox.trun_number : Name Nat := ⟨"trun_number"⟩

/-- `sample_delta` -/
def TrackFragmentRandomAccessBox.sample_delta : Name Nat := ⟨"sample_delta"⟩

/-- 8.8.11.2 -/
def MovieFragmentRandomAccessOffsetBox : Class where
  name := "MovieFragmentRandomAccessOffsetBox"
  parent := some ⟨"FullBox", [(none, (.code "mfro")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "parent_size" }]

/-- `parent_size` -/
def MovieFragmentRandomAccessOffsetBox.parent_size : Name Nat := ⟨"parent_size"⟩

/-- 8.8.12.2 -/
def TrackFragmentBaseMediaDecodeTimeBox : Class where
  name := "TrackFragmentBaseMediaDecodeTimeBox"
  parent := some ⟨"FullBox", [(none, (.code "tfdt")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 64)), name := "baseMediaDecodeTime" }] [
      .field { kind := (.unsigned (.number 32)), name := "baseMediaDecodeTime" }]]

/-- `baseMediaDecodeTime` -/
def TrackFragmentBaseMediaDecodeTimeBox.baseMediaDecodeTime : Name Nat := ⟨"baseMediaDecodeTime"⟩

/-- 8.8.13.2 -/
def LevelAssignmentBox : Class where
  name := "LevelAssignmentBox"
  parent := some ⟨"FullBox", [(none, (.code "leva")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "level_count" },
    .for_ "j" (some (.number 1)) (some (.two .atMost (.name "j") (.name "level_count"))) (some (.two .plus (.name "j") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "track_ID" },
      .field { kind := (.unsigned (.number 1)), name := "padding_flag" },
      .field { kind := (.unsigned (.number 7)), name := "assignment_type" },
      .if_ (.two .equal (.name "assignment_type") (.number 0)) [
        .field { kind := (.unsigned (.number 32)), name := "grouping_type" }] [
        .if_ (.two .equal (.name "assignment_type") (.number 1)) [
          .field { kind := (.unsigned (.number 32)), name := "grouping_type" },
          .field { kind := (.unsigned (.number 32)), name := "grouping_type_parameter" }] [
          .if_ (.two .equal (.name "assignment_type") (.number 2)) [] [
            .if_ (.two .equal (.name "assignment_type") (.number 3)) [] [
              .if_ (.two .equal (.name "assignment_type") (.number 4)) [
                .field { kind := (.unsigned (.number 32)), name := "sub_track_ID" }] []]]]]]]

/-- `level_count` -/
def LevelAssignmentBox.level_count : Name Nat := ⟨"level_count"⟩

/-- `j` -/
def LevelAssignmentBox.j : Name (List Fields) := ⟨"j"⟩

/-- `track_ID` -/
def LevelAssignmentBox.track_ID : Name Nat := ⟨"track_ID"⟩

/-- `padding_flag` -/
def LevelAssignmentBox.padding_flag : Name Nat := ⟨"padding_flag"⟩

/-- `assignment_type` -/
def LevelAssignmentBox.assignment_type : Name Nat := ⟨"assignment_type"⟩

/-- `grouping_type` -/
def LevelAssignmentBox.grouping_type : Name Nat := ⟨"grouping_type"⟩

/-- `grouping_type_parameter` -/
def LevelAssignmentBox.grouping_type_parameter : Name Nat := ⟨"grouping_type_parameter"⟩

/-- `sub_track_ID` -/
def LevelAssignmentBox.sub_track_ID : Name Nat := ⟨"sub_track_ID"⟩

/-- 8.8.15.2 -/
def TrackExtensionPropertiesBox : Class where
  name := "TrackExtensionPropertiesBox"
  parent := some ⟨"FullBox", [(none, (.code "trep")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "track_ID" }]

/-- `track_ID` -/
def TrackExtensionPropertiesBox.track_ID : Name Nat := ⟨"track_ID"⟩

/-- 8.8.16.2 -/
def AlternativeStartupSequencePropertiesBox : Class where
  name := "AlternativeStartupSequencePropertiesBox"
  parent := some ⟨"FullBox", [(none, (.code "assp")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.signed (.number 32)), name := "min_initial_alt_startup_offset" }] [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .field { kind := (.unsigned (.number 32)), name := "num_entries" },
        .for_ "j" (some (.number 1)) (some (.two .atMost (.name "j") (.name "num_entries"))) (some (.two .plus (.name "j") (.number 1))) [
          .field { kind := (.unsigned (.number 32)), name := "grouping_type_parameter" },
          .field { kind := (.signed (.number 32)), name := "min_initial_alt_startup_offset" }]] []]]

/-- `min_initial_alt_startup_offset` -/
def AlternativeStartupSequencePropertiesBox.min_initial_alt_startup_offset : Name Int := ⟨"min_initial_alt_startup_offset"⟩

/-- `num_entries` -/
def AlternativeStartupSequencePropertiesBox.num_entries : Name Nat := ⟨"num_entries"⟩

/-- `j` -/
def AlternativeStartupSequencePropertiesBox.j : Name (List Fields) := ⟨"j"⟩

/-- `grouping_type_parameter` -/
def AlternativeStartupSequencePropertiesBox.grouping_type_parameter : Name Nat := ⟨"grouping_type_parameter"⟩

/-- 8.8.18.2 -/
def RedundantSampleOriginalTimingBox : Class where
  name := "RedundantSampleOriginalTimingBox"
  parent := some ⟨"FullBox", [(none, (.code "rsot")), (none, (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .bitAnd (.name "flags") (.name "rsot_original_duration")) [
      .field { kind := (.unsigned (.number 32)), name := "original_duration" }] [],
    .if_ (.two .bitAnd (.name "flags") (.name "rsot_elapsed_duration")) [
      .field { kind := (.unsigned (.number 32)), name := "elapsed_duration" }] []]

/-- `original_duration` -/
def RedundantSampleOriginalTimingBox.original_duration : Name Nat := ⟨"original_duration"⟩

/-- `elapsed_duration` -/
def RedundantSampleOriginalTimingBox.elapsed_duration : Name Nat := ⟨"elapsed_duration"⟩

/-- 8.9.2.2 -/
def SampleToGroupBox : Class where
  name := "SampleToGroupBox"
  parent := some ⟨"FullBox", [(none, (.code "sbgp")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "grouping_type" },
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 32)), name := "grouping_type_parameter" }] [],
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "sample_count" },
      .field { kind := (.unsigned (.number 32)), name := "group_description_index" }]]

/-- `grouping_type` -/
def SampleToGroupBox.grouping_type : Name Nat := ⟨"grouping_type"⟩

/-- `grouping_type_parameter` -/
def SampleToGroupBox.grouping_type_parameter : Name Nat := ⟨"grouping_type_parameter"⟩

/-- `entry_count` -/
def SampleToGroupBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SampleToGroupBox.i : Name (List Fields) := ⟨"i"⟩

/-- `sample_count` -/
def SampleToGroupBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `group_description_index` -/
def SampleToGroupBox.group_description_index : Name Nat := ⟨"group_description_index"⟩

/-- 8.9.3.2 -/
def SampleGroupDescriptionEntry : Class where
  name := "SampleGroupDescriptionEntry"
  parameters := ["grouping_type"]
  body := []

/-- 8.9.3.2 -/
def VisualSampleGroupEntry : Class where
  name := "VisualSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def AudioSampleGroupEntry : Class where
  name := "AudioSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def HintSampleGroupEntry : Class where
  name := "HintSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def SubtitleSampleGroupEntry : Class where
  name := "SubtitleSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def TextSampleGroupEntry : Class where
  name := "TextSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def MetadataSampleGroupEntry : Class where
  name := "MetadataSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def HapticSampleGroupEntry : Class where
  name := "HapticSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def VolumetricVisualSampleGroupEntry : Class where
  name := "VolumetricVisualSampleGroupEntry"
  parameters := ["grouping_type"]
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩
  body := []

/-- 8.9.3.2 -/
def SampleGroupDescriptionBox : Class where
  name := "SampleGroupDescriptionBox"
  parent := some ⟨"FullBox", [(none, (.code "sgpd")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "grouping_type" },
    .if_ (.two .atLeast (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 32)), name := "default_length" }] [],
    .if_ (.two .atLeast (.name "version") (.number 2)) [
      .field { kind := (.unsigned (.number 32)), name := "default_group_description_index" }] [],
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .set "i" (.number 0),
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .atLeast (.name "version") (.number 1)) [
        .if_ (.two .equal (.name "default_length") (.number 0)) [
          .field { kind := (.unsigned (.number 32)), name := "description_length" }] []] [],
      .field { kind := (.class_ ⟨"SampleGroupDescriptionEntry", [(none, (.name "grouping_type"))]⟩), name := "SampleGroupDescriptionEntry" }]]

/-- `grouping_type` -/
def SampleGroupDescriptionBox.grouping_type : Name Nat := ⟨"grouping_type"⟩

/-- `default_length` -/
def SampleGroupDescriptionBox.default_length : Name Nat := ⟨"default_length"⟩

/-- `default_group_description_index` -/
def SampleGroupDescriptionBox.default_group_description_index : Name Nat := ⟨"default_group_description_index"⟩

/-- `entry_count` -/
def SampleGroupDescriptionBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SampleGroupDescriptionBox.i : Name (List Fields) := ⟨"i"⟩

/-- `description_length` -/
def SampleGroupDescriptionBox.description_length : Name Nat := ⟨"description_length"⟩

/-- `SampleGroupDescriptionEntry` -/
def SampleGroupDescriptionBox.SampleGroupDescriptionEntry : Name Value := ⟨"SampleGroupDescriptionEntry"⟩

/-- 8.9.5.2 -/
def function_f : List Int → Option Int
  | [0] => some 4
  | [1] => some 8
  | [2] => some 16
  | [3] => some 32
  | _ => none

/-- 8.9.5.2 -/
def CompactSampleToGroupBox : Class where
  name := "CompactSampleToGroupBox"
  parent := some ⟨"FullBox", [(none, (.code "csgp")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "grouping_type" },
    .if_ (.two .equal (.name "grouping_type_parameter_present") (.number 1)) [
      .field { kind := (.unsigned (.number 32)), name := "grouping_type_parameter" }] [],
    .field { kind := (.unsigned (.number 32)), name := "pattern_count" },
    .set "totalPatternLength" (.number 0),
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "pattern_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.call "f" [(.name "pattern_size_code")])), name := "pattern_length", place := some (.name "i") },
      .field { kind := (.unsigned (.call "f" [(.name "count_size_code")])), name := "sample_count", place := some (.name "i") }],
    .for_ "j" (some (.number 1)) (some (.two .atMost (.name "j") (.name "pattern_count"))) (some (.two .plus (.name "j") (.number 1))) [
      .for_ "k" (some (.number 1)) (some (.two .atMost (.name "k") (.at_ "pattern_length" (.name "j")))) (some (.two .plus (.name "k") (.number 1))) [
        .field { kind := (.unsigned (.call "f" [(.name "index_size_code")])), name := "sample_group_description_index", place := some (.name "k") }]]]

/-- `grouping_type` -/
def CompactSampleToGroupBox.grouping_type : Name Nat := ⟨"grouping_type"⟩

/-- `grouping_type_parameter` -/
def CompactSampleToGroupBox.grouping_type_parameter : Name Nat := ⟨"grouping_type_parameter"⟩

/-- `pattern_count` -/
def CompactSampleToGroupBox.pattern_count : Name Nat := ⟨"pattern_count"⟩

/-- `i` -/
def CompactSampleToGroupBox.i : Name (List Fields) := ⟨"i"⟩

/-- `pattern_length` -/
def CompactSampleToGroupBox.pattern_length : Name Nat := ⟨"pattern_length"⟩

/-- `sample_count` -/
def CompactSampleToGroupBox.sample_count : Name Nat := ⟨"sample_count"⟩

/-- `j` -/
def CompactSampleToGroupBox.j : Name (List Fields) := ⟨"j"⟩

/-- `k` -/
def CompactSampleToGroupBox.k : Name (List Fields) := ⟨"k"⟩

/-- `sample_group_description_index` -/
def CompactSampleToGroupBox.sample_group_description_index : Name Nat := ⟨"sample_group_description_index"⟩

/-- 8.10.1.2 -/
def UserDataBox : Class where
  name := "UserDataBox"
  parent := some ⟨"Box", [(none, (.code "udta"))]⟩
  body := []

/-- 8.10.2.2 -/
def CopyrightBox : Class where
  name := "CopyrightBox"
  parent := some ⟨"FullBox", [(none, (.code "cprt")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "pad", value := some (.number 0) },
    .field { kind := (.unsigned (.number 5)), name := "language", size := some (some (.number 3)) },
    .field { kind := (.text "utfstring"), name := "notice" }]

/-- `pad` -/
def CopyrightBox.pad : Name Nat := ⟨"pad"⟩

/-- `language` -/
def CopyrightBox.language : Name (List Value) := ⟨"language"⟩

/-- `notice` -/
def CopyrightBox.notice : Name ByteArray := ⟨"notice"⟩

/-- 8.10.3.3 -/
def TrackSelectionBox : Class where
  name := "TrackSelectionBox"
  parent := some ⟨"FullBox", [(none, (.code "tsel")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "switch_group" },
    .field { kind := (.unsigned (.number 32)), name := "attribute_list", size := some none }]

/-- `switch_group` -/
def TrackSelectionBox.switch_group : Name Int := ⟨"switch_group"⟩

/-- `attribute_list` -/
def TrackSelectionBox.attribute_list : Name (List Value) := ⟨"attribute_list"⟩

/-- 8.10.4.2 -/
def KindBox : Class where
  name := "KindBox"
  parent := some ⟨"FullBox", [(none, (.code "kind")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "schemeURI" },
    .field { kind := (.text "utf8string"), name := "value", isOptional := true }]

/-- `schemeURI` -/
def KindBox.schemeURI : Name ByteArray := ⟨"schemeURI"⟩

/-- `value` -/
def KindBox.value : Name ByteArray := ⟨"value"⟩

/-- 8.10.5.2 -/
def LabelBox : Class where
  name := "LabelBox"
  parent := some ⟨"FullBox", [(none, (.code "labl")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "label_id" },
    .field { kind := (.text "utf8string"), name := "language" },
    .field { kind := (.text "utf8string"), name := "label" }]

/-- `label_id` -/
def LabelBox.label_id : Name Nat := ⟨"label_id"⟩

/-- `language` -/
def LabelBox.language : Name ByteArray := ⟨"language"⟩

/-- `label` -/
def LabelBox.label : Name ByteArray := ⟨"label"⟩

/-- 8.11.1.2 -/
def MetaBox : Class where
  name := "MetaBox"
  parameters := ["handler_type"]
  parent := some ⟨"FullBox", [(none, (.code "meta")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.class_ ⟨"HandlerBox", [(none, (.name "handler_type"))]⟩), name := "theHandler", isOptional := true },
    .field { kind := (.class_ ⟨"PrimaryItemBox", []⟩), name := "primary_resource", isOptional := true },
    .field { kind := (.class_ ⟨"DataInformationBox", []⟩), name := "file_locations", isOptional := true },
    .field { kind := (.class_ ⟨"ItemLocationBox", []⟩), name := "item_locations", isOptional := true },
    .field { kind := (.class_ ⟨"ItemProtectionBox", []⟩), name := "protections", isOptional := true },
    .field { kind := (.class_ ⟨"ItemInfoBox", []⟩), name := "item_infos", isOptional := true },
    .field { kind := (.class_ ⟨"IPMPControlBox", []⟩), name := "IPMP_control", isOptional := true },
    .field { kind := (.class_ ⟨"ItemReferenceBox", []⟩), name := "item_refs", isOptional := true },
    .field { kind := (.class_ ⟨"ItemPropertiesBox", []⟩), name := "item_properties", isOptional := true },
    .field { kind := (.class_ ⟨"ItemDataBox", []⟩), name := "item_data", isOptional := true },
    .field { kind := (.class_ ⟨"GroupsListBox", []⟩), name := "entity_groups", isOptional := true },
    .field { kind := (.class_ ⟨"Box", []⟩), name := "other_boxes", size := some none, isOptional := true }]

/-- `theHandler` -/
def MetaBox.theHandler : Name Value := ⟨"theHandler"⟩

/-- `primary_resource` -/
def MetaBox.primary_resource : Name Value := ⟨"primary_resource"⟩

/-- `file_locations` -/
def MetaBox.file_locations : Name Value := ⟨"file_locations"⟩

/-- `item_locations` -/
def MetaBox.item_locations : Name Value := ⟨"item_locations"⟩

/-- `protections` -/
def MetaBox.protections : Name Value := ⟨"protections"⟩

/-- `item_infos` -/
def MetaBox.item_infos : Name Value := ⟨"item_infos"⟩

/-- `IPMP_control` -/
def MetaBox.IPMP_control : Name Value := ⟨"IPMP_control"⟩

/-- `item_refs` -/
def MetaBox.item_refs : Name Value := ⟨"item_refs"⟩

/-- `item_properties` -/
def MetaBox.item_properties : Name Value := ⟨"item_properties"⟩

/-- `item_data` -/
def MetaBox.item_data : Name Value := ⟨"item_data"⟩

/-- `entity_groups` -/
def MetaBox.entity_groups : Name Value := ⟨"entity_groups"⟩

/-- `other_boxes` -/
def MetaBox.other_boxes : Name (List Value) := ⟨"other_boxes"⟩

/-- 8.11.2.2 -/
def XMLBox : Class where
  name := "XMLBox"
  parent := some ⟨"FullBox", [(none, (.code "xml ")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "utfstring"), name := "xml" }]

/-- `xml` -/
def XMLBox.xml : Name ByteArray := ⟨"xml"⟩

/-- 8.11.2.2 -/
def BinaryXMLBox : Class where
  name := "BinaryXMLBox"
  parent := some ⟨"FullBox", [(none, (.code "bxml")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `data` -/
def BinaryXMLBox.data : Name ByteArray := ⟨"data"⟩

/-- 8.11.3.3 -/
def ItemLocationBox : Class where
  name := "ItemLocationBox"
  parent := some ⟨"FullBox", [(none, (.code "iloc")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 4)), name := "offset_size" },
    .field { kind := (.unsigned (.number 4)), name := "length_size" },
    .field { kind := (.unsigned (.number 4)), name := "base_offset_size" },
    .if_ (.two .or (.two .equal (.name "version") (.number 1)) (.two .equal (.name "version") (.number 2))) [
      .field { kind := (.unsigned (.number 4)), name := "index_size" }] [
      .field { kind := (.unsigned (.number 4)), name := "reserved" }],
    .if_ (.two .less (.name "version") (.number 2)) [
      .field { kind := (.unsigned (.number 16)), name := "item_count" }] [
      .if_ (.two .equal (.name "version") (.number 2)) [
        .field { kind := (.unsigned (.number 32)), name := "item_count" }] []],
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "item_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .less (.name "version") (.number 2)) [
        .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
        .if_ (.two .equal (.name "version") (.number 2)) [
          .field { kind := (.unsigned (.number 32)), name := "item_ID" }] []],
      .if_ (.two .or (.two .equal (.name "version") (.number 1)) (.two .equal (.name "version") (.number 2))) [
        .field { kind := (.unsigned (.number 12)), name := "reserved" },
        .field { kind := (.unsigned (.number 4)), name := "construction_method" }] [],
      .field { kind := (.unsigned (.number 16)), name := "data_reference_index" },
      .field { kind := (.unsigned (.two .times (.name "base_offset_size") (.number 8))), name := "base_offset" },
      .field { kind := (.unsigned (.number 16)), name := "extent_count" },
      .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "extent_count"))) (some (.two .plus (.name "j") (.number 1))) [
        .if_ (.two .and (.two .or (.two .equal (.name "version") (.number 1)) (.two .equal (.name "version") (.number 2))) (.two .more (.name "index_size") (.number 0))) [
          .field { kind := (.unsigned (.two .times (.name "index_size") (.number 8))), name := "item_reference_index" }] [],
        .field { kind := (.unsigned (.two .times (.name "offset_size") (.number 8))), name := "extent_offset" },
        .field { kind := (.unsigned (.two .times (.name "length_size") (.number 8))), name := "extent_length" }]]]

/-- `offset_size` -/
def ItemLocationBox.offset_size : Name Nat := ⟨"offset_size"⟩

/-- `length_size` -/
def ItemLocationBox.length_size : Name Nat := ⟨"length_size"⟩

/-- `base_offset_size` -/
def ItemLocationBox.base_offset_size : Name Nat := ⟨"base_offset_size"⟩

/-- `index_size` -/
def ItemLocationBox.index_size : Name Nat := ⟨"index_size"⟩

/-- `reserved` -/
def ItemLocationBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `item_count` -/
def ItemLocationBox.item_count : Name Nat := ⟨"item_count"⟩

/-- `i` -/
def ItemLocationBox.i : Name (List Fields) := ⟨"i"⟩

/-- `item_ID` -/
def ItemLocationBox.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `construction_method` -/
def ItemLocationBox.construction_method : Name Nat := ⟨"construction_method"⟩

/-- `data_reference_index` -/
def ItemLocationBox.data_reference_index : Name Nat := ⟨"data_reference_index"⟩

/-- `base_offset` -/
def ItemLocationBox.base_offset : Name Nat := ⟨"base_offset"⟩

/-- `extent_count` -/
def ItemLocationBox.extent_count : Name Nat := ⟨"extent_count"⟩

/-- `j` -/
def ItemLocationBox.j : Name (List Fields) := ⟨"j"⟩

/-- `item_reference_index` -/
def ItemLocationBox.item_reference_index : Name Nat := ⟨"item_reference_index"⟩

/-- `extent_offset` -/
def ItemLocationBox.extent_offset : Name Nat := ⟨"extent_offset"⟩

/-- `extent_length` -/
def ItemLocationBox.extent_length : Name Nat := ⟨"extent_length"⟩

/-- 8.11.4.2 -/
def PrimaryItemBox : Class where
  name := "PrimaryItemBox"
  parent := some ⟨"FullBox", [(none, (.code "pitm")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
      .field { kind := (.unsigned (.number 32)), name := "item_ID" }]]

/-- `item_ID` -/
def PrimaryItemBox.item_ID : Name Nat := ⟨"item_ID"⟩

/-- 8.11.5.2 -/
def ItemProtectionBox : Class where
  name := "ItemProtectionBox"
  parent := some ⟨"FullBox", [(none, (.code "ipro")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "protection_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "protection_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.class_ ⟨"ProtectionSchemeInfoBox", []⟩), name := "protection_information" }]]

/-- `protection_count` -/
def ItemProtectionBox.protection_count : Name Nat := ⟨"protection_count"⟩

/-- `i` -/
def ItemProtectionBox.i : Name (List Fields) := ⟨"i"⟩

/-- `protection_information` -/
def ItemProtectionBox.protection_information : Name Value := ⟨"protection_information"⟩

/-- 8.11.6.2 -/
def ItemInfoExtension : Class where
  name := "ItemInfoExtension"
  parameters := ["extension_type"]
  body := []

/-- 8.11.6.2 -/
def FDItemInfoExtension : Class where
  name := "FDItemInfoExtension"
  parent := some ⟨"ItemInfoExtension", [(none, (.code "fdel"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "content_location" },
    .field { kind := (.text "utf8string"), name := "content_MD5" },
    .field { kind := (.unsigned (.number 64)), name := "content_length" },
    .field { kind := (.unsigned (.number 64)), name := "transfer_length" },
    .field { kind := (.unsigned (.number 8)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "group_id" }]]

/-- `content_location` -/
def FDItemInfoExtension.content_location : Name ByteArray := ⟨"content_location"⟩

/-- `content_MD5` -/
def FDItemInfoExtension.content_MD5 : Name ByteArray := ⟨"content_MD5"⟩

/-- `content_length` -/
def FDItemInfoExtension.content_length : Name Nat := ⟨"content_length"⟩

/-- `transfer_length` -/
def FDItemInfoExtension.transfer_length : Name Nat := ⟨"transfer_length"⟩

/-- `entry_count` -/
def FDItemInfoExtension.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def FDItemInfoExtension.i : Name (List Fields) := ⟨"i"⟩

/-- `group_id` -/
def FDItemInfoExtension.group_id : Name Nat := ⟨"group_id"⟩

/-- 8.11.6.2 -/
def ItemInfoEntry : Class where
  name := "ItemInfoEntry"
  parent := some ⟨"FullBox", [(none, (.code "infe")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .or (.two .equal (.name "version") (.number 0)) (.two .equal (.name "version") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "item_ID" },
      .field { kind := (.unsigned (.number 16)), name := "item_protection_index" },
      .field { kind := (.text "utf8string"), name := "item_name" },
      .field { kind := (.text "utf8string"), name := "content_type" },
      .field { kind := (.text "utf8string"), name := "content_encoding", isOptional := true }] [],
    .if_ (.two .equal (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 32)), name := "extension_type", isOptional := true },
      .field { kind := (.class_ ⟨"ItemInfoExtension", [(none, (.name "extension_type"))]⟩), name := "ItemInfoExtension", isOptional := true }] [],
    .if_ (.two .atLeast (.name "version") (.number 2)) [
      .if_ (.two .equal (.name "version") (.number 2)) [
        .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
        .if_ (.two .equal (.name "version") (.number 3)) [
          .field { kind := (.unsigned (.number 32)), name := "item_ID" }] []],
      .field { kind := (.unsigned (.number 16)), name := "item_protection_index" },
      .field { kind := (.unsigned (.number 32)), name := "item_type" },
      .field { kind := (.text "utf8string"), name := "item_name" },
      .if_ (.two .equal (.name "item_type") (.code "mime")) [
        .field { kind := (.text "utf8string"), name := "content_type" },
        .field { kind := (.text "utf8string"), name := "content_encoding", isOptional := true }] [
        .if_ (.two .equal (.name "item_type") (.code "uri ")) [
          .field { kind := (.text "utf8string"), name := "item_uri_type" }] []]] []]

/-- `item_ID` -/
def ItemInfoEntry.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `item_protection_index` -/
def ItemInfoEntry.item_protection_index : Name Nat := ⟨"item_protection_index"⟩

/-- `item_name` -/
def ItemInfoEntry.item_name : Name ByteArray := ⟨"item_name"⟩

/-- `content_type` -/
def ItemInfoEntry.content_type : Name ByteArray := ⟨"content_type"⟩

/-- `content_encoding` -/
def ItemInfoEntry.content_encoding : Name ByteArray := ⟨"content_encoding"⟩

/-- `extension_type` -/
def ItemInfoEntry.extension_type : Name Nat := ⟨"extension_type"⟩

/-- `ItemInfoExtension` -/
def ItemInfoEntry.ItemInfoExtension : Name Value := ⟨"ItemInfoExtension"⟩

/-- `item_type` -/
def ItemInfoEntry.item_type : Name Nat := ⟨"item_type"⟩

/-- `item_uri_type` -/
def ItemInfoEntry.item_uri_type : Name ByteArray := ⟨"item_uri_type"⟩

/-- 8.11.6.2 -/
def ItemInfoBox : Class where
  name := "ItemInfoBox"
  parent := some ⟨"FullBox", [(none, (.code "iinf")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 16)), name := "entry_count" }] [
      .field { kind := (.unsigned (.number 32)), name := "entry_count" }],
    .field { kind := (.class_ ⟨"ItemInfoEntry", []⟩), name := "item_infos", size := some (some (.name "entry_count")) }]

/-- `entry_count` -/
def ItemInfoBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `item_infos` -/
def ItemInfoBox.item_infos : Name (List Value) := ⟨"item_infos"⟩

/-- 8.11.11.2 -/
def ItemDataBox : Class where
  name := "ItemDataBox"
  parent := some ⟨"Box", [(none, (.code "idat"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `data` -/
def ItemDataBox.data : Name ByteArray := ⟨"data"⟩

/-- 8.11.12.2 -/
def SingleItemTypeReferenceBox : Class where
  name := "SingleItemTypeReferenceBox"
  parameters := ["referenceType"]
  parent := some ⟨"Box", [(none, (.name "referenceType"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "from_item_ID" },
    .field { kind := (.unsigned (.number 16)), name := "reference_count" },
    .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "reference_count"))) (some (.two .plus (.name "j") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "to_item_ID" }]]

/-- `from_item_ID` -/
def SingleItemTypeReferenceBox.from_item_ID : Name Nat := ⟨"from_item_ID"⟩

/-- `reference_count` -/
def SingleItemTypeReferenceBox.reference_count : Name Nat := ⟨"reference_count"⟩

/-- `j` -/
def SingleItemTypeReferenceBox.j : Name (List Fields) := ⟨"j"⟩

/-- `to_item_ID` -/
def SingleItemTypeReferenceBox.to_item_ID : Name Nat := ⟨"to_item_ID"⟩

/-- 8.11.12.2 -/
def SingleItemTypeReferenceBoxLarge : Class where
  name := "SingleItemTypeReferenceBoxLarge"
  parameters := ["referenceType"]
  parent := some ⟨"Box", [(none, (.name "referenceType"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "from_item_ID" },
    .field { kind := (.unsigned (.number 16)), name := "reference_count" },
    .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "reference_count"))) (some (.two .plus (.name "j") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "to_item_ID" }]]

/-- `from_item_ID` -/
def SingleItemTypeReferenceBoxLarge.from_item_ID : Name Nat := ⟨"from_item_ID"⟩

/-- `reference_count` -/
def SingleItemTypeReferenceBoxLarge.reference_count : Name Nat := ⟨"reference_count"⟩

/-- `j` -/
def SingleItemTypeReferenceBoxLarge.j : Name (List Fields) := ⟨"j"⟩

/-- `to_item_ID` -/
def SingleItemTypeReferenceBoxLarge.to_item_ID : Name Nat := ⟨"to_item_ID"⟩

/-- 8.11.12.2 -/
def ItemReferenceBox : Class where
  name := "ItemReferenceBox"
  parent := some ⟨"FullBox", [(none, (.code "iref")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.class_ ⟨"SingleItemTypeReferenceBox", []⟩), name := "references", size := some none }] [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .field { kind := (.class_ ⟨"SingleItemTypeReferenceBoxLarge", []⟩), name := "references", size := some none }] []]]

/-- `references` -/
def ItemReferenceBox.references : Name (List Value) := ⟨"references"⟩

/-- 8.11.14.2 -/
def ItemProperty : Class where
  name := "ItemProperty"
  parameters := ["property_type"]
  parent := some ⟨"Box", [(none, (.name "property_type"))]⟩
  body := []

/-- 8.11.14.2 -/
def ItemFullProperty : Class where
  name := "ItemFullProperty"
  parameters := ["property_type", "version", "flags"]
  parent := some ⟨"FullBox", [(none, (.name "property_type")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := []

/-- 8.11.14.2 -/
def ItemPropertyContainerBox : Class where
  name := "ItemPropertyContainerBox"
  parent := some ⟨"Box", [(none, (.code "ipco"))]⟩
  body := [
    .field { kind := (.class_ ⟨"Box", []⟩), name := "properties", size := some none }]

/-- `properties` -/
def ItemPropertyContainerBox.properties : Name (List Value) := ⟨"properties"⟩

/-- 8.11.14.2 -/
def ItemPropertyAssociationBox : Class where
  name := "ItemPropertyAssociationBox"
  parent := some ⟨"FullBox", [(none, (.code "ipma")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .less (.name "version") (.number 1)) [
        .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
        .field { kind := (.unsigned (.number 32)), name := "item_ID" }],
      .field { kind := (.unsigned (.number 8)), name := "association_count" },
      .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "association_count"))) (some (.two .plus (.name "j") (.number 1))) [
        .field { kind := (.unsigned (.number 1)), name := "essential" },
        .if_ (.two .bitAnd (.name "flags") (.number 1)) [
          .field { kind := (.unsigned (.number 15)), name := "property_index" }] [
          .field { kind := (.unsigned (.number 7)), name := "property_index" }]]]]

/-- `entry_count` -/
def ItemPropertyAssociationBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def ItemPropertyAssociationBox.i : Name (List Fields) := ⟨"i"⟩

/-- `item_ID` -/
def ItemPropertyAssociationBox.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `association_count` -/
def ItemPropertyAssociationBox.association_count : Name Nat := ⟨"association_count"⟩

/-- `j` -/
def ItemPropertyAssociationBox.j : Name (List Fields) := ⟨"j"⟩

/-- `essential` -/
def ItemPropertyAssociationBox.essential : Name Nat := ⟨"essential"⟩

/-- `property_index` -/
def ItemPropertyAssociationBox.property_index : Name Nat := ⟨"property_index"⟩

/-- 8.11.14.2 -/
def ItemPropertiesBox : Class where
  name := "ItemPropertiesBox"
  parent := some ⟨"Box", [(none, (.code "iprp"))]⟩
  body := [
    .field { kind := (.class_ ⟨"ItemPropertyContainerBox", []⟩), name := "property_container" },
    .field { kind := (.class_ ⟨"ItemPropertyAssociationBox", []⟩), name := "association", size := some none }]

/-- `property_container` -/
def ItemPropertiesBox.property_container : Name Value := ⟨"property_container"⟩

/-- `association` -/
def ItemPropertiesBox.association : Name (List Value) := ⟨"association"⟩

/-- 8.11.15.2 -/
def BrandProperty : Class where
  name := "BrandProperty"
  parent := some ⟨"GeneralTypeBox", [(none, (.code "brnd"))]⟩
  body := []

/-- 8.11.16.2 -/
def HandlerProperty : Class where
  name := "HandlerProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "hdlp")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "handler_type" }]

/-- `handler_type` -/
def HandlerProperty.handler_type : Name Nat := ⟨"handler_type"⟩

/-- 8.11.17.2 -/
def T35Item : Class where
  name := "T35Item"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "itu_t_t35_data", size := some none }]

/-- `itu_t_t35_data` -/
def T35Item.itu_t_t35_data : Name ByteArray := ⟨"itu_t_t35_data"⟩

/-- 8.12.2.2 -/
def PartitionEntry : Class where
  name := "PartitionEntry"
  parent := some ⟨"Box", [(none, (.code "paen"))]⟩
  body := [
    .field { kind := (.class_ ⟨"FilePartitionBox", []⟩), name := "blocks_and_symbols" },
    .field { kind := (.class_ ⟨"FECReservoirBox", []⟩), name := "FEC_symbol_locations", isOptional := true },
    .field { kind := (.class_ ⟨"FileReservoirBox", []⟩), name := "File_symbol_locations", isOptional := true }]

/-- `blocks_and_symbols` -/
def PartitionEntry.blocks_and_symbols : Name Value := ⟨"blocks_and_symbols"⟩

/-- `FEC_symbol_locations` -/
def PartitionEntry.FEC_symbol_locations : Name Value := ⟨"FEC_symbol_locations"⟩

/-- `File_symbol_locations` -/
def PartitionEntry.File_symbol_locations : Name Value := ⟨"File_symbol_locations"⟩

/-- 8.12.2.2 -/
def FDItemInformationBox : Class where
  name := "FDItemInformationBox"
  parent := some ⟨"FullBox", [(none, (.code "fiin")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "entry_count" },
    .field { kind := (.class_ ⟨"PartitionEntry", []⟩), name := "partition_entries", size := some (some (.name "entry_count")) },
    .field { kind := (.class_ ⟨"FDSessionGroupBox", []⟩), name := "session_info", isOptional := true },
    .field { kind := (.class_ ⟨"GroupIdToNameBox", []⟩), name := "group_id_to_name", isOptional := true }]

/-- `entry_count` -/
def FDItemInformationBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `partition_entries` -/
def FDItemInformationBox.partition_entries : Name (List Value) := ⟨"partition_entries"⟩

/-- `session_info` -/
def FDItemInformationBox.session_info : Name Value := ⟨"session_info"⟩

/-- `group_id_to_name` -/
def FDItemInformationBox.group_id_to_name : Name Value := ⟨"group_id_to_name"⟩

/-- 8.12.3.2 -/
def FilePartitionBox : Class where
  name := "FilePartitionBox"
  parent := some ⟨"FullBox", [(none, (.code "fpar")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
      .field { kind := (.unsigned (.number 32)), name := "item_ID" }],
    .field { kind := (.unsigned (.number 16)), name := "packet_payload_size" },
    .field { kind := (.unsigned (.number 8)), name := "reserved" },
    .field { kind := (.unsigned (.number 8)), name := "FEC_encoding_ID" },
    .field { kind := (.unsigned (.number 16)), name := "FEC_instance_ID" },
    .field { kind := (.unsigned (.number 16)), name := "max_source_block_length" },
    .field { kind := (.unsigned (.number 16)), name := "encoding_symbol_length" },
    .field { kind := (.unsigned (.number 16)), name := "max_number_of_encoding_symbols" },
    .field { kind := (.text "base64string"), name := "scheme_specific_info" },
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 16)), name := "entry_count" }] [
      .field { kind := (.unsigned (.number 32)), name := "entry_count" }],
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "block_count" },
      .field { kind := (.unsigned (.number 32)), name := "block_size" }]]

/-- `item_ID` -/
def FilePartitionBox.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `packet_payload_size` -/
def FilePartitionBox.packet_payload_size : Name Nat := ⟨"packet_payload_size"⟩

/-- `reserved` -/
def FilePartitionBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `FEC_encoding_ID` -/
def FilePartitionBox.FEC_encoding_ID : Name Nat := ⟨"FEC_encoding_ID"⟩

/-- `FEC_instance_ID` -/
def FilePartitionBox.FEC_instance_ID : Name Nat := ⟨"FEC_instance_ID"⟩

/-- `max_source_block_length` -/
def FilePartitionBox.max_source_block_length : Name Nat := ⟨"max_source_block_length"⟩

/-- `encoding_symbol_length` -/
def FilePartitionBox.encoding_symbol_length : Name Nat := ⟨"encoding_symbol_length"⟩

/-- `max_number_of_encoding_symbols` -/
def FilePartitionBox.max_number_of_encoding_symbols : Name Nat := ⟨"max_number_of_encoding_symbols"⟩

/-- `scheme_specific_info` -/
def FilePartitionBox.scheme_specific_info : Name ByteArray := ⟨"scheme_specific_info"⟩

/-- `entry_count` -/
def FilePartitionBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def FilePartitionBox.i : Name (List Fields) := ⟨"i"⟩

/-- `block_count` -/
def FilePartitionBox.block_count : Name Nat := ⟨"block_count"⟩

/-- `block_size` -/
def FilePartitionBox.block_size : Name Nat := ⟨"block_size"⟩

/-- 8.12.4.2 -/
def FECReservoirBox : Class where
  name := "FECReservoirBox"
  parent := some ⟨"FullBox", [(none, (.code "fecr")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 16)), name := "entry_count" }] [
      .field { kind := (.unsigned (.number 32)), name := "entry_count" }],
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .equal (.name "version") (.number 0)) [
        .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
        .field { kind := (.unsigned (.number 32)), name := "item_ID" }],
      .field { kind := (.unsigned (.number 32)), name := "symbol_count" }]]

/-- `entry_count` -/
def FECReservoirBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def FECReservoirBox.i : Name (List Fields) := ⟨"i"⟩

/-- `item_ID` -/
def FECReservoirBox.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `symbol_count` -/
def FECReservoirBox.symbol_count : Name Nat := ⟨"symbol_count"⟩

/-- 8.12.5.2 -/
def FDSessionGroupBox : Class where
  name := "FDSessionGroupBox"
  parent := some ⟨"Box", [(none, (.code "segr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "num_session_groups" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_session_groups"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "entry_count" },
      .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "entry_count"))) (some (.two .plus (.name "j") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "group_ID" }],
      .field { kind := (.unsigned (.number 16)), name := "num_channels_in_session_group" },
      .for_ "k" (some (.number 0)) (some (.two .less (.name "k") (.name "num_channels_in_session_group"))) (some (.two .plus (.name "k") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "hint_track_ID" }]]]

/-- `num_session_groups` -/
def FDSessionGroupBox.num_session_groups : Name Nat := ⟨"num_session_groups"⟩

/-- `i` -/
def FDSessionGroupBox.i : Name (List Fields) := ⟨"i"⟩

/-- `entry_count` -/
def FDSessionGroupBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `j` -/
def FDSessionGroupBox.j : Name (List Fields) := ⟨"j"⟩

/-- `group_ID` -/
def FDSessionGroupBox.group_ID : Name Nat := ⟨"group_ID"⟩

/-- `num_channels_in_session_group` -/
def FDSessionGroupBox.num_channels_in_session_group : Name Nat := ⟨"num_channels_in_session_group"⟩

/-- `k` -/
def FDSessionGroupBox.k : Name (List Fields) := ⟨"k"⟩

/-- `hint_track_ID` -/
def FDSessionGroupBox.hint_track_ID : Name Nat := ⟨"hint_track_ID"⟩

/-- 8.12.6.2 -/
def GroupIdToNameBox : Class where
  name := "GroupIdToNameBox"
  parent := some ⟨"FullBox", [(none, (.code "gitn")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "group_ID" },
      .field { kind := (.text "utf8string"), name := "group_name" }]]

/-- `entry_count` -/
def GroupIdToNameBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def GroupIdToNameBox.i : Name (List Fields) := ⟨"i"⟩

/-- `group_ID` -/
def GroupIdToNameBox.group_ID : Name Nat := ⟨"group_ID"⟩

/-- `group_name` -/
def GroupIdToNameBox.group_name : Name ByteArray := ⟨"group_name"⟩

/-- 8.12.7.2 -/
def FileReservoirBox : Class where
  name := "FileReservoirBox"
  parent := some ⟨"FullBox", [(none, (.code "fire")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 16)), name := "entry_count" }] [
      .field { kind := (.unsigned (.number 32)), name := "entry_count" }],
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .if_ (.two .equal (.name "version") (.number 0)) [
        .field { kind := (.unsigned (.number 16)), name := "item_ID" }] [
        .field { kind := (.unsigned (.number 32)), name := "item_ID" }],
      .field { kind := (.unsigned (.number 32)), name := "symbol_count" }]]

/-- `entry_count` -/
def FileReservoirBox.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def FileReservoirBox.i : Name (List Fields) := ⟨"i"⟩

/-- `item_ID` -/
def FileReservoirBox.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `symbol_count` -/
def FileReservoirBox.symbol_count : Name Nat := ⟨"symbol_count"⟩

/-- 8.13.3.2 -/
def SubTrackBox : Class where
  name := "SubTrackBox"
  parent := some ⟨"Box", [(none, (.code "strk"))]⟩
  body := []

/-- 8.13.4.2 -/
def SubTrackInformationBox : Class where
  name := "SubTrackInformationBox"
  parent := some ⟨"FullBox", [(none, (.code "stri")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 16)), name := "switch_group" },
    .field { kind := (.signed (.number 16)), name := "alternate_group" },
    .field { kind := (.unsigned (.number 32)), name := "sub_track_ID" },
    .field { kind := (.unsigned (.number 32)), name := "attribute_list", size := some none }]

/-- `switch_group` -/
def SubTrackInformationBox.switch_group : Name Int := ⟨"switch_group"⟩

/-- `alternate_group` -/
def SubTrackInformationBox.alternate_group : Name Int := ⟨"alternate_group"⟩

/-- `sub_track_ID` -/
def SubTrackInformationBox.sub_track_ID : Name Nat := ⟨"sub_track_ID"⟩

/-- `attribute_list` -/
def SubTrackInformationBox.attribute_list : Name (List Value) := ⟨"attribute_list"⟩

/-- 8.13.5.2 -/
def SubTrackDefinitionBox : Class where
  name := "SubTrackDefinitionBox"
  parent := some ⟨"Box", [(none, (.code "strd"))]⟩
  body := []

/-- 8.13.6.2 -/
def SubTrackSampleGroupBox : Class where
  name := "SubTrackSampleGroupBox"
  parent := some ⟨"FullBox", [(none, (.code "stsg")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "grouping_type" },
    .field { kind := (.unsigned (.number 16)), name := "item_count" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "item_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "group_description_index" }]]

/-- `grouping_type` -/
def SubTrackSampleGroupBox.grouping_type : Name Nat := ⟨"grouping_type"⟩

/-- `item_count` -/
def SubTrackSampleGroupBox.item_count : Name Nat := ⟨"item_count"⟩

/-- `i` -/
def SubTrackSampleGroupBox.i : Name (List Fields) := ⟨"i"⟩

/-- `group_description_index` -/
def SubTrackSampleGroupBox.group_description_index : Name Nat := ⟨"group_description_index"⟩

/-- 8.14.2.2 -/
def SegmentTypeBox : Class where
  name := "SegmentTypeBox"
  parent := some ⟨"GeneralTypeBox", [(none, (.code "styp"))]⟩
  body := []

/-- 8.14.3.2 -/
def SegmentIndexBox : Class where
  name := "SegmentIndexBox"
  parent := some ⟨"FullBox", [(none, (.code "sidx")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "reference_ID" },
    .field { kind := (.unsigned (.number 32)), name := "timescale" },
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 32)), name := "earliest_presentation_time" },
      .field { kind := (.unsigned (.number 32)), name := "first_offset" }] [
      .field { kind := (.unsigned (.number 64)), name := "earliest_presentation_time" },
      .field { kind := (.unsigned (.number 64)), name := "first_offset" }],
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.unsigned (.number 16)), name := "reference_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "reference_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 1)), name := "reference_type" },
      .field { kind := (.unsigned (.number 31)), name := "referenced_size" },
      .field { kind := (.unsigned (.number 32)), name := "subsegment_duration" },
      .field { kind := (.unsigned (.number 1)), name := "starts_with_SAP" },
      .field { kind := (.unsigned (.number 3)), name := "SAP_type" },
      .field { kind := (.unsigned (.number 28)), name := "SAP_delta_time" }]]

/-- `reference_ID` -/
def SegmentIndexBox.reference_ID : Name Nat := ⟨"reference_ID"⟩

/-- `timescale` -/
def SegmentIndexBox.timescale : Name Nat := ⟨"timescale"⟩

/-- `earliest_presentation_time` -/
def SegmentIndexBox.earliest_presentation_time : Name Nat := ⟨"earliest_presentation_time"⟩

/-- `first_offset` -/
def SegmentIndexBox.first_offset : Name Nat := ⟨"first_offset"⟩

/-- `reserved` -/
def SegmentIndexBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `reference_count` -/
def SegmentIndexBox.reference_count : Name Nat := ⟨"reference_count"⟩

/-- `i` -/
def SegmentIndexBox.i : Name (List Fields) := ⟨"i"⟩

/-- `reference_type` -/
def SegmentIndexBox.reference_type : Name Nat := ⟨"reference_type"⟩

/-- `referenced_size` -/
def SegmentIndexBox.referenced_size : Name Nat := ⟨"referenced_size"⟩

/-- `subsegment_duration` -/
def SegmentIndexBox.subsegment_duration : Name Nat := ⟨"subsegment_duration"⟩

/-- `starts_with_SAP` -/
def SegmentIndexBox.starts_with_SAP : Name Nat := ⟨"starts_with_SAP"⟩

/-- `SAP_type` -/
def SegmentIndexBox.SAP_type : Name Nat := ⟨"SAP_type"⟩

/-- `SAP_delta_time` -/
def SegmentIndexBox.SAP_delta_time : Name Nat := ⟨"SAP_delta_time"⟩

/-- 8.14.4.2 -/
def SubsegmentIndexBox : Class where
  name := "SubsegmentIndexBox"
  parent := some ⟨"FullBox", [(none, (.code "ssix")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "subsegment_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "subsegment_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "range_count" },
      .for_ "j" (some (.number 1)) (some (.two .atMost (.name "j") (.name "range_count"))) (some (.two .plus (.name "j") (.number 1))) [
        .field { kind := (.unsigned (.number 8)), name := "level" },
        .field { kind := (.unsigned (.number 24)), name := "range_size" }]]]

/-- `subsegment_count` -/
def SubsegmentIndexBox.subsegment_count : Name Nat := ⟨"subsegment_count"⟩

/-- `i` -/
def SubsegmentIndexBox.i : Name (List Fields) := ⟨"i"⟩

/-- `range_count` -/
def SubsegmentIndexBox.range_count : Name Nat := ⟨"range_count"⟩

/-- `j` -/
def SubsegmentIndexBox.j : Name (List Fields) := ⟨"j"⟩

/-- `level` -/
def SubsegmentIndexBox.level : Name Nat := ⟨"level"⟩

/-- `range_size` -/
def SubsegmentIndexBox.range_size : Name Nat := ⟨"range_size"⟩

/-- 8.14.5.2 -/
def ProducerReferenceTimeBox : Class where
  name := "ProducerReferenceTimeBox"
  parent := some ⟨"FullBox", [(none, (.code "prft")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "reference_track_ID" },
    .field { kind := (.unsigned (.number 64)), name := "ntp_timestamp" },
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 32)), name := "media_time" }] [
      .field { kind := (.unsigned (.number 64)), name := "media_time" }]]

/-- `reference_track_ID` -/
def ProducerReferenceTimeBox.reference_track_ID : Name Nat := ⟨"reference_track_ID"⟩

/-- `ntp_timestamp` -/
def ProducerReferenceTimeBox.ntp_timestamp : Name Nat := ⟨"ntp_timestamp"⟩

/-- `media_time` -/
def ProducerReferenceTimeBox.media_time : Name Nat := ⟨"media_time"⟩

/-- 8.15.2.2 -/
def GroupsListBox : Class where
  name := "GroupsListBox"
  parent := some ⟨"Box", [(none, (.code "grpl"))]⟩
  body := []

/-- 8.15.3.2 -/
def EntityToGroupBox : Class where
  name := "EntityToGroupBox"
  parameters := ["grouping_type", "version", "flags"]
  parent := some ⟨"FullBox", [(none, (.name "grouping_type")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "group_id" },
    .field { kind := (.unsigned (.number 32)), name := "num_entities_in_group" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_entities_in_group"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "entity_id" }]]

/-- `group_id` -/
def EntityToGroupBox.group_id : Name Nat := ⟨"group_id"⟩

/-- `num_entities_in_group` -/
def EntityToGroupBox.num_entities_in_group : Name Nat := ⟨"num_entities_in_group"⟩

/-- `i` -/
def EntityToGroupBox.i : Name (List Fields) := ⟨"i"⟩

/-- `entity_id` -/
def EntityToGroupBox.entity_id : Name Nat := ⟨"entity_id"⟩

/-- 8.15.4.1.2 -/
def PreselectionGroupBox : Class where
  name := "PreselectionGroupBox"
  parent := some ⟨"EntityToGroupBox", [(none, (.code "prsl")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .bitAnd (.name "flags") (.name "preselection_tag_present")) [
      .field { kind := (.text "utf8string"), name := "preselection_tag" }] [],
    .if_ (.two .bitAnd (.name "flags") (.name "selection_priority_present")) [
      .field { kind := (.unsigned (.number 8)), name := "selection_priority" }] [],
    .if_ (.two .bitAnd (.name "flags") (.name "interleaving_tag_present")) [
      .field { kind := (.text "utf8string"), name := "interleaving_tag" }] [],
    .field { kind := (.class_ ⟨"Box", []⟩), name := "boxes", size := some none }]

/-- `preselection_tag` -/
def PreselectionGroupBox.preselection_tag : Name ByteArray := ⟨"preselection_tag"⟩

/-- `selection_priority` -/
def PreselectionGroupBox.selection_priority : Name Nat := ⟨"selection_priority"⟩

/-- `interleaving_tag` -/
def PreselectionGroupBox.interleaving_tag : Name ByteArray := ⟨"interleaving_tag"⟩

/-- `boxes` -/
def PreselectionGroupBox.boxes : Name (List Value) := ⟨"boxes"⟩

/-- 8.16.3 -/
def CompressedBox : Class where
  name := "CompressedBox"
  parameters := ["box_type", "replacement_type"]
  parent := some ⟨"Box", [(none, (.name "box_type"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "compressed_data", size := some none }]

/-- `compressed_data` -/
def CompressedBox.compressed_data : Name ByteArray := ⟨"compressed_data"⟩

/-- 8.16.5.2 -/
def OriginalFileTypeBox : Class where
  name := "OriginalFileTypeBox"
  parent := some ⟨"Box", [(none, (.code "otyp"))]⟩
  body := []

/-- 8.16.6.2 -/
def CompressedMovieBox : Class where
  name := "CompressedMovieBox"
  parent := some ⟨"CompressedBox", [(none, (.code "!mov")), (none, (.code "moov"))]⟩
  body := []

/-- 8.16.7.2 -/
def CompressedMovieFragmentBox : Class where
  name := "CompressedMovieFragmentBox"
  parent := some ⟨"CompressedBox", [(none, (.code "!mof")), (none, (.code "moof"))]⟩
  body := []

/-- 8.16.8.2 -/
def CompressedSegmentIndexBox : Class where
  name := "CompressedSegmentIndexBox"
  parent := some ⟨"CompressedBox", [(none, (.code "!six")), (none, (.code "sidx"))]⟩
  body := []

/-- 8.16.9.2 -/
def CompressedSubsegmentIndexBox : Class where
  name := "CompressedSubsegmentIndexBox"
  parent := some ⟨"CompressedBox", [(none, (.code "!ssx")), (none, (.code "ssix"))]⟩
  body := []

/-- 9.1.2.1 -/
def RtpHintSampleEntry : Class where
  name := "RtpHintSampleEntry"
  parent := some ⟨"HintSampleEntry", [(none, (.code "rtp "))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "hinttrackversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "highestcompatibleversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 32)), name := "maxpacketsize" }]

/-- `hinttrackversion` -/
def RtpHintSampleEntry.hinttrackversion : Name Nat := ⟨"hinttrackversion"⟩

/-- `highestcompatibleversion` -/
def RtpHintSampleEntry.highestcompatibleversion : Name Nat := ⟨"highestcompatibleversion"⟩

/-- `maxpacketsize` -/
def RtpHintSampleEntry.maxpacketsize : Name Nat := ⟨"maxpacketsize"⟩

/-- 9.1.2.1 -/
def timescaleentry : Class where
  name := "timescaleentry"
  parent := some ⟨"Box", [(none, (.code "tims"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "timescale" }]

/-- `timescale` -/
def timescaleentry.timescale : Name Nat := ⟨"timescale"⟩

/-- 9.1.2.1 -/
def timeoffset : Class where
  name := "timeoffset"
  parent := some ⟨"Box", [(none, (.code "tsro"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "offset" }]

/-- `offset` -/
def timeoffset.offset : Name Int := ⟨"offset"⟩

/-- 9.1.2.1 -/
def sequenceoffset : Class where
  name := "sequenceoffset"
  parent := some ⟨"Box", [(none, (.code "snro"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "offset" }]

/-- `offset` -/
def sequenceoffset.offset : Name Int := ⟨"offset"⟩

/-- 9.1.2.1 -/
def SrtpHintSampleEntry : Class where
  name := "SrtpHintSampleEntry"
  parent := some ⟨"HintSampleEntry", [(none, (.code "srtp"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "hinttrackversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "highestcompatibleversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 32)), name := "maxpacketsize" }]

/-- `hinttrackversion` -/
def SrtpHintSampleEntry.hinttrackversion : Name Nat := ⟨"hinttrackversion"⟩

/-- `highestcompatibleversion` -/
def SrtpHintSampleEntry.highestcompatibleversion : Name Nat := ⟨"highestcompatibleversion"⟩

/-- `maxpacketsize` -/
def SrtpHintSampleEntry.maxpacketsize : Name Nat := ⟨"maxpacketsize"⟩

/-- 9.1.2.2 -/
def SRTPProcessBox : Class where
  name := "SRTPProcessBox"
  parent := some ⟨"FullBox", [(none, (.code "srpp")), (none, (.name "version")), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "encryption_algorithm_rtp" },
    .field { kind := (.unsigned (.number 32)), name := "encryption_algorithm_rtcp" },
    .field { kind := (.unsigned (.number 32)), name := "integrity_algorithm_rtp" },
    .field { kind := (.unsigned (.number 32)), name := "integrity_algorithm_rtcp" },
    .field { kind := (.class_ ⟨"SchemeTypeBox", []⟩), name := "scheme_type_box" },
    .field { kind := (.class_ ⟨"SchemeInformationBox", []⟩), name := "info" }]

/-- `encryption_algorithm_rtp` -/
def SRTPProcessBox.encryption_algorithm_rtp : Name Nat := ⟨"encryption_algorithm_rtp"⟩

/-- `encryption_algorithm_rtcp` -/
def SRTPProcessBox.encryption_algorithm_rtcp : Name Nat := ⟨"encryption_algorithm_rtcp"⟩

/-- `integrity_algorithm_rtp` -/
def SRTPProcessBox.integrity_algorithm_rtp : Name Nat := ⟨"integrity_algorithm_rtp"⟩

/-- `integrity_algorithm_rtcp` -/
def SRTPProcessBox.integrity_algorithm_rtcp : Name Nat := ⟨"integrity_algorithm_rtcp"⟩

/-- `scheme_type_box` -/
def SRTPProcessBox.scheme_type_box : Name Value := ⟨"scheme_type_box"⟩

/-- `info` -/
def SRTPProcessBox.info : Name Value := ⟨"info"⟩

/-- 9.1.3.1 -/
def RTPsample : Class where
  name := "RTPsample"
  body := [
    .field { kind := (.unsigned (.number 16)), name := "packetcount" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.class_ ⟨"RTPpacket", []⟩), name := "packets", size := some (some (.name "packetcount")) },
    .field { kind := (.unsigned (.number 8)), name := "extradata", size := some none }]

/-- `packetcount` -/
def RTPsample.packetcount : Name Nat := ⟨"packetcount"⟩

/-- `reserved` -/
def RTPsample.reserved : Name Nat := ⟨"reserved"⟩

/-- `packets` -/
def RTPsample.packets : Name (List Value) := ⟨"packets"⟩

/-- `extradata` -/
def RTPsample.extradata : Name ByteArray := ⟨"extradata"⟩

/-- 9.1.3.2 -/
def RTPpacket : Class where
  name := "RTPpacket"
  body := [
    .field { kind := (.signed (.number 32)), name := "relative_time" },
    .field { kind := (.unsigned (.number 2)), name := "RTP_version" },
    .field { kind := (.unsigned (.number 1)), name := "P_bit" },
    .field { kind := (.unsigned (.number 1)), name := "X_bit" },
    .field { kind := (.unsigned (.number 4)), name := "CSRC_count" },
    .field { kind := (.unsigned (.number 1)), name := "M_bit" },
    .field { kind := (.unsigned (.number 7)), name := "payload_type" },
    .field { kind := (.unsigned (.number 16)), name := "RTPsequenceseed" },
    .field { kind := (.unsigned (.number 13)), name := "reserved" },
    .field { kind := (.unsigned (.number 1)), name := "extra_flag" },
    .field { kind := (.unsigned (.number 1)), name := "bframe_flag" },
    .field { kind := (.unsigned (.number 1)), name := "repeat_flag" },
    .field { kind := (.unsigned (.number 16)), name := "entrycount" },
    .if_ (.name "extra_flag") [
      .field { kind := (.unsigned (.number 32)), name := "extra_information_length" },
      .field { kind := (.class_ ⟨"box", []⟩), name := "extra_data_tlv", size := some none }] [],
    .field { kind := (.class_ ⟨"dataentry", []⟩), name := "constructors", size := some (some (.name "entrycount")) }]

/-- `relative_time` -/
def RTPpacket.relative_time : Name Int := ⟨"relative_time"⟩

/-- `RTP_version` -/
def RTPpacket.RTP_version : Name Nat := ⟨"RTP_version"⟩

/-- `P_bit` -/
def RTPpacket.P_bit : Name Nat := ⟨"P_bit"⟩

/-- `X_bit` -/
def RTPpacket.X_bit : Name Nat := ⟨"X_bit"⟩

/-- `CSRC_count` -/
def RTPpacket.CSRC_count : Name Nat := ⟨"CSRC_count"⟩

/-- `M_bit` -/
def RTPpacket.M_bit : Name Nat := ⟨"M_bit"⟩

/-- `payload_type` -/
def RTPpacket.payload_type : Name Nat := ⟨"payload_type"⟩

/-- `RTPsequenceseed` -/
def RTPpacket.RTPsequenceseed : Name Nat := ⟨"RTPsequenceseed"⟩

/-- `reserved` -/
def RTPpacket.reserved : Name Nat := ⟨"reserved"⟩

/-- `extra_flag` -/
def RTPpacket.extra_flag : Name Nat := ⟨"extra_flag"⟩

/-- `bframe_flag` -/
def RTPpacket.bframe_flag : Name Nat := ⟨"bframe_flag"⟩

/-- `repeat_flag` -/
def RTPpacket.repeat_flag : Name Nat := ⟨"repeat_flag"⟩

/-- `entrycount` -/
def RTPpacket.entrycount : Name Nat := ⟨"entrycount"⟩

/-- `extra_information_length` -/
def RTPpacket.extra_information_length : Name Nat := ⟨"extra_information_length"⟩

/-- `extra_data_tlv` -/
def RTPpacket.extra_data_tlv : Name (List Value) := ⟨"extra_data_tlv"⟩

/-- `constructors` -/
def RTPpacket.constructors : Name (List Value) := ⟨"constructors"⟩

/-- 9.1.3.3 -/
def RTPconstructor : Class where
  name := "RTPconstructor"
  parameters := ["type"]
  body := [
    .field { kind := (.unsigned (.number 8)), name := "constructor_type", value := some (.name "type") }]

/-- `constructor_type` -/
def RTPconstructor.constructor_type : Name Nat := ⟨"constructor_type"⟩

/-- 9.1.3.3 -/
def RTPnoopconstructor : Class where
  name := "RTPnoopconstructor"
  parent := some ⟨"RTPconstructor", [(none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "pad", size := some (some (.number 15)) }]

/-- `pad` -/
def RTPnoopconstructor.pad : Name ByteArray := ⟨"pad"⟩

/-- 9.1.3.3 -/
def RTPimmediateconstructor : Class where
  name := "RTPimmediateconstructor"
  parent := some ⟨"RTPconstructor", [(none, (.number 1))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "count" },
    .field { kind := (.unsigned (.number 8)), name := "data", size := some (some (.name "count")) },
    .field { kind := (.unsigned (.number 8)), name := "pad", size := some (some (.two .minus (.number 14) (.name "count"))) }]

/-- `count` -/
def RTPimmediateconstructor.count : Name Nat := ⟨"count"⟩

/-- `data` -/
def RTPimmediateconstructor.data : Name ByteArray := ⟨"data"⟩

/-- `pad` -/
def RTPimmediateconstructor.pad : Name ByteArray := ⟨"pad"⟩

/-- 9.1.3.3 -/
def RTPsampleconstructor : Class where
  name := "RTPsampleconstructor"
  parent := some ⟨"RTPconstructor", [(none, (.number 2))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "trackrefindex" },
    .field { kind := (.unsigned (.number 16)), name := "length" },
    .field { kind := (.unsigned (.number 32)), name := "samplenumber" },
    .field { kind := (.unsigned (.number 32)), name := "sampleoffset" },
    .field { kind := (.unsigned (.number 16)), name := "bytesperblock", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "samplesperblock", value := some (.number 1) }]

/-- `trackrefindex` -/
def RTPsampleconstructor.trackrefindex : Name Int := ⟨"trackrefindex"⟩

/-- `length` -/
def RTPsampleconstructor.length : Name Nat := ⟨"length"⟩

/-- `samplenumber` -/
def RTPsampleconstructor.samplenumber : Name Nat := ⟨"samplenumber"⟩

/-- `sampleoffset` -/
def RTPsampleconstructor.sampleoffset : Name Nat := ⟨"sampleoffset"⟩

/-- `bytesperblock` -/
def RTPsampleconstructor.bytesperblock : Name Nat := ⟨"bytesperblock"⟩

/-- `samplesperblock` -/
def RTPsampleconstructor.samplesperblock : Name Nat := ⟨"samplesperblock"⟩

/-- 9.1.3.3 -/
def RTPsampledescriptionconstructor : Class where
  name := "RTPsampledescriptionconstructor"
  parent := some ⟨"RTPconstructor", [(none, (.number 3))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "trackrefindex" },
    .field { kind := (.unsigned (.number 16)), name := "length" },
    .field { kind := (.unsigned (.number 32)), name := "sampledescriptionindex" },
    .field { kind := (.unsigned (.number 32)), name := "sampledescriptionoffset" },
    .field { kind := (.unsigned (.number 32)), name := "reserved" }]

/-- `trackrefindex` -/
def RTPsampledescriptionconstructor.trackrefindex : Name Int := ⟨"trackrefindex"⟩

/-- `length` -/
def RTPsampledescriptionconstructor.length : Name Nat := ⟨"length"⟩

/-- `sampledescriptionindex` -/
def RTPsampledescriptionconstructor.sampledescriptionindex : Name Nat := ⟨"sampledescriptionindex"⟩

/-- `sampledescriptionoffset` -/
def RTPsampledescriptionconstructor.sampledescriptionoffset : Name Nat := ⟨"sampledescriptionoffset"⟩

/-- `reserved` -/
def RTPsampledescriptionconstructor.reserved : Name Nat := ⟨"reserved"⟩

/-- 9.1.4.2 -/
def moviehintinformation : Class where
  name := "moviehintinformation"
  parent := some ⟨"Box", [(none, (.code "hnti"))]⟩
  body := []

/-- 9.1.4.2 -/
def rtpmoviehintinformation : Class where
  name := "rtpmoviehintinformation"
  parent := some ⟨"Box", [(none, (.code "rtp "))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "descriptionformat", size := some (some (.number 4)), value := some (.code "sdp ") },
    .field { kind := (.unsigned (.number 8)), name := "sdptext", size := some none }]

/-- `descriptionformat` -/
def rtpmoviehintinformation.descriptionformat : Name ByteArray := ⟨"descriptionformat"⟩

/-- `sdptext` -/
def rtpmoviehintinformation.sdptext : Name ByteArray := ⟨"sdptext"⟩

/-- 9.1.4.3 -/
def trackhintinformation : Class where
  name := "trackhintinformation"
  parent := some ⟨"Box", [(none, (.code "hnti"))]⟩
  body := []

/-- 9.1.4.3 -/
def rtptracksdphintinformation : Class where
  name := "rtptracksdphintinformation"
  parent := some ⟨"Box", [(none, (.code "sdp "))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "sdptext", size := some none }]

/-- `sdptext` -/
def rtptracksdphintinformation.sdptext : Name ByteArray := ⟨"sdptext"⟩

/-- 9.1.5 -/
def hintstatisticsbox : Class where
  name := "hintstatisticsbox"
  parent := some ⟨"Box", [(none, (.code "hinf"))]⟩
  body := []

/-- 9.1.5 -/
def hintBytesSent_trpy : Class where
  name := "hintBytesSent"
  parent := some ⟨"Box", [(none, (.code "trpy"))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "bytessent" }]

/-- `bytessent` -/
def hintBytesSent_trpy.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintPacketsSent_nump : Class where
  name := "hintPacketsSent"
  parent := some ⟨"Box", [(none, (.code "nump"))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "packetssent" }]

/-- `packetssent` -/
def hintPacketsSent_nump.packetssent : Name Nat := ⟨"packetssent"⟩

/-- 9.1.5 -/
def hintBytesSent_tpyl : Class where
  name := "hintBytesSent"
  parent := some ⟨"Box", [(none, (.code "tpyl"))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "bytessent" }]

/-- `bytessent` -/
def hintBytesSent_tpyl.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintBytesSent_totl : Class where
  name := "hintBytesSent"
  parent := some ⟨"Box", [(none, (.code "totl"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "bytessent" }]

/-- `bytessent` -/
def hintBytesSent_totl.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintPacketsSent_npck : Class where
  name := "hintPacketsSent"
  parent := some ⟨"Box", [(none, (.code "npck"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "packetssent" }]

/-- `packetssent` -/
def hintPacketsSent_npck.packetssent : Name Nat := ⟨"packetssent"⟩

/-- 9.1.5 -/
def hintBytesSent_tpay : Class where
  name := "hintBytesSent"
  parent := some ⟨"Box", [(none, (.code "tpay"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "bytessent" }]

/-- `bytessent` -/
def hintBytesSent_tpay.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintmaxrate : Class where
  name := "hintmaxrate"
  parent := some ⟨"Box", [(none, (.code "maxr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "period" },
    .field { kind := (.unsigned (.number 32)), name := "bytes" }]

/-- `period` -/
def hintmaxrate.period : Name Nat := ⟨"period"⟩

/-- `bytes` -/
def hintmaxrate.bytes : Name Nat := ⟨"bytes"⟩

/-- 9.1.5 -/
def hintmediaBytesSent : Class where
  name := "hintmediaBytesSent"
  parent := some ⟨"Box", [(none, (.code "dmed"))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "bytessent" }]

/-- `bytessent` -/
def hintmediaBytesSent.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintimmediateBytesSent : Class where
  name := "hintimmediateBytesSent"
  parent := some ⟨"Box", [(none, (.code "dimm"))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "bytessent" }]

/-- `bytessent` -/
def hintimmediateBytesSent.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintrepeatedBytesSent : Class where
  name := "hintrepeatedBytesSent"
  parent := some ⟨"Box", [(none, (.code "drep"))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "bytessent" }]

/-- `bytessent` -/
def hintrepeatedBytesSent.bytessent : Name Nat := ⟨"bytessent"⟩

/-- 9.1.5 -/
def hintminrelativetime : Class where
  name := "hintminrelativetime"
  parent := some ⟨"Box", [(none, (.code "tmin"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "time" }]

/-- `time` -/
def hintminrelativetime.time : Name Int := ⟨"time"⟩

/-- 9.1.5 -/
def hintmaxrelativetime : Class where
  name := "hintmaxrelativetime"
  parent := some ⟨"Box", [(none, (.code "tmax"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "time" }]

/-- `time` -/
def hintmaxrelativetime.time : Name Int := ⟨"time"⟩

/-- 9.1.5 -/
def hintlargestpacket : Class where
  name := "hintlargestpacket"
  parent := some ⟨"Box", [(none, (.code "pmax"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "bytes" }]

/-- `bytes` -/
def hintlargestpacket.bytes : Name Nat := ⟨"bytes"⟩

/-- 9.1.5 -/
def hintlongestpacket : Class where
  name := "hintlongestpacket"
  parent := some ⟨"Box", [(none, (.code "dmax"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "time" }]

/-- `time` -/
def hintlongestpacket.time : Name Nat := ⟨"time"⟩

/-- 9.1.5 -/
def hintpayloadID : Class where
  name := "hintpayloadID"
  parent := some ⟨"Box", [(none, (.code "payt"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "payloadID" },
    .field { kind := (.unsigned (.number 8)), name := "count" },
    .field { kind := (.unsigned (.number 8)), name := "rtpmap_string", size := some (some (.name "count")) }]

/-- `payloadID` -/
def hintpayloadID.payloadID : Name Nat := ⟨"payloadID"⟩

/-- `count` -/
def hintpayloadID.count : Name Nat := ⟨"count"⟩

/-- `rtpmap_string` -/
def hintpayloadID.rtpmap_string : Name ByteArray := ⟨"rtpmap_string"⟩

/-- 9.2.3.2 -/
def FDHintSampleEntry : Class where
  name := "FDHintSampleEntry"
  parent := some ⟨"HintSampleEntry", [(none, (.code "fdp "))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "hinttrackversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "highestcompatibleversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "partition_entry_ID" },
    .field { kind := (.unsigned (.number 16)), name := "FEC_overhead" }]

/-- `hinttrackversion` -/
def FDHintSampleEntry.hinttrackversion : Name Nat := ⟨"hinttrackversion"⟩

/-- `highestcompatibleversion` -/
def FDHintSampleEntry.highestcompatibleversion : Name Nat := ⟨"highestcompatibleversion"⟩

/-- `partition_entry_ID` -/
def FDHintSampleEntry.partition_entry_ID : Name Nat := ⟨"partition_entry_ID"⟩

/-- `FEC_overhead` -/
def FDHintSampleEntry.FEC_overhead : Name Nat := ⟨"FEC_overhead"⟩

/-- 9.2.4.1 -/
def FDsample : Class where
  name := "FDsample"
  parent := some ⟨"Box", [(none, (.code "fdsa"))]⟩
  body := [
    .field { kind := (.class_ ⟨"FDPacketBox", []⟩), name := "packetbox", size := some none },
    .field { kind := (.class_ ⟨"ExtraDataBox", []⟩), name := "extradata", isOptional := true }]

/-- `packetbox` -/
def FDsample.packetbox : Name (List Value) := ⟨"packetbox"⟩

/-- `extradata` -/
def FDsample.extradata : Name Value := ⟨"extradata"⟩

/-- 9.2.4.2 -/
def FDpacketBox : Class where
  name := "FDpacketBox"
  parent := some ⟨"Box", [(none, (.code "fdpa"))]⟩
  body := [
    .field { kind := (.class_ ⟨"LCTheaderTemplate", []⟩), name := "LCT_header_info" },
    .field { kind := (.unsigned (.number 16)), name := "entrycount1" },
    .field { kind := (.class_ ⟨"LCTheaderExtension", []⟩), name := "header_extension_constructors", size := some (some (.name "entrycount1")) },
    .field { kind := (.unsigned (.number 16)), name := "entrycount2" },
    .field { kind := (.class_ ⟨"dataentry", []⟩), name := "packet_constructors", size := some (some (.name "entrycount2")) }]

/-- `LCT_header_info` -/
def FDpacketBox.LCT_header_info : Name Value := ⟨"LCT_header_info"⟩

/-- `entrycount1` -/
def FDpacketBox.entrycount1 : Name Nat := ⟨"entrycount1"⟩

/-- `header_extension_constructors` -/
def FDpacketBox.header_extension_constructors : Name (List Value) := ⟨"header_extension_constructors"⟩

/-- `entrycount2` -/
def FDpacketBox.entrycount2 : Name Nat := ⟨"entrycount2"⟩

/-- `packet_constructors` -/
def FDpacketBox.packet_constructors : Name (List Value) := ⟨"packet_constructors"⟩

/-- 9.2.4.3 -/
def LCTheaderTemplate : Class where
  name := "LCTheaderTemplate"
  body := [
    .field { kind := (.unsigned (.number 1)), name := "sender_current_time_present" },
    .field { kind := (.unsigned (.number 1)), name := "expected_residual_time_present" },
    .field { kind := (.unsigned (.number 1)), name := "session_close_bit" },
    .field { kind := (.unsigned (.number 1)), name := "object_close_bit" },
    .field { kind := (.unsigned (.number 4)), name := "reserved" },
    .field { kind := (.unsigned (.number 16)), name := "transport_object_identifier" }]

/-- `sender_current_time_present` -/
def LCTheaderTemplate.sender_current_time_present : Name Nat := ⟨"sender_current_time_present"⟩

/-- `expected_residual_time_present` -/
def LCTheaderTemplate.expected_residual_time_present : Name Nat := ⟨"expected_residual_time_present"⟩

/-- `session_close_bit` -/
def LCTheaderTemplate.session_close_bit : Name Nat := ⟨"session_close_bit"⟩

/-- `object_close_bit` -/
def LCTheaderTemplate.object_close_bit : Name Nat := ⟨"object_close_bit"⟩

/-- `reserved` -/
def LCTheaderTemplate.reserved : Name Nat := ⟨"reserved"⟩

/-- `transport_object_identifier` -/
def LCTheaderTemplate.transport_object_identifier : Name Nat := ⟨"transport_object_identifier"⟩

/-- 9.2.4.4 -/
def LCTheaderextension : Class where
  name := "LCTheaderextension"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "header_extension_type" },
    .if_ (.two .more (.name "header_extension_type") (.number 127)) [
      .field { kind := (.unsigned (.number 8)), name := "content", size := some (some (.number 3)) }] [
      .field { kind := (.unsigned (.number 8)), name := "length" },
      .if_ (.two .more (.name "length") (.number 0)) [
        .field { kind := (.unsigned (.number 8)), name := "content", size := some (some (.two .minus (.two .times (.name "length") (.number 4)) (.number 2))) }] []]]

/-- `header_extension_type` -/
def LCTheaderextension.header_extension_type : Name Nat := ⟨"header_extension_type"⟩

/-- `content` -/
def LCTheaderextension.content : Name ByteArray := ⟨"content"⟩

/-- `length` -/
def LCTheaderextension.length : Name Nat := ⟨"length"⟩

/-- 9.2.4.5 -/
def FDconstructor : Class where
  name := "FDconstructor"
  parameters := ["type"]
  body := [
    .field { kind := (.unsigned (.number 8)), name := "constructor_type", value := some (.name "type") }]

/-- `constructor_type` -/
def FDconstructor.constructor_type : Name Nat := ⟨"constructor_type"⟩

/-- 9.2.4.5 -/
def FDnoopconstructor : Class where
  name := "FDnoopconstructor"
  parent := some ⟨"FDconstructor", [(none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "pad", size := some (some (.number 15)) }]

/-- `pad` -/
def FDnoopconstructor.pad : Name ByteArray := ⟨"pad"⟩

/-- 9.2.4.5 -/
def FDimmediateconstructor : Class where
  name := "FDimmediateconstructor"
  parent := some ⟨"FDconstructor", [(none, (.number 1))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "count" },
    .field { kind := (.unsigned (.number 8)), name := "data", size := some (some (.name "count")) },
    .field { kind := (.unsigned (.number 8)), name := "pad", size := some (some (.two .minus (.number 14) (.name "count"))) }]

/-- `count` -/
def FDimmediateconstructor.count : Name Nat := ⟨"count"⟩

/-- `data` -/
def FDimmediateconstructor.data : Name ByteArray := ⟨"data"⟩

/-- `pad` -/
def FDimmediateconstructor.pad : Name ByteArray := ⟨"pad"⟩

/-- 9.2.4.5 -/
def FDsampleconstructor : Class where
  name := "FDsampleconstructor"
  parent := some ⟨"FDconstructor", [(none, (.number 2))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "trackrefindex" },
    .field { kind := (.unsigned (.number 16)), name := "length" },
    .field { kind := (.unsigned (.number 32)), name := "samplenumber" },
    .field { kind := (.unsigned (.number 32)), name := "sampleoffset" },
    .field { kind := (.unsigned (.number 16)), name := "bytesperblock", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "samplesperblock", value := some (.number 1) }]

/-- `trackrefindex` -/
def FDsampleconstructor.trackrefindex : Name Int := ⟨"trackrefindex"⟩

/-- `length` -/
def FDsampleconstructor.length : Name Nat := ⟨"length"⟩

/-- `samplenumber` -/
def FDsampleconstructor.samplenumber : Name Nat := ⟨"samplenumber"⟩

/-- `sampleoffset` -/
def FDsampleconstructor.sampleoffset : Name Nat := ⟨"sampleoffset"⟩

/-- `bytesperblock` -/
def FDsampleconstructor.bytesperblock : Name Nat := ⟨"bytesperblock"⟩

/-- `samplesperblock` -/
def FDsampleconstructor.samplesperblock : Name Nat := ⟨"samplesperblock"⟩

/-- 9.2.4.5 -/
def FDitemconstructor : Class where
  name := "FDitemconstructor"
  parent := some ⟨"FDconstructor", [(none, (.number 3))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "item_ID" },
    .field { kind := (.unsigned (.number 16)), name := "extent_index" },
    .field { kind := (.unsigned (.number 64)), name := "data_offset" },
    .field { kind := (.unsigned (.number 24)), name := "data_length" }]

/-- `item_ID` -/
def FDitemconstructor.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `extent_index` -/
def FDitemconstructor.extent_index : Name Nat := ⟨"extent_index"⟩

/-- `data_offset` -/
def FDitemconstructor.data_offset : Name Nat := ⟨"data_offset"⟩

/-- `data_length` -/
def FDitemconstructor.data_length : Name Nat := ⟨"data_length"⟩

/-- 9.2.4.5 -/
def FDitemconstructorLarge : Class where
  name := "FDitemconstructorLarge"
  parent := some ⟨"FDconstructor", [(none, (.number 5))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "item_ID" },
    .field { kind := (.unsigned (.number 32)), name := "extent_index" },
    .field { kind := (.unsigned (.number 64)), name := "data_offset" },
    .field { kind := (.unsigned (.number 24)), name := "data_length" }]

/-- `item_ID` -/
def FDitemconstructorLarge.item_ID : Name Nat := ⟨"item_ID"⟩

/-- `extent_index` -/
def FDitemconstructorLarge.extent_index : Name Nat := ⟨"extent_index"⟩

/-- `data_offset` -/
def FDitemconstructorLarge.data_offset : Name Nat := ⟨"data_offset"⟩

/-- `data_length` -/
def FDitemconstructorLarge.data_length : Name Nat := ⟨"data_length"⟩

/-- 9.2.4.5 -/
def FDxmlboxconstructor : Class where
  name := "FDxmlboxconstructor"
  parent := some ⟨"FDconstructor", [(none, (.number 4))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "data_offset" },
    .field { kind := (.unsigned (.number 32)), name := "data_length" },
    .field { kind := (.unsigned (.number 24)), name := "reserved" }]

/-- `data_offset` -/
def FDxmlboxconstructor.data_offset : Name Nat := ⟨"data_offset"⟩

/-- `data_length` -/
def FDxmlboxconstructor.data_length : Name Nat := ⟨"data_length"⟩

/-- `reserved` -/
def FDxmlboxconstructor.reserved : Name Nat := ⟨"reserved"⟩

/-- 9.2.4.6 -/
def ExtraDataBox : Class where
  name := "ExtraDataBox"
  parent := some ⟨"Box", [(none, (.code "extr"))]⟩
  body := [
    .field { kind := (.class_ ⟨"FECInformationBox", []⟩), name := "feci" },
    .field { kind := (.unsigned (.number 8)), name := "extradata", size := some none }]

/-- `feci` -/
def ExtraDataBox.feci : Name Value := ⟨"feci"⟩

/-- `extradata` -/
def ExtraDataBox.extradata : Name ByteArray := ⟨"extradata"⟩

/-- 9.2.4.7.2 -/
def FECInformationBox : Class where
  name := "FECInformationBox"
  parent := some ⟨"Box", [(none, (.code "feci"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "FEC_encoding_ID" },
    .field { kind := (.unsigned (.number 16)), name := "FEC_instance_ID" },
    .field { kind := (.unsigned (.number 16)), name := "source_block_number" },
    .field { kind := (.unsigned (.number 16)), name := "encoding_symbol_ID" }]

/-- `FEC_encoding_ID` -/
def FECInformationBox.FEC_encoding_ID : Name Nat := ⟨"FEC_encoding_ID"⟩

/-- `FEC_instance_ID` -/
def FECInformationBox.FEC_instance_ID : Name Nat := ⟨"FEC_instance_ID"⟩

/-- `source_block_number` -/
def FECInformationBox.source_block_number : Name Nat := ⟨"source_block_number"⟩

/-- `encoding_symbol_ID` -/
def FECInformationBox.encoding_symbol_ID : Name Nat := ⟨"encoding_symbol_ID"⟩

/-- 9.3.3.2 -/
def MPEG2TSReceptionSampleEntry : Class where
  name := "MPEG2TSReceptionSampleEntry"
  parent := some ⟨"MPEG2TSSampleEntry", [(none, (.code "rm2t"))]⟩
  body := []

/-- 9.3.3.2 -/
def MPEG2TSServerSampleEntry : Class where
  name := "MPEG2TSServerSampleEntry"
  parent := some ⟨"MPEG2TSSampleEntry", [(none, (.code "sm2t"))]⟩
  body := []

/-- 9.3.3.2 -/
def MPEG2TSSampleEntry : Class where
  name := "MPEG2TSSampleEntry"
  parameters := ["name"]
  parent := some ⟨"HintSampleEntry", [(none, (.name "name"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "hinttrackversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "highestcompatibleversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 8)), name := "precedingbyteslen" },
    .field { kind := (.unsigned (.number 8)), name := "trailingbyteslen" },
    .field { kind := (.unsigned (.number 1)), name := "precomputed_only_flag" },
    .field { kind := (.unsigned (.number 7)), name := "reserved" }]

/-- `hinttrackversion` -/
def MPEG2TSSampleEntry.hinttrackversion : Name Nat := ⟨"hinttrackversion"⟩

/-- `highestcompatibleversion` -/
def MPEG2TSSampleEntry.highestcompatibleversion : Name Nat := ⟨"highestcompatibleversion"⟩

/-- `precedingbyteslen` -/
def MPEG2TSSampleEntry.precedingbyteslen : Name Nat := ⟨"precedingbyteslen"⟩

/-- `trailingbyteslen` -/
def MPEG2TSSampleEntry.trailingbyteslen : Name Nat := ⟨"trailingbyteslen"⟩

/-- `precomputed_only_flag` -/
def MPEG2TSSampleEntry.precomputed_only_flag : Name Nat := ⟨"precomputed_only_flag"⟩

/-- `reserved` -/
def MPEG2TSSampleEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- 9.3.3.3 -/
def PATBox : Class where
  name := "PATBox"
  parent := some ⟨"Box", [(none, (.code "tPAT"))]⟩
  body := [
    .field { kind := (.unsigned (.number 3)), name := "reserved" },
    .field { kind := (.unsigned (.number 13)), name := "PID" },
    .field { kind := (.unsigned (.number 8)), name := "sectiondata", size := some none }]

/-- `reserved` -/
def PATBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `PID` -/
def PATBox.PID : Name Nat := ⟨"PID"⟩

/-- `sectiondata` -/
def PATBox.sectiondata : Name ByteArray := ⟨"sectiondata"⟩

/-- 9.3.3.3 -/
def PMTBox : Class where
  name := "PMTBox"
  parent := some ⟨"Box", [(none, (.code "tPMT"))]⟩
  body := [
    .field { kind := (.unsigned (.number 3)), name := "reserved" },
    .field { kind := (.unsigned (.number 13)), name := "PID" },
    .field { kind := (.unsigned (.number 8)), name := "sectiondata", size := some none }]

/-- `reserved` -/
def PMTBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `PID` -/
def PMTBox.PID : Name Nat := ⟨"PID"⟩

/-- `sectiondata` -/
def PMTBox.sectiondata : Name ByteArray := ⟨"sectiondata"⟩

/-- 9.3.3.3 -/
def ODBox : Class where
  name := "ODBox"
  parent := some ⟨"Box", [(none, (.code "tOD "))]⟩
  body := [
    .field { kind := (.unsigned (.number 3)), name := "reserved" },
    .field { kind := (.unsigned (.number 13)), name := "PID" },
    .field { kind := (.unsigned (.number 8)), name := "sectiondata", size := some none }]

/-- `reserved` -/
def ODBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `PID` -/
def ODBox.PID : Name Nat := ⟨"PID"⟩

/-- `sectiondata` -/
def ODBox.sectiondata : Name ByteArray := ⟨"sectiondata"⟩

/-- 9.3.3.3 -/
def TSTimingBox : Class where
  name := "TSTimingBox"
  parent := some ⟨"Box", [(none, (.code "tsti"))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "timing_derivation_method" },
    .field { kind := (.unsigned (.number 2)), name := "reserved" },
    .field { kind := (.unsigned (.number 13)), name := "PID" }]

/-- `timing_derivation_method` -/
def TSTimingBox.timing_derivation_method : Name Nat := ⟨"timing_derivation_method"⟩

/-- `reserved` -/
def TSTimingBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `PID` -/
def TSTimingBox.PID : Name Nat := ⟨"PID"⟩

/-- 9.3.3.3 -/
def InitialSampleTimeBox : Class where
  name := "InitialSampleTimeBox"
  parent := some ⟨"Box", [(none, (.code "istm"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "initialsampletime" },
    .field { kind := (.unsigned (.number 32)), name := "reserved" }]

/-- `initialsampletime` -/
def InitialSampleTimeBox.initialsampletime : Name Nat := ⟨"initialsampletime"⟩

/-- `reserved` -/
def InitialSampleTimeBox.reserved : Name Nat := ⟨"reserved"⟩

/-- 9.3.4.2 -/
def MPEG2TSConstructor : Class where
  name := "MPEG2TSConstructor"
  parameters := ["type"]
  body := [
    .field { kind := (.unsigned (.number 8)), name := "constructor_type", value := some (.name "type") }]

/-- `constructor_type` -/
def MPEG2TSConstructor.constructor_type : Name Nat := ⟨"constructor_type"⟩

/-- 9.3.4.2 -/
def MPEG2TSImmediateConstructor : Class where
  name := "MPEG2TSImmediateConstructor"
  parent := some ⟨"MPEG2TSConstructor", [(none, (.number 1))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "immediatedatalen" },
    .field { kind := (.unsigned (.number 8)), name := "data", size := some (some (.name "immediatedatalen")) }]

/-- `immediatedatalen` -/
def MPEG2TSImmediateConstructor.immediatedatalen : Name Nat := ⟨"immediatedatalen"⟩

/-- `data` -/
def MPEG2TSImmediateConstructor.data : Name ByteArray := ⟨"data"⟩

/-- 9.3.4.2 -/
def MPEG2TSSampleConstructor : Class where
  name := "MPEG2TSSampleConstructor"
  parent := some ⟨"MPEG2TSConstructor", [(none, (.number 2))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "sampledatalen" },
    .field { kind := (.unsigned (.number 16)), name := "trackrefindex" },
    .field { kind := (.unsigned (.number 32)), name := "samplenumber" },
    .field { kind := (.unsigned (.number 32)), name := "sampleoffset" }]

/-- `sampledatalen` -/
def MPEG2TSSampleConstructor.sampledatalen : Name Nat := ⟨"sampledatalen"⟩

/-- `trackrefindex` -/
def MPEG2TSSampleConstructor.trackrefindex : Name Nat := ⟨"trackrefindex"⟩

/-- `samplenumber` -/
def MPEG2TSSampleConstructor.samplenumber : Name Nat := ⟨"samplenumber"⟩

/-- `sampleoffset` -/
def MPEG2TSSampleConstructor.sampleoffset : Name Nat := ⟨"sampleoffset"⟩

/-- 9.3.4.2 -/
def MPEG2TSPacketRepresentation : Class where
  name := "MPEG2TSPacketRepresentation"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "precedingbytes", size := some (some (.name "precedingbyteslen")) },
    .field { kind := (.unsigned (.number 8)), name := "sync_byte" },
    .if_ (.two .equal (.name "sync_byte") (.number 71)) [
      .field { kind := (.unsigned (.number 8)), name := "packet", size := some (some (.number 187)) }] [
      .if_ (.two .or (.two .equal (.name "sync_byte") (.number 0)) (.two .equal (.name "sync_byte") (.number 1))) [
        .field { kind := (.unsigned (.number 8)), name := "headerdatalen" },
        .field { kind := (.unsigned (.number 4)), name := "reserved" },
        .field { kind := (.unsigned (.number 4)), name := "num_constructors" },
        .field { kind := (.unsigned (.number 1)), name := "transport_error_indicator" },
        .field { kind := (.unsigned (.number 1)), name := "payload_unit_start_indicator" },
        .field { kind := (.unsigned (.number 1)), name := "transport_priority" },
        .field { kind := (.unsigned (.number 13)), name := "PID" },
        .field { kind := (.unsigned (.number 2)), name := "transport_scrambling_control" },
        .field { kind := (.unsigned (.number 2)), name := "adaptation_field_control" },
        .field { kind := (.unsigned (.number 4)), name := "continuity_counter" },
        .if_ (.two .and (.two .equal (.name "sync_byte") (.number 0)) (.two .or (.two .equal (.name "adaptation_field_control") (.code "10")) (.two .equal (.name "adaptation_field_control") (.code "11")))) [
          .field { kind := (.unsigned (.number 8)), name := "adaptation_field", size := some (some (.two .minus (.name "headerdatalen") (.number 3))) }] [],
        .field { kind := (.class_ ⟨"MPEG2TSConstructor", []⟩), name := "constructors", size := some (some (.name "num_constructors")) }] [
        .if_ (.two .equal (.name "sync_byte") (.number 255)) [] []]],
    .field { kind := (.unsigned (.number 8)), name := "trailingbytes", size := some (some (.name "trailingbyteslen")) }]

/-- `precedingbytes` -/
def MPEG2TSPacketRepresentation.precedingbytes : Name ByteArray := ⟨"precedingbytes"⟩

/-- `sync_byte` -/
def MPEG2TSPacketRepresentation.sync_byte : Name Nat := ⟨"sync_byte"⟩

/-- `packet` -/
def MPEG2TSPacketRepresentation.packet : Name ByteArray := ⟨"packet"⟩

/-- `headerdatalen` -/
def MPEG2TSPacketRepresentation.headerdatalen : Name Nat := ⟨"headerdatalen"⟩

/-- `reserved` -/
def MPEG2TSPacketRepresentation.reserved : Name Nat := ⟨"reserved"⟩

/-- `num_constructors` -/
def MPEG2TSPacketRepresentation.num_constructors : Name Nat := ⟨"num_constructors"⟩

/-- `transport_error_indicator` -/
def MPEG2TSPacketRepresentation.transport_error_indicator : Name Nat := ⟨"transport_error_indicator"⟩

/-- `payload_unit_start_indicator` -/
def MPEG2TSPacketRepresentation.payload_unit_start_indicator : Name Nat := ⟨"payload_unit_start_indicator"⟩

/-- `transport_priority` -/
def MPEG2TSPacketRepresentation.transport_priority : Name Nat := ⟨"transport_priority"⟩

/-- `PID` -/
def MPEG2TSPacketRepresentation.PID : Name Nat := ⟨"PID"⟩

/-- `transport_scrambling_control` -/
def MPEG2TSPacketRepresentation.transport_scrambling_control : Name Nat := ⟨"transport_scrambling_control"⟩

/-- `adaptation_field_control` -/
def MPEG2TSPacketRepresentation.adaptation_field_control : Name Nat := ⟨"adaptation_field_control"⟩

/-- `continuity_counter` -/
def MPEG2TSPacketRepresentation.continuity_counter : Name Nat := ⟨"continuity_counter"⟩

/-- `adaptation_field` -/
def MPEG2TSPacketRepresentation.adaptation_field : Name ByteArray := ⟨"adaptation_field"⟩

/-- `constructors` -/
def MPEG2TSPacketRepresentation.constructors : Name (List Value) := ⟨"constructors"⟩

/-- `trailingbytes` -/
def MPEG2TSPacketRepresentation.trailingbytes : Name ByteArray := ⟨"trailingbytes"⟩

/-- 9.3.4.2 -/
def MPEG2TSSample : Class where
  name := "MPEG2TSSample"
  body := [
    .field { kind := (.class_ ⟨"MPEG2TSPacketRepresentation", []⟩), name := "sample", size := some none }]

/-- `sample` -/
def MPEG2TSSample.sample : Name (List Value) := ⟨"sample"⟩

/-- 9.3.5.2 -/
def ProtectedMPEG2TransportStreamSampleEntry : Class where
  name := "ProtectedMPEG2TransportStreamSampleEntry"
  parent := some ⟨"MPEG2TSSampleEntry", [(none, (.code "pm2t"))]⟩
  body := [
    .field { kind := (.class_ ⟨"ProtectionSchemeInfoBox", []⟩), name := "SchemeInformation" }]

/-- `SchemeInformation` -/
def ProtectedMPEG2TransportStreamSampleEntry.SchemeInformation : Name Value := ⟨"SchemeInformation"⟩

/-- 9.4.1.2 -/
def ReceivedRtpHintSampleEntry : Class where
  name := "ReceivedRtpHintSampleEntry"
  parent := some ⟨"HintSampleEntry", [(none, (.code "rrtp"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "hinttrackversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "highestcompatibleversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 32)), name := "maxpacketsize" }]

/-- `hinttrackversion` -/
def ReceivedRtpHintSampleEntry.hinttrackversion : Name Nat := ⟨"hinttrackversion"⟩

/-- `highestcompatibleversion` -/
def ReceivedRtpHintSampleEntry.highestcompatibleversion : Name Nat := ⟨"highestcompatibleversion"⟩

/-- `maxpacketsize` -/
def ReceivedRtpHintSampleEntry.maxpacketsize : Name Nat := ⟨"maxpacketsize"⟩

/-- 9.4.1.2 -/
def timestampsynchrony : Class where
  name := "timestampsynchrony"
  parent := some ⟨"Box", [(none, (.code "tssy"))]⟩
  body := [
    .field { kind := (.unsigned (.number 6)), name := "reserved" },
    .field { kind := (.unsigned (.number 2)), name := "timestamp_sync" }]

/-- `reserved` -/
def timestampsynchrony.reserved : Name Nat := ⟨"reserved"⟩

/-- `timestamp_sync` -/
def timestampsynchrony.timestamp_sync : Name Nat := ⟨"timestamp_sync"⟩

/-- 9.4.1.2 -/
def ReceivedSsrcBox : Class where
  name := "ReceivedSsrcBox"
  parent := some ⟨"Box", [(none, (.code "rssr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "SSRC" }]

/-- `SSRC` -/
def ReceivedSsrcBox.SSRC : Name Nat := ⟨"SSRC"⟩

/-- 9.4.1.4 -/
def rtphdrextTLV : Class where
  name := "rtphdrextTLV"
  parent := some ⟨"Box", [(none, (.code "rtpx"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `data` -/
def rtphdrextTLV.data : Name ByteArray := ⟨"data"⟩

/-- 9.4.1.4 -/
def receivedCSRC : Class where
  name := "receivedCSRC"
  parent := some ⟨"Box", [(none, (.code "rcsr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "CSRC", size := some none }]

/-- `CSRC` -/
def receivedCSRC.CSRC : Name (List Value) := ⟨"CSRC"⟩

/-- 9.4.2.4.2 -/
def receivedRTCPpacket : Class where
  name := "receivedRTCPpacket"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "data", size := some none }]

/-- `data` -/
def receivedRTCPpacket.data : Name ByteArray := ⟨"data"⟩

/-- 9.4.2.4.2 -/
def receivedRTCPsample : Class where
  name := "receivedRTCPsample"
  body := [
    .field { kind := (.unsigned (.number 16)), name := "packetcount" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.class_ ⟨"receivedRTCPpacket", []⟩), name := "packets", size := some (some (.name "packetcount")) }]

/-- `packetcount` -/
def receivedRTCPsample.packetcount : Name Nat := ⟨"packetcount"⟩

/-- `reserved` -/
def receivedRTCPsample.reserved : Name Nat := ⟨"reserved"⟩

/-- `packets` -/
def receivedRTCPsample.packets : Name (List Value) := ⟨"packets"⟩

/-- 9.4.3.2.1 -/
def ReceivedSrtpHintSampleEntry : Class where
  name := "ReceivedSrtpHintSampleEntry"
  parent := some ⟨"HintSampleEntry", [(none, (.code "rsrp"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "hinttrackversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 16)), name := "highestcompatibleversion", value := some (.number 1) },
    .field { kind := (.unsigned (.number 32)), name := "maxpacketsize" }]

/-- `hinttrackversion` -/
def ReceivedSrtpHintSampleEntry.hinttrackversion : Name Nat := ⟨"hinttrackversion"⟩

/-- `highestcompatibleversion` -/
def ReceivedSrtpHintSampleEntry.highestcompatibleversion : Name Nat := ⟨"highestcompatibleversion"⟩

/-- `maxpacketsize` -/
def ReceivedSrtpHintSampleEntry.maxpacketsize : Name Nat := ⟨"maxpacketsize"⟩

/-- 9.4.3.2.2 -/
def ReceivedCryptoContextIdBox : Class where
  name := "ReceivedCryptoContextIdBox"
  parent := some ⟨"Box", [(none, (.code "ccid"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "destPort" },
    .field { kind := (.unsigned (.number 8)), name := "ip_version" },
    .switch (.name "ip_version") [((some (.number 4)), [
      .field { kind := (.unsigned (.number 32)), name := "destIP" },
      .break_]), ((some (.number 6)), [
      .field { kind := (.unsigned (.number 64)), name := "destIP" },
      .break_])]]

/-- `destPort` -/
def ReceivedCryptoContextIdBox.destPort : Name Nat := ⟨"destPort"⟩

/-- `ip_version` -/
def ReceivedCryptoContextIdBox.ip_version : Name Nat := ⟨"ip_version"⟩

/-- `destIP` -/
def ReceivedCryptoContextIdBox.destIP : Name Nat := ⟨"destIP"⟩

/-- 9.4.3.2.3 -/
def RolloverCounterBox : Class where
  name := "RolloverCounterBox"
  parent := some ⟨"Box", [(none, (.code "sroc"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "rollover_counter" }]

/-- `rollover_counter` -/
def RolloverCounterBox.rollover_counter : Name Nat := ⟨"rollover_counter"⟩

/-- 10.1.2 -/
def VisualRollRecoveryEntry : Class where
  name := "VisualRollRecoveryEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "roll"))]⟩
  body := [
    .field { kind := (.signed (.number 16)), name := "roll_distance" }]

/-- `roll_distance` -/
def VisualRollRecoveryEntry.roll_distance : Name Int := ⟨"roll_distance"⟩

/-- 10.1.2 -/
def AudioRollRecoveryEntry : Class where
  name := "AudioRollRecoveryEntry"
  parent := some ⟨"AudioSampleGroupEntry", [(none, (.code "roll"))]⟩
  body := [
    .field { kind := (.signed (.number 16)), name := "roll_distance" }]

/-- `roll_distance` -/
def AudioRollRecoveryEntry.roll_distance : Name Int := ⟨"roll_distance"⟩

/-- 10.1.2 -/
def AudioPreRollEntry : Class where
  name := "AudioPreRollEntry"
  parent := some ⟨"AudioSampleGroupEntry", [(none, (.code "prol"))]⟩
  body := [
    .field { kind := (.signed (.number 16)), name := "roll_distance" }]

/-- `roll_distance` -/
def AudioPreRollEntry.roll_distance : Name Int := ⟨"roll_distance"⟩

/-- 10.2.2.2 -/
def RateShareEntry : Class where
  name := "RateShareEntry"
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.code "rash"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "operation_point_count" },
    .if_ (.two .equal (.name "operation_point_count") (.number 1)) [
      .field { kind := (.unsigned (.number 16)), name := "target_rate_share" }] [
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "operation_point_count"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "available_bitrate" },
        .field { kind := (.unsigned (.number 16)), name := "target_rate_share" }]],
    .field { kind := (.unsigned (.number 32)), name := "maximum_bitrate" },
    .field { kind := (.unsigned (.number 32)), name := "minimum_bitrate" },
    .field { kind := (.unsigned (.number 8)), name := "discard_priority" }]

/-- `operation_point_count` -/
def RateShareEntry.operation_point_count : Name Nat := ⟨"operation_point_count"⟩

/-- `target_rate_share` -/
def RateShareEntry.target_rate_share : Name Nat := ⟨"target_rate_share"⟩

/-- `i` -/
def RateShareEntry.i : Name (List Fields) := ⟨"i"⟩

/-- `available_bitrate` -/
def RateShareEntry.available_bitrate : Name Nat := ⟨"available_bitrate"⟩

/-- `maximum_bitrate` -/
def RateShareEntry.maximum_bitrate : Name Nat := ⟨"maximum_bitrate"⟩

/-- `minimum_bitrate` -/
def RateShareEntry.minimum_bitrate : Name Nat := ⟨"minimum_bitrate"⟩

/-- `discard_priority` -/
def RateShareEntry.discard_priority : Name Nat := ⟨"discard_priority"⟩

/-- 10.3.2 -/
def AlternativeStartupEntry : Class where
  name := "AlternativeStartupEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "alst"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "roll_count" },
    .field { kind := (.unsigned (.number 16)), name := "first_output_sample" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "roll_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "sample_offset", place := some (.name "i") }],
    .set "j" (.number 1),
    .do_ [
      .field { kind := (.unsigned (.number 16)), name := "num_output_samples", place := some (.name "j") },
      .field { kind := (.unsigned (.number 16)), name := "num_total_samples", place := some (.name "j") },
      .set "j" (.two .plus (.name "j") (.number 1))] none]

/-- `roll_count` -/
def AlternativeStartupEntry.roll_count : Name Nat := ⟨"roll_count"⟩

/-- `first_output_sample` -/
def AlternativeStartupEntry.first_output_sample : Name Nat := ⟨"first_output_sample"⟩

/-- `i` -/
def AlternativeStartupEntry.i : Name (List Fields) := ⟨"i"⟩

/-- `sample_offset` -/
def AlternativeStartupEntry.sample_offset : Name Nat := ⟨"sample_offset"⟩

/-- `num_output_samples` -/
def AlternativeStartupEntry.num_output_samples : Name Nat := ⟨"num_output_samples"⟩

/-- `num_total_samples` -/
def AlternativeStartupEntry.num_total_samples : Name Nat := ⟨"num_total_samples"⟩

/-- 10.4.2 -/
def VisualRandomAccessEntry : Class where
  name := "VisualRandomAccessEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "rap "))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "num_leading_samples_known" },
    .field { kind := (.unsigned (.number 7)), name := "num_leading_samples" }]

/-- `num_leading_samples_known` -/
def VisualRandomAccessEntry.num_leading_samples_known : Name Nat := ⟨"num_leading_samples_known"⟩

/-- `num_leading_samples` -/
def VisualRandomAccessEntry.num_leading_samples : Name Nat := ⟨"num_leading_samples"⟩

/-- 10.5.2 -/
def TemporalLevelEntry : Class where
  name := "TemporalLevelEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "tele"))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "level_independently_decodable" },
    .field { kind := (.unsigned (.number 7)), name := "reserved" }]

/-- `level_independently_decodable` -/
def TemporalLevelEntry.level_independently_decodable : Name Nat := ⟨"level_independently_decodable"⟩

/-- `reserved` -/
def TemporalLevelEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- 10.6.2 -/
def SAPEntry : Class where
  name := "SAPEntry"
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.code "sap "))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "dependent_flag" },
    .field { kind := (.unsigned (.number 3)), name := "reserved" },
    .field { kind := (.unsigned (.number 4)), name := "SAP_type" }]

/-- `dependent_flag` -/
def SAPEntry.dependent_flag : Name Nat := ⟨"dependent_flag"⟩

/-- `reserved` -/
def SAPEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- `SAP_type` -/
def SAPEntry.SAP_type : Name Nat := ⟨"SAP_type"⟩

/-- 10.7.2 -/
def SampleToMetadataItemEntry : Class where
  name := "SampleToMetadataItemEntry"
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.code "stmi"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "meta_box_handler_type" },
    .field { kind := (.unsigned (.number 32)), name := "num_items" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_items"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "item_id", place := some (.name "i") }]]

/-- `meta_box_handler_type` -/
def SampleToMetadataItemEntry.meta_box_handler_type : Name Nat := ⟨"meta_box_handler_type"⟩

/-- `num_items` -/
def SampleToMetadataItemEntry.num_items : Name Nat := ⟨"num_items"⟩

/-- `i` -/
def SampleToMetadataItemEntry.i : Name (List Fields) := ⟨"i"⟩

/-- `item_id` -/
def SampleToMetadataItemEntry.item_id : Name Nat := ⟨"item_id"⟩

/-- 10.8.2 -/
def VisualDRAPEntry : Class where
  name := "VisualDRAPEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "drap"))]⟩
  body := [
    .field { kind := (.unsigned (.number 3)), name := "DRAP_type" },
    .field { kind := (.unsigned (.number 29)), name := "reserved" }]

/-- `DRAP_type` -/
def VisualDRAPEntry.DRAP_type : Name Nat := ⟨"DRAP_type"⟩

/-- `reserved` -/
def VisualDRAPEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- 10.9.2 -/
def PixelAspectRatioEntry : Class where
  name := "PixelAspectRatioEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "pasr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "hSpacing" },
    .field { kind := (.unsigned (.number 32)), name := "vSpacing" }]

/-- `hSpacing` -/
def PixelAspectRatioEntry.hSpacing : Name Nat := ⟨"hSpacing"⟩

/-- `vSpacing` -/
def PixelAspectRatioEntry.vSpacing : Name Nat := ⟨"vSpacing"⟩

/-- 10.10.2 -/
def CleanApertureEntry : Class where
  name := "CleanApertureEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "casg"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "cleanApertureWidthN" },
    .field { kind := (.signed (.number 32)), name := "cleanApertureWidthD" },
    .field { kind := (.signed (.number 32)), name := "cleanApertureHeightN" },
    .field { kind := (.signed (.number 32)), name := "cleanApertureHeightD" },
    .field { kind := (.signed (.number 32)), name := "horizOffN" },
    .field { kind := (.signed (.number 32)), name := "horizOffD" },
    .field { kind := (.signed (.number 32)), name := "vertOffN" },
    .field { kind := (.signed (.number 32)), name := "vertOffD" }]

/-- `cleanApertureWidthN` -/
def CleanApertureEntry.cleanApertureWidthN : Name Int := ⟨"cleanApertureWidthN"⟩

/-- `cleanApertureWidthD` -/
def CleanApertureEntry.cleanApertureWidthD : Name Int := ⟨"cleanApertureWidthD"⟩

/-- `cleanApertureHeightN` -/
def CleanApertureEntry.cleanApertureHeightN : Name Int := ⟨"cleanApertureHeightN"⟩

/-- `cleanApertureHeightD` -/
def CleanApertureEntry.cleanApertureHeightD : Name Int := ⟨"cleanApertureHeightD"⟩

/-- `horizOffN` -/
def CleanApertureEntry.horizOffN : Name Int := ⟨"horizOffN"⟩

/-- `horizOffD` -/
def CleanApertureEntry.horizOffD : Name Int := ⟨"horizOffD"⟩

/-- `vertOffN` -/
def CleanApertureEntry.vertOffN : Name Int := ⟨"vertOffN"⟩

/-- `vertOffD` -/
def CleanApertureEntry.vertOffD : Name Int := ⟨"vertOffD"⟩

/-- 10.11.2 -/
def VisualEdrapEntry : Class where
  name := "VisualEdrapEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "edrp"))]⟩
  body := [
    .field { kind := (.unsigned (.number 3)), name := "edrap_type" },
    .field { kind := (.unsigned (.number 3)), name := "num_ref_sap_or_edrap_samples_minus1" },
    .field { kind := (.unsigned (.number 2)), name := "reserved" },
    .for_ "i" (some (.number 0)) (some (.two .atMost (.name "i") (.name "num_ref_sap_or_edrap_samples_minus1"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "ref_sap_or_edrap_idx_delta", place := some (.name "i") }]]

/-- `edrap_type` -/
def VisualEdrapEntry.edrap_type : Name Nat := ⟨"edrap_type"⟩

/-- `num_ref_sap_or_edrap_samples_minus1` -/
def VisualEdrapEntry.num_ref_sap_or_edrap_samples_minus1 : Name Nat := ⟨"num_ref_sap_or_edrap_samples_minus1"⟩

/-- `reserved` -/
def VisualEdrapEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- `i` -/
def VisualEdrapEntry.i : Name (List Fields) := ⟨"i"⟩

/-- `ref_sap_or_edrap_idx_delta` -/
def VisualEdrapEntry.ref_sap_or_edrap_idx_delta : Name Nat := ⟨"ref_sap_or_edrap_idx_delta"⟩

/-- 10.12.2 -/
def EssentialDescriptionsHierarchyEntry : Class where
  name := "EssentialDescriptionsHierarchyEntry"
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.code "esgh"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "num_groupings" },
    .field { kind := (.unsigned (.number 32)), name := "sample_group_description_type", size := some (some (.name "num_groupings")) }]

/-- `num_groupings` -/
def EssentialDescriptionsHierarchyEntry.num_groupings : Name Nat := ⟨"num_groupings"⟩

/-- `sample_group_description_type` -/
def EssentialDescriptionsHierarchyEntry.sample_group_description_type : Name (List Value) := ⟨"sample_group_description_type"⟩

/-- 10.13.2 -/
def T35SampleGroupEntry : Class where
  name := "T35SampleGroupEntry"
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.code "it35"))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "complete_message_flag" },
    .field { kind := (.unsigned (.number 7)), name := "reserved" },
    .field { kind := (.unsigned (.number 8)), name := "itu_t_t35_data", size := some none }]

/-- `complete_message_flag` -/
def T35SampleGroupEntry.complete_message_flag : Name Nat := ⟨"complete_message_flag"⟩

/-- `reserved` -/
def T35SampleGroupEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- `itu_t_t35_data` -/
def T35SampleGroupEntry.itu_t_t35_data : Name ByteArray := ⟨"itu_t_t35_data"⟩

/-- 12.1.2.2 -/
def VideoMediaHeaderBox : Class where
  name := "VideoMediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "vmhd")), (some "version", (.number 0)), (none, (.number 1))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "graphicsmode" },
    .field { kind := (.unsigned (.number 16)), name := "opcolor", size := some (some (.number 3)) }]

/-- `graphicsmode` -/
def VideoMediaHeaderBox.graphicsmode : Name Nat := ⟨"graphicsmode"⟩

/-- `opcolor` -/
def VideoMediaHeaderBox.opcolor : Name (List Value) := ⟨"opcolor"⟩

/-- 12.1.3.2 -/
def VisualSampleEntry : Class where
  name := "VisualSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "pre_defined" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.unsigned (.number 32)), name := "pre_defined", size := some (some (.number 3)) },
    .field { kind := (.unsigned (.number 16)), name := "width" },
    .field { kind := (.unsigned (.number 16)), name := "height" },
    .field { kind := (.unsigned (.number 32)), name := "horizresolution" },
    .field { kind := (.unsigned (.number 32)), name := "vertresolution" },
    .field { kind := (.unsigned (.number 32)), name := "reserved" },
    .field { kind := (.unsigned (.number 16)), name := "frame_count" },
    .field { kind := (.unsigned (.number 8)), name := "compressorname", size := some (some (.number 32)) },
    .field { kind := (.unsigned (.number 16)), name := "depth" },
    .field { kind := (.signed (.number 16)), name := "pre_defined" },
    .field { kind := (.class_ ⟨"CleanApertureBox", []⟩), name := "clap", isOptional := true },
    .field { kind := (.class_ ⟨"PixelAspectRatioBox", []⟩), name := "pasp", isOptional := true }]

/-- `pre_defined` -/
def VisualSampleEntry.pre_defined : Name Nat := ⟨"pre_defined"⟩

/-- `reserved` -/
def VisualSampleEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- `width` -/
def VisualSampleEntry.width : Name Nat := ⟨"width"⟩

/-- `height` -/
def VisualSampleEntry.height : Name Nat := ⟨"height"⟩

/-- `horizresolution` -/
def VisualSampleEntry.horizresolution : Name Nat := ⟨"horizresolution"⟩

/-- `vertresolution` -/
def VisualSampleEntry.vertresolution : Name Nat := ⟨"vertresolution"⟩

/-- `frame_count` -/
def VisualSampleEntry.frame_count : Name Nat := ⟨"frame_count"⟩

/-- `compressorname` -/
def VisualSampleEntry.compressorname : Name ByteArray := ⟨"compressorname"⟩

/-- `depth` -/
def VisualSampleEntry.depth : Name Nat := ⟨"depth"⟩

/-- `clap` -/
def VisualSampleEntry.clap : Name Value := ⟨"clap"⟩

/-- `pasp` -/
def VisualSampleEntry.pasp : Name Value := ⟨"pasp"⟩

/-- 12.1.4.2 -/
def PixelAspectRatioBox : Class where
  name := "PixelAspectRatioBox"
  parent := some ⟨"Box", [(none, (.code "pasp"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "hSpacing" },
    .field { kind := (.unsigned (.number 32)), name := "vSpacing" }]

/-- `hSpacing` -/
def PixelAspectRatioBox.hSpacing : Name Nat := ⟨"hSpacing"⟩

/-- `vSpacing` -/
def PixelAspectRatioBox.vSpacing : Name Nat := ⟨"vSpacing"⟩

/-- 12.1.4.2 -/
def CleanApertureBox : Class where
  name := "CleanApertureBox"
  parent := some ⟨"Box", [(none, (.code "clap"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "cleanApertureWidthN" },
    .field { kind := (.signed (.number 32)), name := "cleanApertureWidthD" },
    .field { kind := (.signed (.number 32)), name := "cleanApertureHeightN" },
    .field { kind := (.signed (.number 32)), name := "cleanApertureHeightD" },
    .field { kind := (.signed (.number 32)), name := "horizOffN" },
    .field { kind := (.signed (.number 32)), name := "horizOffD" },
    .field { kind := (.signed (.number 32)), name := "vertOffN" },
    .field { kind := (.signed (.number 32)), name := "vertOffD" }]

/-- `cleanApertureWidthN` -/
def CleanApertureBox.cleanApertureWidthN : Name Int := ⟨"cleanApertureWidthN"⟩

/-- `cleanApertureWidthD` -/
def CleanApertureBox.cleanApertureWidthD : Name Int := ⟨"cleanApertureWidthD"⟩

/-- `cleanApertureHeightN` -/
def CleanApertureBox.cleanApertureHeightN : Name Int := ⟨"cleanApertureHeightN"⟩

/-- `cleanApertureHeightD` -/
def CleanApertureBox.cleanApertureHeightD : Name Int := ⟨"cleanApertureHeightD"⟩

/-- `horizOffN` -/
def CleanApertureBox.horizOffN : Name Int := ⟨"horizOffN"⟩

/-- `horizOffD` -/
def CleanApertureBox.horizOffD : Name Int := ⟨"horizOffD"⟩

/-- `vertOffN` -/
def CleanApertureBox.vertOffN : Name Int := ⟨"vertOffN"⟩

/-- `vertOffD` -/
def CleanApertureBox.vertOffD : Name Int := ⟨"vertOffD"⟩

/-- 12.1.5.2 -/
def ColourInformationBox : Class where
  name := "ColourInformationBox"
  parent := some ⟨"Box", [(none, (.code "colr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "colour_type" },
    .if_ (.two .equal (.name "colour_type") (.code "nclx")) [
      .field { kind := (.unsigned (.number 16)), name := "colour_primaries" },
      .field { kind := (.unsigned (.number 16)), name := "transfer_characteristics" },
      .field { kind := (.unsigned (.number 16)), name := "matrix_coefficients" },
      .field { kind := (.unsigned (.number 1)), name := "full_range_flag" },
      .field { kind := (.unsigned (.number 7)), name := "reserved" }] [
      .if_ (.two .equal (.name "colour_type") (.code "rICC")) [
        .field { kind := (.class_ ⟨"ICC_profile", []⟩), name := "ICC_profile" }] [
        .if_ (.two .equal (.name "colour_type") (.code "prof")) [
          .field { kind := (.class_ ⟨"ICC_profile", []⟩), name := "ICC_profile" }] []]]]

/-- `colour_type` -/
def ColourInformationBox.colour_type : Name Nat := ⟨"colour_type"⟩

/-- `colour_primaries` -/
def ColourInformationBox.colour_primaries : Name Nat := ⟨"colour_primaries"⟩

/-- `transfer_characteristics` -/
def ColourInformationBox.transfer_characteristics : Name Nat := ⟨"transfer_characteristics"⟩

/-- `matrix_coefficients` -/
def ColourInformationBox.matrix_coefficients : Name Nat := ⟨"matrix_coefficients"⟩

/-- `full_range_flag` -/
def ColourInformationBox.full_range_flag : Name Nat := ⟨"full_range_flag"⟩

/-- `reserved` -/
def ColourInformationBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `ICC_profile` -/
def ColourInformationBox.ICC_profile : Name Value := ⟨"ICC_profile"⟩

/-- 12.1.6.2 -/
def ContentLightLevelBox : Class where
  name := "ContentLightLevelBox"
  parent := some ⟨"Box", [(none, (.code "clli"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "max_content_light_level" },
    .field { kind := (.unsigned (.number 16)), name := "max_pic_average_light_level" }]

/-- `max_content_light_level` -/
def ContentLightLevelBox.max_content_light_level : Name Nat := ⟨"max_content_light_level"⟩

/-- `max_pic_average_light_level` -/
def ContentLightLevelBox.max_pic_average_light_level : Name Nat := ⟨"max_pic_average_light_level"⟩

/-- 12.1.7.2 -/
def MasteringDisplayColourVolumeBox : Class where
  name := "MasteringDisplayColourVolumeBox"
  parent := some ⟨"Box", [(none, (.code "mdcv"))]⟩
  body := [
    .for_ "c" (some (.number 0)) (some (.two .less (.name "c") (.number 3))) (some (.two .plus (.name "c") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "display_primaries_x" },
      .field { kind := (.unsigned (.number 16)), name := "display_primaries_y" }],
    .field { kind := (.unsigned (.number 16)), name := "white_point_x" },
    .field { kind := (.unsigned (.number 16)), name := "white_point_y" },
    .field { kind := (.unsigned (.number 32)), name := "max_display_mastering_luminance" },
    .field { kind := (.unsigned (.number 32)), name := "min_display_mastering_luminance" }]

/-- `c` -/
def MasteringDisplayColourVolumeBox.c : Name (List Fields) := ⟨"c"⟩

/-- `display_primaries_x` -/
def MasteringDisplayColourVolumeBox.display_primaries_x : Name Nat := ⟨"display_primaries_x"⟩

/-- `display_primaries_y` -/
def MasteringDisplayColourVolumeBox.display_primaries_y : Name Nat := ⟨"display_primaries_y"⟩

/-- `white_point_x` -/
def MasteringDisplayColourVolumeBox.white_point_x : Name Nat := ⟨"white_point_x"⟩

/-- `white_point_y` -/
def MasteringDisplayColourVolumeBox.white_point_y : Name Nat := ⟨"white_point_y"⟩

/-- `max_display_mastering_luminance` -/
def MasteringDisplayColourVolumeBox.max_display_mastering_luminance : Name Nat := ⟨"max_display_mastering_luminance"⟩

/-- `min_display_mastering_luminance` -/
def MasteringDisplayColourVolumeBox.min_display_mastering_luminance : Name Nat := ⟨"min_display_mastering_luminance"⟩

/-- 12.1.8.2 -/
def ContentColourVolumeBox : Class where
  name := "ContentColourVolumeBox"
  parent := some ⟨"Box", [(none, (.code "cclv"))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "reserved" },
    .field { kind := (.unsigned (.number 1)), name := "reserved" },
    .field { kind := (.unsigned (.number 1)), name := "ccv_primaries_present_flag" },
    .field { kind := (.unsigned (.number 1)), name := "ccv_min_luminance_value_present_flag" },
    .field { kind := (.unsigned (.number 1)), name := "ccv_max_luminance_value_present_flag" },
    .field { kind := (.unsigned (.number 1)), name := "ccv_avg_luminance_value_present_flag" },
    .field { kind := (.unsigned (.number 2)), name := "reserved" },
    .if_ (.name "ccv_primaries_present_flag") [
      .for_ "c" (some (.number 0)) (some (.two .less (.name "c") (.number 3))) (some (.two .plus (.name "c") (.number 1))) [
        .field { kind := (.signed (.number 32)), name := "ccv_primaries_x", place := some (.name "c") },
        .field { kind := (.signed (.number 32)), name := "ccv_primaries_y", place := some (.name "c") }]] [],
    .if_ (.name "ccv_min_luminance_value_present_flag") [
      .field { kind := (.unsigned (.number 32)), name := "ccv_min_luminance_value" }] [],
    .if_ (.name "ccv_max_luminance_value_present_flag") [
      .field { kind := (.unsigned (.number 32)), name := "ccv_max_luminance_value" }] [],
    .if_ (.name "ccv_avg_luminance_value_present_flag") [
      .field { kind := (.unsigned (.number 32)), name := "ccv_avg_luminance_value" }] []]

/-- `reserved` -/
def ContentColourVolumeBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `ccv_primaries_present_flag` -/
def ContentColourVolumeBox.ccv_primaries_present_flag : Name Nat := ⟨"ccv_primaries_present_flag"⟩

/-- `ccv_min_luminance_value_present_flag` -/
def ContentColourVolumeBox.ccv_min_luminance_value_present_flag : Name Nat := ⟨"ccv_min_luminance_value_present_flag"⟩

/-- `ccv_max_luminance_value_present_flag` -/
def ContentColourVolumeBox.ccv_max_luminance_value_present_flag : Name Nat := ⟨"ccv_max_luminance_value_present_flag"⟩

/-- `ccv_avg_luminance_value_present_flag` -/
def ContentColourVolumeBox.ccv_avg_luminance_value_present_flag : Name Nat := ⟨"ccv_avg_luminance_value_present_flag"⟩

/-- `c` -/
def ContentColourVolumeBox.c : Name (List Fields) := ⟨"c"⟩

/-- `ccv_primaries_x` -/
def ContentColourVolumeBox.ccv_primaries_x : Name Int := ⟨"ccv_primaries_x"⟩

/-- `ccv_primaries_y` -/
def ContentColourVolumeBox.ccv_primaries_y : Name Int := ⟨"ccv_primaries_y"⟩

/-- `ccv_min_luminance_value` -/
def ContentColourVolumeBox.ccv_min_luminance_value : Name Nat := ⟨"ccv_min_luminance_value"⟩

/-- `ccv_max_luminance_value` -/
def ContentColourVolumeBox.ccv_max_luminance_value : Name Nat := ⟨"ccv_max_luminance_value"⟩

/-- `ccv_avg_luminance_value` -/
def ContentColourVolumeBox.ccv_avg_luminance_value : Name Nat := ⟨"ccv_avg_luminance_value"⟩

/-- 12.1.9.2 -/
def AmbientViewingEnvironmentBox : Class where
  name := "AmbientViewingEnvironmentBox"
  parent := some ⟨"Box", [(none, (.code "amve"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "ambient_illuminance" },
    .field { kind := (.unsigned (.number 16)), name := "ambient_light_x" },
    .field { kind := (.unsigned (.number 16)), name := "ambient_light_y" }]

/-- `ambient_illuminance` -/
def AmbientViewingEnvironmentBox.ambient_illuminance : Name Nat := ⟨"ambient_illuminance"⟩

/-- `ambient_light_x` -/
def AmbientViewingEnvironmentBox.ambient_light_x : Name Nat := ⟨"ambient_light_x"⟩

/-- `ambient_light_y` -/
def AmbientViewingEnvironmentBox.ambient_light_y : Name Nat := ⟨"ambient_light_y"⟩

/-- 12.2.2.2 -/
def SoundMediaHeaderBox : Class where
  name := "SoundMediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "smhd")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 16)), name := "balance" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" }]

/-- `balance` -/
def SoundMediaHeaderBox.balance : Name Int := ⟨"balance"⟩

/-- `reserved` -/
def SoundMediaHeaderBox.reserved : Name Nat := ⟨"reserved"⟩

/-- 12.2.3.2 -/
def AudioSampleEntry : Class where
  name := "AudioSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "reserved", size := some (some (.number 2)) },
    .field { kind := (.unsigned (.number 16)), name := "channelcount" },
    .field { kind := (.unsigned (.number 16)), name := "samplesize" },
    .field { kind := (.unsigned (.number 16)), name := "pre_defined" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.unsigned (.number 32)), name := "samplerate" },
    .field { kind := (.class_ ⟨"ChannelLayout", []⟩), name := "ChannelLayout", isOptional := true },
    .field { kind := (.class_ ⟨"DownMixInstructions", []⟩), name := "DownMixInstructions", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCCoefficientsBasic", []⟩), name := "DRCCoefficientsBasic", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCInstructionsBasic", []⟩), name := "DRCInstructionsBasic", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCCoefficientsUniDRC", []⟩), name := "DRCCoefficientsUniDRC", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCInstructionsUniDRC", []⟩), name := "DRCInstructionsUniDRC", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"UniDrcConfigExtension", []⟩), name := "UniDrcConfigExtension", isOptional := true },
    .field { kind := (.class_ ⟨"SamplingRateBox", []⟩), name := "SamplingRateBox", isOptional := true },
    .field { kind := (.class_ ⟨"Box", []⟩), name := "Box", size := some none, isOptional := true }]

/-- `reserved` -/
def AudioSampleEntry.reserved : Name (List Value) := ⟨"reserved"⟩

/-- `channelcount` -/
def AudioSampleEntry.channelcount : Name Nat := ⟨"channelcount"⟩

/-- `samplesize` -/
def AudioSampleEntry.samplesize : Name Nat := ⟨"samplesize"⟩

/-- `pre_defined` -/
def AudioSampleEntry.pre_defined : Name Nat := ⟨"pre_defined"⟩

/-- `samplerate` -/
def AudioSampleEntry.samplerate : Name Nat := ⟨"samplerate"⟩

/-- `ChannelLayout` -/
def AudioSampleEntry.ChannelLayout : Name Value := ⟨"ChannelLayout"⟩

/-- `DownMixInstructions` -/
def AudioSampleEntry.DownMixInstructions : Name (List Value) := ⟨"DownMixInstructions"⟩

/-- `DRCCoefficientsBasic` -/
def AudioSampleEntry.DRCCoefficientsBasic : Name (List Value) := ⟨"DRCCoefficientsBasic"⟩

/-- `DRCInstructionsBasic` -/
def AudioSampleEntry.DRCInstructionsBasic : Name (List Value) := ⟨"DRCInstructionsBasic"⟩

/-- `DRCCoefficientsUniDRC` -/
def AudioSampleEntry.DRCCoefficientsUniDRC : Name (List Value) := ⟨"DRCCoefficientsUniDRC"⟩

/-- `DRCInstructionsUniDRC` -/
def AudioSampleEntry.DRCInstructionsUniDRC : Name (List Value) := ⟨"DRCInstructionsUniDRC"⟩

/-- `UniDrcConfigExtension` -/
def AudioSampleEntry.UniDrcConfigExtension : Name Value := ⟨"UniDrcConfigExtension"⟩

/-- `SamplingRateBox` -/
def AudioSampleEntry.SamplingRateBox : Name Value := ⟨"SamplingRateBox"⟩

/-- `Box` -/
def AudioSampleEntry.Box : Name (List Value) := ⟨"Box"⟩

/-- 12.2.3.2 -/
def SamplingRateBox : Class where
  name := "SamplingRateBox"
  parent := some ⟨"FullBox", [(none, (.code "srat"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sampling_rate" }]

/-- `sampling_rate` -/
def SamplingRateBox.sampling_rate : Name Nat := ⟨"sampling_rate"⟩

/-- 12.2.3.2 -/
def AudioSampleEntryV1 : Class where
  name := "AudioSampleEntryV1"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "entry_version" },
    .field { kind := (.unsigned (.number 16)), name := "reserved", size := some (some (.number 3)) },
    .field { kind := (.unsigned (.number 16)), name := "channelcount" },
    .field { kind := (.unsigned (.number 16)), name := "samplesize" },
    .field { kind := (.unsigned (.number 16)), name := "pre_defined" },
    .field { kind := (.unsigned (.number 16)), name := "reserved" },
    .field { kind := (.unsigned (.number 32)), name := "samplerate" },
    .field { kind := (.class_ ⟨"SamplingRateBox", []⟩), name := "SamplingRateBox" },
    .field { kind := (.class_ ⟨"ChannelLayout", []⟩), name := "ChannelLayout" },
    .field { kind := (.class_ ⟨"DownMixInstructions", []⟩), name := "DownMixInstructions", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCCoefficientsBasic", []⟩), name := "DRCCoefficientsBasic", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCInstructionsBasic", []⟩), name := "DRCInstructionsBasic", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCCoefficientsUniDRC", []⟩), name := "DRCCoefficientsUniDRC", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"DRCInstructionsUniDRC", []⟩), name := "DRCInstructionsUniDRC", size := some none, isOptional := true },
    .field { kind := (.class_ ⟨"UniDrcConfigExtension", []⟩), name := "UniDrcConfigExtension", isOptional := true },
    .field { kind := (.class_ ⟨"Box", []⟩), name := "Box", isOptional := true }]

/-- `entry_version` -/
def AudioSampleEntryV1.entry_version : Name Nat := ⟨"entry_version"⟩

/-- `reserved` -/
def AudioSampleEntryV1.reserved : Name (List Value) := ⟨"reserved"⟩

/-- `channelcount` -/
def AudioSampleEntryV1.channelcount : Name Nat := ⟨"channelcount"⟩

/-- `samplesize` -/
def AudioSampleEntryV1.samplesize : Name Nat := ⟨"samplesize"⟩

/-- `pre_defined` -/
def AudioSampleEntryV1.pre_defined : Name Nat := ⟨"pre_defined"⟩

/-- `samplerate` -/
def AudioSampleEntryV1.samplerate : Name Nat := ⟨"samplerate"⟩

/-- `SamplingRateBox` -/
def AudioSampleEntryV1.SamplingRateBox : Name Value := ⟨"SamplingRateBox"⟩

/-- `ChannelLayout` -/
def AudioSampleEntryV1.ChannelLayout : Name Value := ⟨"ChannelLayout"⟩

/-- `DownMixInstructions` -/
def AudioSampleEntryV1.DownMixInstructions : Name (List Value) := ⟨"DownMixInstructions"⟩

/-- `DRCCoefficientsBasic` -/
def AudioSampleEntryV1.DRCCoefficientsBasic : Name (List Value) := ⟨"DRCCoefficientsBasic"⟩

/-- `DRCInstructionsBasic` -/
def AudioSampleEntryV1.DRCInstructionsBasic : Name (List Value) := ⟨"DRCInstructionsBasic"⟩

/-- `DRCCoefficientsUniDRC` -/
def AudioSampleEntryV1.DRCCoefficientsUniDRC : Name (List Value) := ⟨"DRCCoefficientsUniDRC"⟩

/-- `DRCInstructionsUniDRC` -/
def AudioSampleEntryV1.DRCInstructionsUniDRC : Name (List Value) := ⟨"DRCInstructionsUniDRC"⟩

/-- `UniDrcConfigExtension` -/
def AudioSampleEntryV1.UniDrcConfigExtension : Name Value := ⟨"UniDrcConfigExtension"⟩

/-- `Box` -/
def AudioSampleEntryV1.Box : Name Value := ⟨"Box"⟩

/-- 12.2.4.2 -/
def ChannelLayoutZero : Class where
  name := "ChannelLayoutZero"
  body := [
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "layout_channel_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "speaker_position" },
      .if_ (.two .equal (.name "speaker_position") (.number 126)) [
        .field { kind := (.signed (.number 16)), name := "azimuth" },
        .field { kind := (.signed (.number 8)), name := "elevation" }] []]]

/-- `i` -/
def ChannelLayoutZero.i : Name (List Fields) := ⟨"i"⟩

/-- `speaker_position` -/
def ChannelLayoutZero.speaker_position : Name Nat := ⟨"speaker_position"⟩

/-- `azimuth` -/
def ChannelLayoutZero.azimuth : Name Int := ⟨"azimuth"⟩

/-- `elevation` -/
def ChannelLayoutZero.elevation : Name Int := ⟨"elevation"⟩

/-- 12.2.4.2 -/
def ChannelLayout : Class where
  name := "ChannelLayout"
  parent := some ⟨"FullBox", [(none, (.code "chnl")), (none, (.name "version")), (some "flags", (.number 0))]⟩
  body := [
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 8)), name := "stream_structure" },
      .if_ (.two .bitAnd (.name "stream_structure") (.name "channelStructured")) [
        .field { kind := (.unsigned (.number 8)), name := "definedLayout" },
        .if_ (.two .equal (.name "definedLayout") (.number 0)) [
          .field { kind := (.class_ ⟨"ChannelLayoutZero", [(none, (.name "layout_channel_count"))]⟩), name := "ChannelLayoutZero" }] [
          .field { kind := (.unsigned (.number 64)), name := "omittedChannelsMap" }]] [],
      .if_ (.two .bitAnd (.name "stream_structure") (.name "objectStructured")) [
        .field { kind := (.unsigned (.number 8)), name := "object_count" }] []] [
      .field { kind := (.unsigned (.number 4)), name := "stream_structure" },
      .field { kind := (.unsigned (.number 4)), name := "format_ordering" },
      .field { kind := (.unsigned (.number 8)), name := "baseChannelCount" },
      .if_ (.two .bitAnd (.name "stream_structure") (.name "channelStructured")) [
        .field { kind := (.unsigned (.number 8)), name := "definedLayout" },
        .if_ (.two .equal (.name "definedLayout") (.number 0)) [
          .field { kind := (.unsigned (.number 8)), name := "layout_channel_count" },
          .field { kind := (.class_ ⟨"ChannelLayoutZero", [(none, (.name "layout_channel_count"))]⟩), name := "ChannelLayoutZero" }] [
          .field { kind := (.signed (.number 4)), name := "reserved" },
          .field { kind := (.unsigned (.number 3)), name := "channel_order_definition" },
          .field { kind := (.unsigned (.number 1)), name := "omitted_channels_present" },
          .if_ (.two .equal (.name "omitted_channels_present") (.number 1)) [
            .field { kind := (.unsigned (.number 64)), name := "omittedChannelsMap" }] []]] [],
      .if_ (.two .bitAnd (.name "stream_structure") (.name "objectStructured")) [] []]]

/-- `stream_structure` -/
def ChannelLayout.stream_structure : Name Nat := ⟨"stream_structure"⟩

/-- `definedLayout` -/
def ChannelLayout.definedLayout : Name Nat := ⟨"definedLayout"⟩

/-- `ChannelLayoutZero` -/
def ChannelLayout.ChannelLayoutZero : Name Value := ⟨"ChannelLayoutZero"⟩

/-- `omittedChannelsMap` -/
def ChannelLayout.omittedChannelsMap : Name Nat := ⟨"omittedChannelsMap"⟩

/-- `object_count` -/
def ChannelLayout.object_count : Name Nat := ⟨"object_count"⟩

/-- `format_ordering` -/
def ChannelLayout.format_ordering : Name Nat := ⟨"format_ordering"⟩

/-- `baseChannelCount` -/
def ChannelLayout.baseChannelCount : Name Nat := ⟨"baseChannelCount"⟩

/-- `layout_channel_count` -/
def ChannelLayout.layout_channel_count : Name Nat := ⟨"layout_channel_count"⟩

/-- `reserved` -/
def ChannelLayout.reserved : Name Int := ⟨"reserved"⟩

/-- `channel_order_definition` -/
def ChannelLayout.channel_order_definition : Name Nat := ⟨"channel_order_definition"⟩

/-- `omitted_channels_present` -/
def ChannelLayout.omitted_channels_present : Name Nat := ⟨"omitted_channels_present"⟩

/-- 12.2.5.2 -/
def DownMixInstructions : Class where
  name := "DownMixInstructions"
  parent := some ⟨"FullBox", [(none, (.code "dmix")), (none, (.name "version")), (some "flags", (.number 0))]⟩
  body := [
    .if_ (.two .atLeast (.name "version") (.number 1)) [
      .field { kind := (.unsigned (.number 1)), name := "reserved" },
      .field { kind := (.unsigned (.number 7)), name := "downmix_instructions_count" }] [
      .set "downmix_instructions_count" (.number 1)],
    .for_ "a" (some (.number 1)) (some (.two .atMost (.name "a") (.name "downmix_instructions_count"))) (some (.two .plus (.name "a") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "targetLayout" },
      .field { kind := (.unsigned (.number 1)), name := "reserved" },
      .field { kind := (.unsigned (.number 7)), name := "targetChannelCount" },
      .field { kind := (.unsigned (.number 1)), name := "in_stream" },
      .field { kind := (.unsigned (.number 7)), name := "downmix_ID" },
      .if_ (.two .equal (.name "in_stream") (.number 0)) [
        .set "i" (.number 0),
        .set "j" (.number 0),
        .if_ (.two .atLeast (.name "version") (.number 1)) [
          .field { kind := (.unsigned (.number 4)), name := "bs_downmix_offset" },
          .set "size" (.number 4),
          .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "targetChannelCount"))) (some (.two .plus (.name "i") (.number 1))) [
            .for_ "j" (some (.number 1)) (some (.two .atMost (.name "j") (.name "baseChannelCount"))) (some (.two .plus (.name "j") (.number 1))) [
              .field { kind := (.unsigned (.number 5)), name := "bs_downmix_coefficient_v1" },
              .set "size" (.two .plus (.name "size") (.number 5))]],
          .field { kind := (.unsigned (.two .minus (.two .times (.number 8) (.two .over (.two .plus (.name "size") (.number 7)) (.number 8))) (.name "size"))), name := "reserved" }] [
          .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "targetChannelCount"))) (some (.two .plus (.name "i") (.number 1))) [
            .for_ "j" (some (.number 1)) (some (.two .atMost (.name "j") (.name "baseChannelCount"))) (some (.two .plus (.name "j") (.number 1))) [
              .field { kind := (.unsigned (.number 4)), name := "bs_downmix_coefficient" }]]]] []]]

/-- `reserved` -/
def DownMixInstructions.reserved : Name Nat := ⟨"reserved"⟩

/-- `downmix_instructions_count` -/
def DownMixInstructions.downmix_instructions_count : Name Nat := ⟨"downmix_instructions_count"⟩

/-- `a` -/
def DownMixInstructions.a : Name (List Fields) := ⟨"a"⟩

/-- `targetLayout` -/
def DownMixInstructions.targetLayout : Name Nat := ⟨"targetLayout"⟩

/-- `targetChannelCount` -/
def DownMixInstructions.targetChannelCount : Name Nat := ⟨"targetChannelCount"⟩

/-- `in_stream` -/
def DownMixInstructions.in_stream : Name Nat := ⟨"in_stream"⟩

/-- `downmix_ID` -/
def DownMixInstructions.downmix_ID : Name Nat := ⟨"downmix_ID"⟩

/-- `bs_downmix_offset` -/
def DownMixInstructions.bs_downmix_offset : Name Nat := ⟨"bs_downmix_offset"⟩

/-- `i` -/
def DownMixInstructions.i : Name (List Fields) := ⟨"i"⟩

/-- `j` -/
def DownMixInstructions.j : Name (List Fields) := ⟨"j"⟩

/-- `bs_downmix_coefficient_v1` -/
def DownMixInstructions.bs_downmix_coefficient_v1 : Name Nat := ⟨"bs_downmix_coefficient_v1"⟩

/-- `bs_downmix_coefficient` -/
def DownMixInstructions.bs_downmix_coefficient : Name Nat := ⟨"bs_downmix_coefficient"⟩

/-- 12.2.7.2 -/
def LoudnessBaseBox : Class where
  name := "LoudnessBaseBox"
  parent := some ⟨"FullBox", [(none, (.name "loudnessType")), (none, (.name "version")), (some "flags", (.number 0))]⟩
  body := [
    .if_ (.two .atLeast (.name "version") (.number 2)) [
      .field { kind := (.unsigned (.number 2)), name := "loudness_info_type" },
      .field { kind := (.unsigned (.number 6)), name := "loudness_base_count" },
      .if_ (.two .or (.two .equal (.name "loudness_info_type") (.number 1)) (.two .equal (.name "loudness_info_type") (.number 2))) [
        .field { kind := (.unsigned (.number 1)), name := "reserved" },
        .field { kind := (.unsigned (.number 7)), name := "mae_group_ID" }] [
        .if_ (.two .equal (.name "loudness_info_type") (.number 3)) [
          .field { kind := (.unsigned (.number 3)), name := "reserved" },
          .field { kind := (.unsigned (.number 5)), name := "mae_group_preset_ID" }] []]] [
      .if_ (.two .equal (.name "version") (.number 1)) [
        .field { kind := (.unsigned (.number 2)), name := "reserved" },
        .field { kind := (.unsigned (.number 6)), name := "loudness_base_count" }] [
        .set "loudness_base_count" (.number 1)]],
    .for_ "a" (some (.number 1)) (some (.two .atMost (.name "a") (.name "loudness_base_count"))) (some (.two .plus (.name "a") (.number 1))) [
      .if_ (.two .atLeast (.name "version") (.number 1)) [
        .field { kind := (.unsigned (.number 2)), name := "reserved" },
        .field { kind := (.unsigned (.number 6)), name := "EQ_set_ID" }] [],
      .field { kind := (.unsigned (.number 3)), name := "reserved" },
      .field { kind := (.unsigned (.number 7)), name := "downmix_ID" },
      .field { kind := (.unsigned (.number 6)), name := "DRC_set_ID" },
      .field { kind := (.signed (.number 12)), name := "bs_sample_peak_level" },
      .field { kind := (.signed (.number 12)), name := "bs_true_peak_level" },
      .field { kind := (.unsigned (.number 4)), name := "measurement_system_for_TP" },
      .field { kind := (.unsigned (.number 4)), name := "reliability_for_TP" },
      .field { kind := (.unsigned (.number 8)), name := "measurement_count" },
      .set "i" (.number 0),
      .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "measurement_count"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 8)), name := "method_definition" },
        .field { kind := (.unsigned (.number 8)), name := "method_value" },
        .field { kind := (.unsigned (.number 4)), name := "measurement_system" },
        .field { kind := (.unsigned (.number 4)), name := "reliability" }]]]

/-- `loudness_info_type` -/
def LoudnessBaseBox.loudness_info_type : Name Nat := ⟨"loudness_info_type"⟩

/-- `loudness_base_count` -/
def LoudnessBaseBox.loudness_base_count : Name Nat := ⟨"loudness_base_count"⟩

/-- `reserved` -/
def LoudnessBaseBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `mae_group_ID` -/
def LoudnessBaseBox.mae_group_ID : Name Nat := ⟨"mae_group_ID"⟩

/-- `mae_group_preset_ID` -/
def LoudnessBaseBox.mae_group_preset_ID : Name Nat := ⟨"mae_group_preset_ID"⟩

/-- `a` -/
def LoudnessBaseBox.a : Name (List Fields) := ⟨"a"⟩

/-- `EQ_set_ID` -/
def LoudnessBaseBox.EQ_set_ID : Name Nat := ⟨"EQ_set_ID"⟩

/-- `downmix_ID` -/
def LoudnessBaseBox.downmix_ID : Name Nat := ⟨"downmix_ID"⟩

/-- `DRC_set_ID` -/
def LoudnessBaseBox.DRC_set_ID : Name Nat := ⟨"DRC_set_ID"⟩

/-- `bs_sample_peak_level` -/
def LoudnessBaseBox.bs_sample_peak_level : Name Int := ⟨"bs_sample_peak_level"⟩

/-- `bs_true_peak_level` -/
def LoudnessBaseBox.bs_true_peak_level : Name Int := ⟨"bs_true_peak_level"⟩

/-- `measurement_system_for_TP` -/
def LoudnessBaseBox.measurement_system_for_TP : Name Nat := ⟨"measurement_system_for_TP"⟩

/-- `reliability_for_TP` -/
def LoudnessBaseBox.reliability_for_TP : Name Nat := ⟨"reliability_for_TP"⟩

/-- `measurement_count` -/
def LoudnessBaseBox.measurement_count : Name Nat := ⟨"measurement_count"⟩

/-- `i` -/
def LoudnessBaseBox.i : Name (List Fields) := ⟨"i"⟩

/-- `method_definition` -/
def LoudnessBaseBox.method_definition : Name Nat := ⟨"method_definition"⟩

/-- `method_value` -/
def LoudnessBaseBox.method_value : Name Nat := ⟨"method_value"⟩

/-- `measurement_system` -/
def LoudnessBaseBox.measurement_system : Name Nat := ⟨"measurement_system"⟩

/-- `reliability` -/
def LoudnessBaseBox.reliability : Name Nat := ⟨"reliability"⟩

/-- 12.2.7.2 -/
def TrackLoudnessInfo : Class where
  name := "TrackLoudnessInfo"
  parent := some ⟨"LoudnessBaseBox", [(none, (.code "tlou"))]⟩
  body := []

/-- 12.2.7.2 -/
def AlbumLoudnessInfo : Class where
  name := "AlbumLoudnessInfo"
  parent := some ⟨"LoudnessBaseBox", [(none, (.code "alou"))]⟩
  body := []

/-- 12.2.7.2 -/
def LoudnessBox : Class where
  name := "LoudnessBox"
  parent := some ⟨"Box", [(none, (.code "ludt"))]⟩
  body := [
    .field { kind := (.class_ ⟨"loudness", []⟩), name := "TrackLoudnessInfo", size := some none },
    .field { kind := (.class_ ⟨"albumLoudness", []⟩), name := "AlbumLoudnessInfo", size := some none }]

/-- `TrackLoudnessInfo` -/
def LoudnessBox.TrackLoudnessInfo : Name (List Value) := ⟨"TrackLoudnessInfo"⟩

/-- `AlbumLoudnessInfo` -/
def LoudnessBox.AlbumLoudnessInfo : Name (List Value) := ⟨"AlbumLoudnessInfo"⟩

/-- 12.2.8.2 -/
def AudioRenderingIndicationBox : Class where
  name := "AudioRenderingIndicationBox"
  parent := some ⟨"FullBox", [(none, (.code "ardi")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "audio_rendering_indication", value := some (.number 0) }]

/-- `audio_rendering_indication` -/
def AudioRenderingIndicationBox.audio_rendering_indication : Name Nat := ⟨"audio_rendering_indication"⟩

/-- 12.2.9.2 -/
def AudioElementBox : Class where
  name := "AudioElementBox"
  parent := some ⟨"Box", [(none, (.code "aelm"))]⟩
  body := []

/-- 12.2.10.2 -/
def AudioElementDescriptionBox : Class where
  name := "AudioElementDescriptionBox"
  parent := some ⟨"FullBox", [(none, (.code "aedb")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "audioElementTag" },
    .field { kind := (.unsigned (.number 1)), name := "isToggleable" },
    .field { kind := (.unsigned (.number 1)), name := "isDefaultEnabled" },
    .field { kind := (.unsigned (.number 6)), name := "reserved" },
    .field { kind := (.class_ ⟨"AudioElementPosInteractivityPolar", []⟩), name := "aePosIntAct", isOptional := true },
    .field { kind := (.class_ ⟨"AudioElementProminenceInteractivity", []⟩), name := "aePromIntAct", isOptional := true }]

/-- `audioElementTag` -/
def AudioElementDescriptionBox.audioElementTag : Name ByteArray := ⟨"audioElementTag"⟩

/-- `isToggleable` -/
def AudioElementDescriptionBox.isToggleable : Name Nat := ⟨"isToggleable"⟩

/-- `isDefaultEnabled` -/
def AudioElementDescriptionBox.isDefaultEnabled : Name Nat := ⟨"isDefaultEnabled"⟩

/-- `reserved` -/
def AudioElementDescriptionBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `aePosIntAct` -/
def AudioElementDescriptionBox.aePosIntAct : Name Value := ⟨"aePosIntAct"⟩

/-- `aePromIntAct` -/
def AudioElementDescriptionBox.aePromIntAct : Name Value := ⟨"aePromIntAct"⟩

/-- 12.2.11.2 -/
def AudioElementPosInteractivityPolar : Class where
  name := "AudioElementPosInteractivityPolar"
  parent := some ⟨"FullBox", [(none, (.code "aepp")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .bitAnd (.name "flags") (.number 1)) [
      .field { kind := (.signed (.number 16)), name := "minAzimuth" },
      .field { kind := (.signed (.number 16)), name := "maxAzimuth" },
      .field { kind := (.signed (.number 16)), name := "defaultAzimuth" }] [],
    .if_ (.two .bitAnd (.name "flags") (.number 2)) [
      .field { kind := (.signed (.number 8)), name := "minElevation" },
      .field { kind := (.signed (.number 8)), name := "maxElevation" },
      .field { kind := (.signed (.number 8)), name := "defaultElevation" }] [],
    .if_ (.two .bitAnd (.name "flags") (.number 4)) [
      .field { kind := (.unsigned (.number 32)), name := "minDistance" },
      .field { kind := (.unsigned (.number 32)), name := "maxDistance" },
      .field { kind := (.unsigned (.number 32)), name := "defaultDistance" }] []]

/-- `minAzimuth` -/
def AudioElementPosInteractivityPolar.minAzimuth : Name Int := ⟨"minAzimuth"⟩

/-- `maxAzimuth` -/
def AudioElementPosInteractivityPolar.maxAzimuth : Name Int := ⟨"maxAzimuth"⟩

/-- `defaultAzimuth` -/
def AudioElementPosInteractivityPolar.defaultAzimuth : Name Int := ⟨"defaultAzimuth"⟩

/-- `minElevation` -/
def AudioElementPosInteractivityPolar.minElevation : Name Int := ⟨"minElevation"⟩

/-- `maxElevation` -/
def AudioElementPosInteractivityPolar.maxElevation : Name Int := ⟨"maxElevation"⟩

/-- `defaultElevation` -/
def AudioElementPosInteractivityPolar.defaultElevation : Name Int := ⟨"defaultElevation"⟩

/-- `minDistance` -/
def AudioElementPosInteractivityPolar.minDistance : Name Nat := ⟨"minDistance"⟩

/-- `maxDistance` -/
def AudioElementPosInteractivityPolar.maxDistance : Name Nat := ⟨"maxDistance"⟩

/-- `defaultDistance` -/
def AudioElementPosInteractivityPolar.defaultDistance : Name Nat := ⟨"defaultDistance"⟩

/-- 12.2.12.2 -/
def AudioElementProminenceInteractivity : Class where
  name := "AudioElementProminenceInteractivity"
  parent := some ⟨"FullBox", [(none, (.code "aepr")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.float (.number 32)), name := "minProminence" },
    .field { kind := (.float (.number 32)), name := "maxProminence" },
    .field { kind := (.float (.number 32)), name := "defaultProminence" }]

/-- `minProminence` -/
def AudioElementProminenceInteractivity.minProminence : Name Nat := ⟨"minProminence"⟩

/-- `maxProminence` -/
def AudioElementProminenceInteractivity.maxProminence : Name Nat := ⟨"maxProminence"⟩

/-- `defaultProminence` -/
def AudioElementProminenceInteractivity.defaultProminence : Name Nat := ⟨"defaultProminence"⟩

/-- 12.2.13.2 -/
def AudioElementSelectionBox : Class where
  name := "AudioElementSelectionBox"
  parent := some ⟨"Box", [(none, (.code "aesb"))]⟩
  body := []

/-- 12.2.14.2 -/
def AudioElementSelectionDescriptionBox : Class where
  name := "AudioElementSelectionDescriptionBox"
  parent := some ⟨"FullBox", [(none, (.code "aesd")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "selectionTag" }]

/-- `selectionTag` -/
def AudioElementSelectionDescriptionBox.selectionTag : Name ByteArray := ⟨"selectionTag"⟩

/-- 12.3.3.2 -/
def MetaDataSampleEntry : Class where
  name := "MetaDataSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := []

/-- 12.3.3.2 -/
def XMLMetaDataSampleEntry : Class where
  name := "XMLMetaDataSampleEntry"
  parent := some ⟨"MetaDataSampleEntry", [(none, (.code "metx"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "content_encoding", isOptional := true },
    .field { kind := (.text "utf8list"), name := "namespace" },
    .field { kind := (.text "utf8list"), name := "schema_location", isOptional := true }]

/-- `content_encoding` -/
def XMLMetaDataSampleEntry.content_encoding : Name ByteArray := ⟨"content_encoding"⟩

/-- `namespace` -/
def XMLMetaDataSampleEntry.namespace : Name ByteArray := ⟨"namespace"⟩

/-- `schema_location` -/
def XMLMetaDataSampleEntry.schema_location : Name ByteArray := ⟨"schema_location"⟩

/-- 12.3.3.2 -/
def TextConfigBox : Class where
  name := "TextConfigBox"
  parent := some ⟨"Fullbox", [(none, (.code "txtC")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "text_config" }]

/-- `text_config` -/
def TextConfigBox.text_config : Name ByteArray := ⟨"text_config"⟩

/-- 12.3.3.2 -/
def TextMetaDataSampleEntry : Class where
  name := "TextMetaDataSampleEntry"
  parent := some ⟨"MetaDataSampleEntry", [(none, (.code "mett"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "content_encoding", isOptional := true },
    .field { kind := (.text "utf8string"), name := "mime_format" },
    .field { kind := (.class_ ⟨"TextConfigBox", []⟩), name := "TextConfigBox", isOptional := true }]

/-- `content_encoding` -/
def TextMetaDataSampleEntry.content_encoding : Name ByteArray := ⟨"content_encoding"⟩

/-- `mime_format` -/
def TextMetaDataSampleEntry.mime_format : Name ByteArray := ⟨"mime_format"⟩

/-- `TextConfigBox` -/
def TextMetaDataSampleEntry.TextConfigBox : Name Value := ⟨"TextConfigBox"⟩

/-- 12.3.3.2 -/
def MIMEBox : Class where
  name := "MIMEBox"
  parent := some ⟨"Fullbox", [(none, (.code "mime")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "content_type" }]

/-- `content_type` -/
def MIMEBox.content_type : Name ByteArray := ⟨"content_type"⟩

/-- 12.3.3.2 -/
def URIBox : Class where
  name := "URIBox"
  parent := some ⟨"FullBox", [(none, (.code "uri ")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "theURI" }]

/-- `theURI` -/
def URIBox.theURI : Name ByteArray := ⟨"theURI"⟩

/-- 12.3.3.2 -/
def URIInitBox : Class where
  name := "URIInitBox"
  parent := some ⟨"FullBox", [(none, (.code "uriI")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "uri_initialization_data", size := some none }]

/-- `uri_initialization_data` -/
def URIInitBox.uri_initialization_data : Name ByteArray := ⟨"uri_initialization_data"⟩

/-- 12.3.3.2 -/
def URIMetaSampleEntry : Class where
  name := "URIMetaSampleEntry"
  parent := some ⟨"MetaDataSampleEntry", [(none, (.code "urim"))]⟩
  body := [
    .field { kind := (.class_ ⟨"URIbox", []⟩), name := "the_label" },
    .field { kind := (.class_ ⟨"URIInitBox", []⟩), name := "init", isOptional := true }]

/-- `the_label` -/
def URIMetaSampleEntry.the_label : Name Value := ⟨"the_label"⟩

/-- `init` -/
def URIMetaSampleEntry.init : Name Value := ⟨"init"⟩

/-- 12.4.3.1.2 -/
def HintMediaHeaderBox : Class where
  name := "HintMediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "hmhd")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "maxPDUsize" },
    .field { kind := (.unsigned (.number 16)), name := "avgPDUsize" },
    .field { kind := (.unsigned (.number 32)), name := "maxbitrate" },
    .field { kind := (.unsigned (.number 32)), name := "avgbitrate" },
    .field { kind := (.unsigned (.number 32)), name := "sreserved", value := some (.number 0) }]

/-- `maxPDUsize` -/
def HintMediaHeaderBox.maxPDUsize : Name Nat := ⟨"maxPDUsize"⟩

/-- `avgPDUsize` -/
def HintMediaHeaderBox.avgPDUsize : Name Nat := ⟨"avgPDUsize"⟩

/-- `maxbitrate` -/
def HintMediaHeaderBox.maxbitrate : Name Nat := ⟨"maxbitrate"⟩

/-- `avgbitrate` -/
def HintMediaHeaderBox.avgbitrate : Name Nat := ⟨"avgbitrate"⟩

/-- `sreserved` -/
def HintMediaHeaderBox.sreserved : Name Nat := ⟨"sreserved"⟩

/-- 12.4.4.2 -/
def HintSampleEntry : Class where
  name := "HintSampleEntry"
  parent := some ⟨"SampleEntry", [(none, (.name "protocol"))]⟩
  body := []

/-- 12.5.3.2 -/
def PlainTextSampleEntry : Class where
  name := "PlainTextSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := []

/-- 12.5.3.2 -/
def SimpleTextSampleEntry : Class where
  name := "SimpleTextSampleEntry"
  parent := some ⟨"PlainTextSampleEntry", [(none, (.code "stxt"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "content_encoding", isOptional := true },
    .field { kind := (.text "utf8string"), name := "mime_format" },
    .field { kind := (.class_ ⟨"TextConfigBox", []⟩), name := "TextConfigBox", isOptional := true }]

/-- `content_encoding` -/
def SimpleTextSampleEntry.content_encoding : Name ByteArray := ⟨"content_encoding"⟩

/-- `mime_format` -/
def SimpleTextSampleEntry.mime_format : Name ByteArray := ⟨"mime_format"⟩

/-- `TextConfigBox` -/
def SimpleTextSampleEntry.TextConfigBox : Name Value := ⟨"TextConfigBox"⟩

/-- 12.6.2.2 -/
def SubtitleMediaHeaderBox : Class where
  name := "SubtitleMediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "sthd")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := []

/-- 12.6.3.2 -/
def SubtitleSampleEntry : Class where
  name := "SubtitleSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := []

/-- 12.6.3.2 -/
def XMLSubtitleSampleEntry : Class where
  name := "XMLSubtitleSampleEntry"
  parent := some ⟨"SubtitleSampleEntry", [(none, (.code "stpp"))]⟩
  body := [
    .field { kind := (.text "utf8list"), name := "namespace" },
    .field { kind := (.text "utf8list"), name := "schema_location", isOptional := true },
    .field { kind := (.text "utf8list"), name := "auxiliary_mime_types" }]

/-- `namespace` -/
def XMLSubtitleSampleEntry.namespace : Name ByteArray := ⟨"namespace"⟩

/-- `schema_location` -/
def XMLSubtitleSampleEntry.schema_location : Name ByteArray := ⟨"schema_location"⟩

/-- `auxiliary_mime_types` -/
def XMLSubtitleSampleEntry.auxiliary_mime_types : Name ByteArray := ⟨"auxiliary_mime_types"⟩

/-- 12.6.3.2 -/
def TextSubtitleSampleEntry : Class where
  name := "TextSubtitleSampleEntry"
  parent := some ⟨"SubtitleSampleEntry", [(none, (.code "sbtt"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "content_encoding", isOptional := true },
    .field { kind := (.text "utf8string"), name := "mime_format" },
    .field { kind := (.class_ ⟨"TextConfigBox", []⟩), name := "TextConfigBox", isOptional := true }]

/-- `content_encoding` -/
def TextSubtitleSampleEntry.content_encoding : Name ByteArray := ⟨"content_encoding"⟩

/-- `mime_format` -/
def TextSubtitleSampleEntry.mime_format : Name ByteArray := ⟨"mime_format"⟩

/-- `TextConfigBox` -/
def TextSubtitleSampleEntry.TextConfigBox : Name Value := ⟨"TextConfigBox"⟩

/-- 12.7.3.2 -/
def FontSampleEntry : Class where
  name := "FontSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := []

/-- 12.8.4.1 -/
def BoxedMetadataSampleEntry : Class where
  name := "BoxedMetadataSampleEntry"
  parent := some ⟨"MetaDataSampleEntry", [(none, (.code "mebx"))]⟩
  body := [
    .field { kind := (.class_ ⟨"MetadataKeyTableBox", []⟩), name := "MetadataKeyTableBox" },
    .field { kind := (.class_ ⟨"BitRateBox", []⟩), name := "BitRateBox", isOptional := true }]

/-- `MetadataKeyTableBox` -/
def BoxedMetadataSampleEntry.MetadataKeyTableBox : Name Value := ⟨"MetadataKeyTableBox"⟩

/-- `BitRateBox` -/
def BoxedMetadataSampleEntry.BitRateBox : Name Value := ⟨"BitRateBox"⟩

/-- 12.8.4.2 -/
def MetadataKeyTableBox : Class where
  name := "MetadataKeyTableBox"
  parent := some ⟨"Box", [(none, (.code "keys"))]⟩
  body := [
    .field { kind := (.class_ ⟨"MetadataKeyBox", []⟩), name := "MetadataKeyBox", size := some none }]

/-- `MetadataKeyBox` -/
def MetadataKeyTableBox.MetadataKeyBox : Name (List Value) := ⟨"MetadataKeyBox"⟩

/-- 12.8.4.3.2 -/
def MetadataKeyBox : Class where
  name := "MetadataKeyBox"
  parent := some ⟨"Box", [(none, (.name "local_key_id"))]⟩
  body := [
    .field { kind := (.class_ ⟨"MetadataKeyDeclarationBox", []⟩), name := "MetadataKeyDeclarationBox" },
    .field { kind := (.class_ ⟨"MetadataLocaleBox", []⟩), name := "MetadataLocaleBox", isOptional := true },
    .field { kind := (.class_ ⟨"MetadataSetupBox", []⟩), name := "MetadataSetupBox", isOptional := true }]

/-- `MetadataKeyDeclarationBox` -/
def MetadataKeyBox.MetadataKeyDeclarationBox : Name Value := ⟨"MetadataKeyDeclarationBox"⟩

/-- `MetadataLocaleBox` -/
def MetadataKeyBox.MetadataLocaleBox : Name Value := ⟨"MetadataLocaleBox"⟩

/-- `MetadataSetupBox` -/
def MetadataKeyBox.MetadataSetupBox : Name Value := ⟨"MetadataSetupBox"⟩

/-- 12.8.4.4.2 -/
def MetadataKeyDeclarationBox : Class where
  name := "MetadataKeyDeclarationBox"
  parent := some ⟨"Box", [(none, (.code "keyd"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "key_namespace" },
    .field { kind := (.unsigned (.number 8)), name := "key_value", size := some none }]

/-- `key_namespace` -/
def MetadataKeyDeclarationBox.key_namespace : Name Nat := ⟨"key_namespace"⟩

/-- `key_value` -/
def MetadataKeyDeclarationBox.key_value : Name ByteArray := ⟨"key_value"⟩

/-- 12.8.4.5.2 -/
def MetadataLocaleBox : Class where
  name := "MetadataLocaleBox"
  parent := some ⟨"Box", [(none, (.code "loca"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "locale_string" }]

/-- `locale_string` -/
def MetadataLocaleBox.locale_string : Name ByteArray := ⟨"locale_string"⟩

/-- 12.8.4.6.2 -/
def MetadataSetupBox : Class where
  name := "MetadataSetupBox"
  parent := some ⟨"Box", [(none, (.code "setu"))]⟩
  body := []

/-- 12.9.2.2 -/
def VolumetricVisualMediaHeaderBox : Class where
  name := "VolumetricVisualMediaHeaderBox"
  parent := some ⟨"FullBox", [(none, (.code "vvhd")), (none, (.number 0)), (none, (.number 0))]⟩
  body := []

/-- 12.9.3.2 -/
def VolumetricVisualSampleEntry : Class where
  name := "VolumetricVisualSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "compressorname", size := some (some (.number 32)) }]

/-- `compressorname` -/
def VolumetricVisualSampleEntry.compressorname : Name ByteArray := ⟨"compressorname"⟩

/-- 12.10.3.2 -/
def HapticSampleEntry : Class where
  name := "HapticSampleEntry"
  parameters := ["codingname"]
  parent := some ⟨"SampleEntry", [(none, (.name "codingname"))]⟩
  body := [
    .field { kind := (.class_ ⟨"Box", []⟩), name := "otherboxes", size := some none }]

/-- `otherboxes` -/
def HapticSampleEntry.otherboxes : Name (List Value) := ⟨"otherboxes"⟩

/-- 13.4.2.2 -/
def ProtectionSchemeInfoBox : Class where
  name := "ProtectionSchemeInfoBox"
  parameters := ["fmt"]
  parent := some ⟨"Box", [(none, (.code "sinf"))]⟩
  body := [
    .field { kind := (.class_ ⟨"OriginalFormatBox", [(none, (.name "fmt"))]⟩), name := "original_format" },
    .field { kind := (.class_ ⟨"SchemeTypeBox", []⟩), name := "scheme_type_box", isOptional := true },
    .field { kind := (.class_ ⟨"SchemeInformationBox", []⟩), name := "info", isOptional := true }]

/-- `original_format` -/
def ProtectionSchemeInfoBox.original_format : Name Value := ⟨"original_format"⟩

/-- `scheme_type_box` -/
def ProtectionSchemeInfoBox.scheme_type_box : Name Value := ⟨"scheme_type_box"⟩

/-- `info` -/
def ProtectionSchemeInfoBox.info : Name Value := ⟨"info"⟩

/-- 13.4.3.2 -/
def OriginalFormatBox : Class where
  name := "OriginalFormatBox"
  parameters := ["codingname"]
  parent := some ⟨"Box", [(none, (.code "frma"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "data_format", value := some (.name "codingname") }]

/-- `data_format` -/
def OriginalFormatBox.data_format : Name Nat := ⟨"data_format"⟩

/-- 13.4.6.2 -/
def SchemeTypeBox : Class where
  name := "SchemeTypeBox"
  parent := some ⟨"FullBox", [(none, (.code "schm")), (none, (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "scheme_type" },
    .field { kind := (.unsigned (.number 32)), name := "scheme_version" },
    .if_ (.two .bitAnd (.name "flags") (.number 1)) [
      .field { kind := (.text "utf8string"), name := "scheme_uri" }] []]

/-- `scheme_type` -/
def SchemeTypeBox.scheme_type : Name Nat := ⟨"scheme_type"⟩

/-- `scheme_version` -/
def SchemeTypeBox.scheme_version : Name Nat := ⟨"scheme_version"⟩

/-- `scheme_uri` -/
def SchemeTypeBox.scheme_uri : Name ByteArray := ⟨"scheme_uri"⟩

/-- 13.4.7.2 -/
def SchemeInformationBox : Class where
  name := "SchemeInformationBox"
  parent := some ⟨"Box", [(none, (.code "schi"))]⟩
  body := [
    .field { kind := (.class_ ⟨"Box", []⟩), name := "scheme_specific_data", size := some none }]

/-- `scheme_specific_data` -/
def SchemeInformationBox.scheme_specific_data : Name (List Value) := ⟨"scheme_specific_data"⟩

/-- 13.4.8.2 -/
def ScrambleSchemeInfoBox : Class where
  name := "ScrambleSchemeInfoBox"
  parent := some ⟨"Box", [(none, (.code "scrb"))]⟩
  body := [
    .field { kind := (.class_ ⟨"SchemeTypeBox", []⟩), name := "scheme_type_box" },
    .field { kind := (.class_ ⟨"SchemeInformationBox", []⟩), name := "info", isOptional := true }]

/-- `scheme_type_box` -/
def ScrambleSchemeInfoBox.scheme_type_box : Name Value := ⟨"scheme_type_box"⟩

/-- `info` -/
def ScrambleSchemeInfoBox.info : Name Value := ⟨"info"⟩

/-- 13.5.3.2 -/
def RestrictedSchemeInfoBox : Class where
  name := "RestrictedSchemeInfoBox"
  parameters := ["fmt"]
  parent := some ⟨"Box", [(none, (.code "rinf"))]⟩
  body := [
    .field { kind := (.class_ ⟨"OriginalFormatBox", [(none, (.name "fmt"))]⟩), name := "original_format" },
    .field { kind := (.class_ ⟨"SchemeTypeBox", []⟩), name := "scheme_type_box" },
    .field { kind := (.class_ ⟨"SchemeInformationBox", []⟩), name := "info", isOptional := true }]

/-- `original_format` -/
def RestrictedSchemeInfoBox.original_format : Name Value := ⟨"original_format"⟩

/-- `scheme_type_box` -/
def RestrictedSchemeInfoBox.scheme_type_box : Name Value := ⟨"scheme_type_box"⟩

/-- `info` -/
def RestrictedSchemeInfoBox.info : Name Value := ⟨"info"⟩

/-- 13.5.4.2.2 -/
def StereoVideoBox : Class where
  name := "StereoVideoBox"
  parent := some ⟨"FullBox", [(none, (.code "stvi")), (some "version", (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 30)), name := "reserved" },
    .field { kind := (.unsigned (.number 2)), name := "single_view_allowed" },
    .field { kind := (.unsigned (.number 32)), name := "stereo_scheme" },
    .field { kind := (.unsigned (.number 32)), name := "length" },
    .field { kind := (.unsigned (.number 8)), name := "stereo_indication_type", size := some (some (.name "length")) },
    .field { kind := (.class_ ⟨"Box", []⟩), name := "any_box", size := some none, isOptional := true }]

/-- `reserved` -/
def StereoVideoBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `single_view_allowed` -/
def StereoVideoBox.single_view_allowed : Name Nat := ⟨"single_view_allowed"⟩

/-- `stereo_scheme` -/
def StereoVideoBox.stereo_scheme : Name Nat := ⟨"stereo_scheme"⟩

/-- `length` -/
def StereoVideoBox.length : Name Nat := ⟨"length"⟩

/-- `stereo_indication_type` -/
def StereoVideoBox.stereo_indication_type : Name ByteArray := ⟨"stereo_indication_type"⟩

/-- `any_box` -/
def StereoVideoBox.any_box : Name (List Value) := ⟨"any_box"⟩

/-- 13.5.5.2 -/
def CompatibleSchemeTypeBox : Class where
  name := "CompatibleSchemeTypeBox"
  parent := some ⟨"FullBox", [(none, (.code "csch")), (none, (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "scheme_type" },
    .field { kind := (.unsigned (.number 32)), name := "scheme_version" },
    .if_ (.two .bitAnd (.name "flags") (.number 1)) [
      .field { kind := (.text "utf8string"), name := "scheme_uri" }] []]

/-- `scheme_type` -/
def CompatibleSchemeTypeBox.scheme_type : Name Nat := ⟨"scheme_type"⟩

/-- `scheme_version` -/
def CompatibleSchemeTypeBox.scheme_version : Name Nat := ⟨"scheme_version"⟩

/-- `scheme_uri` -/
def CompatibleSchemeTypeBox.scheme_uri : Name ByteArray := ⟨"scheme_uri"⟩

/-- 13.5.6.2.2 -/
def SamplePackingInformationBox : Class where
  name := "SamplePackingInformationBox"
  parent := some ⟨"FullBox", [(none, (.code "spki")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "mode" }]

/-- `mode` -/
def SamplePackingInformationBox.mode : Name Nat := ⟨"mode"⟩

/-- 13.6.2 -/
def IncompleteAVCSampleEntry : Class where
  name := "IncompleteAVCSampleEntry"
  parent := some ⟨"VisualSampleEntry", [(none, (.code "icpv"))]⟩
  body := [
    .field { kind := (.class_ ⟨"CompleteTrackInfoBox", []⟩), name := "CompleteTrackInfoBox" },
    .field { kind := (.class_ ⟨"AVCConfigurationBox", []⟩), name := "config" }]

/-- `CompleteTrackInfoBox` -/
def IncompleteAVCSampleEntry.CompleteTrackInfoBox : Name Value := ⟨"CompleteTrackInfoBox"⟩

/-- `config` -/
def IncompleteAVCSampleEntry.config : Name Value := ⟨"config"⟩

/-- 13.6.3.2 -/
def CompleteTrackInfoBox : Class where
  name := "CompleteTrackInfoBox"
  parameters := ["fmt"]
  parent := some ⟨"Box", [(none, (.code "cinf"))]⟩
  body := [
    .field { kind := (.class_ ⟨"OriginalFormatBox", [(none, (.name "fmt"))]⟩), name := "original_format" }]

/-- `original_format` -/
def CompleteTrackInfoBox.original_format : Name Value := ⟨"original_format"⟩

/-- All classes of the text. -/
def classes : List Class := [
  BoxHeader, Box, FullBoxHeader, FullBox, GeneralTypeBox, FileTypeBox, TypeCombinationBox, ExtendedTypeBox, MediaDataBox, FreeSpaceBox,
  ProgressiveDownloadInfoBox, IdentifiedMediaDataBox, MovieBox, MovieHeaderBox, TrackBox, TrackHeaderBox, TrackReferenceBox, TrackReferenceTypeBox,
  TrackGroupBox, TrackGroupTypeBox, StereoVideoGroupBox, TrackTypeBox, MediaBox, MediaHeaderBox, HandlerBox, MediaInformationBox, NullMediaHeaderBox,
  ExtendedLanguageBox, SampleTableBox, SampleEntry, BitRateBox, SampleDescriptionBox, DegradationPriorityBox, TimeToSampleBox, CompositionOffsetBox,
  CompositionToDecodeBox, SyncSampleBox, ShadowSyncSampleBox, SampleDependencyTypeBox, EditBox, EditListBox, DataInformationBox, DataEntryBaseBox,
  DataEntryUrlBox, DataEntryUrnBox, DataEntryImdaBox, DataEntrySeqNumImdaBox, DataReferenceBox, SampleSizeBox, CompactSampleSizeBox, SampleToChunkBox,
  ChunkOffsetBox, ChunkLargeOffsetBox, PaddingBitsBox, SubSampleInformationBox, SampleAuxiliaryInformationSizesBox, SampleAuxiliaryInformationOffsetsBox,
  SubSampleReferenceTableBox, MovieExtendsBox, MovieExtendsHeaderBox, TrackExtendsBox, MovieFragmentBox, MovieFragmentHeaderBox, TrackFragmentBox,
  TrackFragmentHeaderBox, TrackRunBox, MovieFragmentRandomAccessBox, TrackFragmentRandomAccessBox, MovieFragmentRandomAccessOffsetBox,
  TrackFragmentBaseMediaDecodeTimeBox, LevelAssignmentBox, TrackExtensionPropertiesBox, AlternativeStartupSequencePropertiesBox,
  RedundantSampleOriginalTimingBox, SampleToGroupBox, SampleGroupDescriptionEntry, VisualSampleGroupEntry, AudioSampleGroupEntry, HintSampleGroupEntry,
  SubtitleSampleGroupEntry, TextSampleGroupEntry, MetadataSampleGroupEntry, HapticSampleGroupEntry, VolumetricVisualSampleGroupEntry,
  SampleGroupDescriptionBox, CompactSampleToGroupBox, UserDataBox, CopyrightBox, TrackSelectionBox, KindBox, LabelBox, MetaBox, XMLBox, BinaryXMLBox,
  ItemLocationBox, PrimaryItemBox, ItemProtectionBox, ItemInfoExtension, FDItemInfoExtension, ItemInfoEntry, ItemInfoBox, ItemDataBox,
  SingleItemTypeReferenceBox, SingleItemTypeReferenceBoxLarge, ItemReferenceBox, ItemProperty, ItemFullProperty, ItemPropertyContainerBox,
  ItemPropertyAssociationBox, ItemPropertiesBox, BrandProperty, HandlerProperty, T35Item, PartitionEntry, FDItemInformationBox, FilePartitionBox,
  FECReservoirBox, FDSessionGroupBox, GroupIdToNameBox, FileReservoirBox, SubTrackBox, SubTrackInformationBox, SubTrackDefinitionBox,
  SubTrackSampleGroupBox, SegmentTypeBox, SegmentIndexBox, SubsegmentIndexBox, ProducerReferenceTimeBox, GroupsListBox, EntityToGroupBox,
  PreselectionGroupBox, CompressedBox, OriginalFileTypeBox, CompressedMovieBox, CompressedMovieFragmentBox, CompressedSegmentIndexBox,
  CompressedSubsegmentIndexBox, RtpHintSampleEntry, timescaleentry, timeoffset, sequenceoffset, SrtpHintSampleEntry, SRTPProcessBox, RTPsample,
  RTPpacket, RTPconstructor, RTPnoopconstructor, RTPimmediateconstructor, RTPsampleconstructor, RTPsampledescriptionconstructor, moviehintinformation,
  rtpmoviehintinformation, trackhintinformation, rtptracksdphintinformation, hintstatisticsbox, hintBytesSent_trpy, hintPacketsSent_nump,
  hintBytesSent_tpyl, hintBytesSent_totl, hintPacketsSent_npck, hintBytesSent_tpay, hintmaxrate, hintmediaBytesSent, hintimmediateBytesSent,
  hintrepeatedBytesSent, hintminrelativetime, hintmaxrelativetime, hintlargestpacket, hintlongestpacket, hintpayloadID, FDHintSampleEntry, FDsample,
  FDpacketBox, LCTheaderTemplate, LCTheaderextension, FDconstructor, FDnoopconstructor, FDimmediateconstructor, FDsampleconstructor, FDitemconstructor,
  FDitemconstructorLarge, FDxmlboxconstructor, ExtraDataBox, FECInformationBox, MPEG2TSReceptionSampleEntry, MPEG2TSServerSampleEntry,
  MPEG2TSSampleEntry, PATBox, PMTBox, ODBox, TSTimingBox, InitialSampleTimeBox, MPEG2TSConstructor, MPEG2TSImmediateConstructor,
  MPEG2TSSampleConstructor, MPEG2TSPacketRepresentation, MPEG2TSSample, ProtectedMPEG2TransportStreamSampleEntry, ReceivedRtpHintSampleEntry,
  timestampsynchrony, ReceivedSsrcBox, rtphdrextTLV, receivedCSRC, receivedRTCPpacket, receivedRTCPsample, ReceivedSrtpHintSampleEntry,
  ReceivedCryptoContextIdBox, RolloverCounterBox, VisualRollRecoveryEntry, AudioRollRecoveryEntry, AudioPreRollEntry, RateShareEntry,
  AlternativeStartupEntry, VisualRandomAccessEntry, TemporalLevelEntry, SAPEntry, SampleToMetadataItemEntry, VisualDRAPEntry, PixelAspectRatioEntry,
  CleanApertureEntry, VisualEdrapEntry, EssentialDescriptionsHierarchyEntry, T35SampleGroupEntry, VideoMediaHeaderBox, VisualSampleEntry,
  PixelAspectRatioBox, CleanApertureBox, ColourInformationBox, ContentLightLevelBox, MasteringDisplayColourVolumeBox, ContentColourVolumeBox,
  AmbientViewingEnvironmentBox, SoundMediaHeaderBox, AudioSampleEntry, SamplingRateBox, AudioSampleEntryV1, ChannelLayoutZero, ChannelLayout,
  DownMixInstructions, LoudnessBaseBox, TrackLoudnessInfo, AlbumLoudnessInfo, LoudnessBox, AudioRenderingIndicationBox, AudioElementBox,
  AudioElementDescriptionBox, AudioElementPosInteractivityPolar, AudioElementProminenceInteractivity, AudioElementSelectionBox,
  AudioElementSelectionDescriptionBox, MetaDataSampleEntry, XMLMetaDataSampleEntry, TextConfigBox, TextMetaDataSampleEntry, MIMEBox, URIBox, URIInitBox,
  URIMetaSampleEntry, HintMediaHeaderBox, HintSampleEntry, PlainTextSampleEntry, SimpleTextSampleEntry, SubtitleMediaHeaderBox, SubtitleSampleEntry,
  XMLSubtitleSampleEntry, TextSubtitleSampleEntry, FontSampleEntry, BoxedMetadataSampleEntry, MetadataKeyTableBox, MetadataKeyBox,
  MetadataKeyDeclarationBox, MetadataLocaleBox, MetadataSetupBox, VolumetricVisualMediaHeaderBox, VolumetricVisualSampleEntry, HapticSampleEntry,
  ProtectionSchemeInfoBox, OriginalFormatBox, SchemeTypeBox, SchemeInformationBox, ScrambleSchemeInfoBox, RestrictedSchemeInfoBox, StereoVideoBox,
  CompatibleSchemeTypeBox, SamplePackingInformationBox, IncompleteAVCSampleEntry, CompleteTrackInfoBox]

/-- The functions that they call. -/
def functions : List (String × (List Int → Option Int)) := [("f", function_f)]

end Mp4.Gen.Iso14496_12
