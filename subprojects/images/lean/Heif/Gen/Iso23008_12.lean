import Raster.Sdl

/-!
# ISO/IEC 23008-12, the image file format, with its amendments

The classes of its boxes, by the section in which each stands. A program writes this from the text.
-/

namespace Heif.Gen.Iso23008_12

open Raster.Sdl

/-- 6.5.3.2 -/
def ImageSpatialExtentsProperty : Class where
  name := "ImageSpatialExtentsProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "ispe")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "image_width" },
    .field { kind := (.unsigned (.number 32)), name := "image_height" }]

/-- `image_width` -/
def ImageSpatialExtentsProperty.image_width : Name Nat := ⟨"image_width"⟩

/-- `image_height` -/
def ImageSpatialExtentsProperty.image_height : Name Nat := ⟨"image_height"⟩

/-- 6.5.7.2 -/
def RelativeLocationProperty : Class where
  name := "RelativeLocationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "rloc")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "horizontal_offset" },
    .field { kind := (.unsigned (.number 32)), name := "vertical_offset" }]

/-- `horizontal_offset` -/
def RelativeLocationProperty.horizontal_offset : Name Nat := ⟨"horizontal_offset"⟩

/-- `vertical_offset` -/
def RelativeLocationProperty.vertical_offset : Name Nat := ⟨"vertical_offset"⟩

/-- 6.5.10.2 -/
def ImageRotation : Class where
  name := "ImageRotation"
  parent := some ⟨"ItemProperty", [(none, (.code "irot"))]⟩
  body := [
    .field { kind := (.unsigned (.number 6)), name := "reserved" },
    .field { kind := (.unsigned (.number 2)), name := "angle" }]

/-- `reserved` -/
def ImageRotation.reserved : Name Nat := ⟨"reserved"⟩

/-- `angle` -/
def ImageRotation.angle : Name Nat := ⟨"angle"⟩

/-- 6.5.11.2 -/
def LayerSelectorProperty : Class where
  name := "LayerSelectorProperty"
  parent := some ⟨"ItemProperty", [(none, (.code "lsel"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "layer_id" }]

/-- `layer_id` -/
def LayerSelectorProperty.layer_id : Name Nat := ⟨"layer_id"⟩

/-- 6.5.12.2 -/
def ImageMirror : Class where
  name := "ImageMirror"
  parent := some ⟨"ItemProperty", [(none, (.code "imir"))]⟩
  body := [
    .field { kind := (.unsigned (.number 7)), name := "reserved" },
    .field { kind := (.unsigned (.number 1)), name := "axis" }]

/-- `reserved` -/
def ImageMirror.reserved : Name Nat := ⟨"reserved"⟩

/-- `axis` -/
def ImageMirror.axis : Name Nat := ⟨"axis"⟩

/-- 6.5.13.2 -/
def ImageScaling : Class where
  name := "ImageScaling"
  parent := some ⟨"ItemFullProperty", [(none, (.code "iscl")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "target_width_numerator" },
    .field { kind := (.unsigned (.number 16)), name := "target_width_denominator" },
    .field { kind := (.unsigned (.number 16)), name := "target_height_numerator" },
    .field { kind := (.unsigned (.number 16)), name := "target_height_denominator" }]

/-- `target_width_numerator` -/
def ImageScaling.target_width_numerator : Name Nat := ⟨"target_width_numerator"⟩

/-- `target_width_denominator` -/
def ImageScaling.target_width_denominator : Name Nat := ⟨"target_width_denominator"⟩

/-- `target_height_numerator` -/
def ImageScaling.target_height_numerator : Name Nat := ⟨"target_height_numerator"⟩

/-- `target_height_denominator` -/
def ImageScaling.target_height_denominator : Name Nat := ⟨"target_height_denominator"⟩

/-- 6.5.17.2 -/
def RequiredReferenceTypesProperty : Class where
  name := "RequiredReferenceTypesProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "rref")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "reference_type_count" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "reference_type_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "reference_type", place := some (.name "i") }]]

/-- `reference_type_count` -/
def RequiredReferenceTypesProperty.reference_type_count : Name Nat := ⟨"reference_type_count"⟩

/-- `i` -/
def RequiredReferenceTypesProperty.i : Name (List Fields) := ⟨"i"⟩

/-- `reference_type` -/
def RequiredReferenceTypesProperty.reference_type : Name Nat := ⟨"reference_type"⟩

/-- 6.5.18.2 -/
def CreationTimeProperty : Class where
  name := "CreationTimeProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "crtt")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "creation_time" }]

/-- `creation_time` -/
def CreationTimeProperty.creation_time : Name Nat := ⟨"creation_time"⟩

/-- 6.5.19.2 -/
def ModificationTimeProperty : Class where
  name := "ModificationTimeProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "mdft")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 64)), name := "modification_time" }]

/-- `modification_time` -/
def ModificationTimeProperty.modification_time : Name Nat := ⟨"modification_time"⟩

/-- 6.5.20.2 -/
def UserDescriptionProperty : Class where
  name := "UserDescriptionProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "udes")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "lang" },
    .field { kind := (.text "utf8string"), name := "name" },
    .field { kind := (.text "utf8string"), name := "description" },
    .field { kind := (.text "utf8string"), name := "tags" }]

/-- `lang` -/
def UserDescriptionProperty.lang : Name ByteArray := ⟨"lang"⟩

/-- `name` -/
def UserDescriptionProperty.name : Name ByteArray := ⟨"name"⟩

/-- `description` -/
def UserDescriptionProperty.description : Name ByteArray := ⟨"description"⟩

/-- `tags` -/
def UserDescriptionProperty.tags : Name ByteArray := ⟨"tags"⟩

/-- 6.5.21.2 -/
def AccessibilityTextProperty : Class where
  name := "AccessibilityTextProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "altt")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "alt_text" },
    .field { kind := (.text "utf8string"), name := "alt_lang" }]

/-- `alt_text` -/
def AccessibilityTextProperty.alt_text : Name ByteArray := ⟨"alt_text"⟩

/-- `alt_lang` -/
def AccessibilityTextProperty.alt_lang : Name ByteArray := ⟨"alt_lang"⟩

/-- 6.5.22.2 -/
def AutoExposureProperty : Class where
  name := "AutoExposureProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "aebr")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "exposure_step" },
    .field { kind := (.signed (.number 8)), name := "exposure_numerator" }]

/-- `exposure_step` -/
def AutoExposureProperty.exposure_step : Name Int := ⟨"exposure_step"⟩

/-- `exposure_numerator` -/
def AutoExposureProperty.exposure_numerator : Name Int := ⟨"exposure_numerator"⟩

/-- 6.5.23.2 -/
def WhiteBalanceProperty : Class where
  name := "WhiteBalanceProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "wbbr")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "blue_amber" },
    .field { kind := (.signed (.number 8)), name := "green_magenta" }]

/-- `blue_amber` -/
def WhiteBalanceProperty.blue_amber : Name Nat := ⟨"blue_amber"⟩

/-- `green_magenta` -/
def WhiteBalanceProperty.green_magenta : Name Int := ⟨"green_magenta"⟩

/-- 6.5.24.2 -/
def FocusProperty : Class where
  name := "FocusProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "fobr")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "focus_distance_numerator" },
    .field { kind := (.unsigned (.number 16)), name := "focus_distance_denominator" }]

/-- `focus_distance_numerator` -/
def FocusProperty.focus_distance_numerator : Name Nat := ⟨"focus_distance_numerator"⟩

/-- `focus_distance_denominator` -/
def FocusProperty.focus_distance_denominator : Name Nat := ⟨"focus_distance_denominator"⟩

/-- 6.5.25.2 -/
def FlashExposureProperty : Class where
  name := "FlashExposureProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "afbr")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "flash_exposure_numerator" },
    .field { kind := (.signed (.number 8)), name := "flash_exposure_denominator" }]

/-- `flash_exposure_numerator` -/
def FlashExposureProperty.flash_exposure_numerator : Name Int := ⟨"flash_exposure_numerator"⟩

/-- `flash_exposure_denominator` -/
def FlashExposureProperty.flash_exposure_denominator : Name Int := ⟨"flash_exposure_denominator"⟩

/-- 6.5.26.2 -/
def DepthOfFieldProperty : Class where
  name := "DepthOfFieldProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "dobr")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "f_stop_numerator" },
    .field { kind := (.signed (.number 8)), name := "f_stop_denominator" }]

/-- `f_stop_numerator` -/
def DepthOfFieldProperty.f_stop_numerator : Name Int := ⟨"f_stop_numerator"⟩

/-- `f_stop_denominator` -/
def DepthOfFieldProperty.f_stop_denominator : Name Int := ⟨"f_stop_denominator"⟩

/-- 6.5.27.2 -/
def PanoramaProperty : Class where
  name := "PanoramaProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "pano")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "panorama_direction" },
    .if_ (.two .and (.two .atLeast (.name "panorama_direction") (.number 4)) (.two .atMost (.name "panorama_direction") (.number 5))) [
      .field { kind := (.unsigned (.number 8)), name := "rows_minus_one" },
      .field { kind := (.unsigned (.number 8)), name := "columns_minus_one" }] []]

/-- `panorama_direction` -/
def PanoramaProperty.panorama_direction : Name Nat := ⟨"panorama_direction"⟩

/-- `rows_minus_one` -/
def PanoramaProperty.rows_minus_one : Name Nat := ⟨"rows_minus_one"⟩

/-- `columns_minus_one` -/
def PanoramaProperty.columns_minus_one : Name Nat := ⟨"columns_minus_one"⟩

/-- 6.5.29.2 -/
def TargetOlsProperty : Class where
  name := "TargetOlsProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "tols")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "target_ols_idx" }]

/-- `target_ols_idx` -/
def TargetOlsProperty.target_ols_idx : Name Nat := ⟨"target_ols_idx"⟩

/-- 6.5.30.2 -/
def WipeTransitionEffectProperty : Class where
  name := "WipeTransitionEffectProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "wipe")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "transition_direction" }]

/-- `transition_direction` -/
def WipeTransitionEffectProperty.transition_direction : Name Nat := ⟨"transition_direction"⟩

/-- 6.5.31.2 -/
def ZoomTransitionEffectProperty : Class where
  name := "ZoomTransitionEffectProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "zoom")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "transition_direction" },
    .field { kind := (.unsigned (.number 7)), name := "transition_shape" }]

/-- `transition_direction` -/
def ZoomTransitionEffectProperty.transition_direction : Name Nat := ⟨"transition_direction"⟩

/-- `transition_shape` -/
def ZoomTransitionEffectProperty.transition_shape : Name Nat := ⟨"transition_shape"⟩

/-- 6.5.32.2 -/
def FadeTransitionEffectProperty : Class where
  name := "FadeTransitionEffectProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "fade")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "transition_direction" }]

/-- `transition_direction` -/
def FadeTransitionEffectProperty.transition_direction : Name Nat := ⟨"transition_direction"⟩

/-- 6.5.33.2 -/
def SplitTransitionEffectProperty : Class where
  name := "SplitTransitionEffectProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "splt")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "transition_direction" }]

/-- `transition_direction` -/
def SplitTransitionEffectProperty.transition_direction : Name Nat := ⟨"transition_direction"⟩

/-- 6.5.34.2 -/
def SuggestedTransitionPeriodProperty : Class where
  name := "SuggestedTransitionPeriodProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "stpe")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "transition_period" }]

/-- `transition_period` -/
def SuggestedTransitionPeriodProperty.transition_period : Name Nat := ⟨"transition_period"⟩

/-- 6.5.35.2 -/
def SuggestedTimeDisplayDurationProperty : Class where
  name := "SuggestedTimeDisplayDurationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "ssld")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "duration" }]

/-- `duration` -/
def SuggestedTimeDisplayDurationProperty.duration : Name Nat := ⟨"duration"⟩

/-- 6.5.37.2 -/
def ProgressiveDerivedImageItemInformationProperty : Class where
  name := "ProgressiveDerivedImageItemInformationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "prdi")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .or (.two .equal (.two .bitAnd (.name "flags") (.name "one_item_per_step")) (.number 0)) (.two .bitAnd (.name "flags") (.name "alternative_is_candidate"))) [
      .field { kind := (.unsigned (.number 16)), name := "step_count" }] [],
    .if_ (.two .equal (.two .bitAnd (.name "flags") (.name "one_item_per_step")) (.number 0)) [
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "step_count"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 16)), name := "item_count" }]] []]

/-- `step_count` -/
def ProgressiveDerivedImageItemInformationProperty.step_count : Name Nat := ⟨"step_count"⟩

/-- `i` -/
def ProgressiveDerivedImageItemInformationProperty.i : Name (List Fields) := ⟨"i"⟩

/-- `item_count` -/
def ProgressiveDerivedImageItemInformationProperty.item_count : Name Nat := ⟨"item_count"⟩

/-- 6.5.38.2 -/
def SingleStreamProperty : Class where
  name := "SingleStreamProperty"
  parent := some ⟨"ItemProperty", [(none, (.code "sstr"))]⟩
  body := []

/-- 6.5.39.2 -/
def CameraExtrinsicMatrixProperty : Class where
  name := "CameraExtrinsicMatrixProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "cmex")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .bitAnd (.name "flags") (.name "pos_x_present")) [
      .field { kind := (.signed (.number 32)), name := "pos_x" }] [],
    .if_ (.two .bitAnd (.name "flags") (.name "pos_y_present")) [
      .field { kind := (.signed (.number 32)), name := "pos_y" }] [],
    .if_ (.two .bitAnd (.name "flags") (.name "pos_z_present")) [
      .field { kind := (.signed (.number 32)), name := "pos_z" }] [],
    .if_ (.two .bitAnd (.name "flags") (.name "orientation_present")) [
      .if_ (.two .equal (.name "version") (.number 0)) [
        .field { kind := (.signed (.choice (.two .bitAnd (.name "flags") (.name "rot_large_field_size")) (.number 32) (.number 16))), name := "quat_x" },
        .field { kind := (.signed (.choice (.two .bitAnd (.name "flags") (.name "rot_large_field_size")) (.number 32) (.number 16))), name := "quat_y" },
        .field { kind := (.signed (.choice (.two .bitAnd (.name "flags") (.name "rot_large_field_size")) (.number 32) (.number 16))), name := "quat_z" }] [
        .if_ (.two .equal (.name "version") (.number 1)) [
          .field { kind := (.class_ ⟨"ViewpointGlobalCoordinateSysRotationStruct", []⟩), name := "rot" }] []]] [],
    .if_ (.two .bitAnd (.name "flags") (.name "id_present")) [
      .field { kind := (.unsigned (.number 32)), name := "id" }] []]

/-- `pos_x` -/
def CameraExtrinsicMatrixProperty.pos_x : Name Int := ⟨"pos_x"⟩

/-- `pos_y` -/
def CameraExtrinsicMatrixProperty.pos_y : Name Int := ⟨"pos_y"⟩

/-- `pos_z` -/
def CameraExtrinsicMatrixProperty.pos_z : Name Int := ⟨"pos_z"⟩

/-- `quat_x` -/
def CameraExtrinsicMatrixProperty.quat_x : Name Int := ⟨"quat_x"⟩

/-- `quat_y` -/
def CameraExtrinsicMatrixProperty.quat_y : Name Int := ⟨"quat_y"⟩

/-- `quat_z` -/
def CameraExtrinsicMatrixProperty.quat_z : Name Int := ⟨"quat_z"⟩

/-- `rot` -/
def CameraExtrinsicMatrixProperty.rot : Name Value := ⟨"rot"⟩

/-- `id` -/
def CameraExtrinsicMatrixProperty.id : Name Nat := ⟨"id"⟩

/-- 6.5.40.2 -/
def CameraIntrinsicMatrixProperty : Class where
  name := "CameraIntrinsicMatrixProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "cmin")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "focal_length_x" },
    .field { kind := (.signed (.number 32)), name := "principal_point_x" },
    .field { kind := (.signed (.number 32)), name := "principal_point_y" },
    .if_ (.two .bitAnd (.name "flags") (.number 1)) [
      .field { kind := (.signed (.number 32)), name := "focal_length_y" },
      .field { kind := (.signed (.number 32)), name := "skew_factor" }] []]

/-- `focal_length_x` -/
def CameraIntrinsicMatrixProperty.focal_length_x : Name Int := ⟨"focal_length_x"⟩

/-- `principal_point_x` -/
def CameraIntrinsicMatrixProperty.principal_point_x : Name Int := ⟨"principal_point_x"⟩

/-- `principal_point_y` -/
def CameraIntrinsicMatrixProperty.principal_point_y : Name Int := ⟨"principal_point_y"⟩

/-- `focal_length_y` -/
def CameraIntrinsicMatrixProperty.focal_length_y : Name Int := ⟨"focal_length_y"⟩

/-- `skew_factor` -/
def CameraIntrinsicMatrixProperty.skew_factor : Name Int := ⟨"skew_factor"⟩

/-- 6.6.2.2.2 -/
def ImageOverlay : Class where
  name := "ImageOverlay"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "version", value := some (.number 0) },
    .field { kind := (.unsigned (.number 8)), name := "flags" },
    .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.number 4))) (some (.two .plus (.name "j") (.number 1))) [
      .field { kind := (.unsigned (.number 16)), name := "canvas_fill_value" }],
    .set "FieldLength" (.two .times (.two .plus (.two .bitAnd (.name "flags") (.number 1)) (.number 1)) (.number 16)),
    .field { kind := (.unsigned (.name "FieldLength")), name := "output_width" },
    .field { kind := (.unsigned (.name "FieldLength")), name := "output_height" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "reference_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.signed (.name "FieldLength")), name := "horizontal_offset" },
      .field { kind := (.signed (.name "FieldLength")), name := "vertical_offset" }]]

/-- `version` -/
def ImageOverlay.version : Name Nat := ⟨"version"⟩

/-- `flags` -/
def ImageOverlay.flags : Name Nat := ⟨"flags"⟩

/-- `j` -/
def ImageOverlay.j : Name (List Fields) := ⟨"j"⟩

/-- `canvas_fill_value` -/
def ImageOverlay.canvas_fill_value : Name Nat := ⟨"canvas_fill_value"⟩

/-- `output_width` -/
def ImageOverlay.output_width : Name Nat := ⟨"output_width"⟩

/-- `output_height` -/
def ImageOverlay.output_height : Name Nat := ⟨"output_height"⟩

/-- `i` -/
def ImageOverlay.i : Name (List Fields) := ⟨"i"⟩

/-- `horizontal_offset` -/
def ImageOverlay.horizontal_offset : Name Int := ⟨"horizontal_offset"⟩

/-- `vertical_offset` -/
def ImageOverlay.vertical_offset : Name Int := ⟨"vertical_offset"⟩

/-- 6.6.2.3.2 -/
def ImageGrid : Class where
  name := "ImageGrid"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "version", value := some (.number 0) },
    .field { kind := (.unsigned (.number 8)), name := "flags" },
    .set "FieldLength" (.two .times (.two .plus (.two .bitAnd (.name "flags") (.number 1)) (.number 1)) (.number 16)),
    .field { kind := (.unsigned (.number 8)), name := "rows_minus_one" },
    .field { kind := (.unsigned (.number 8)), name := "columns_minus_one" },
    .field { kind := (.unsigned (.name "FieldLength")), name := "output_width" },
    .field { kind := (.unsigned (.name "FieldLength")), name := "output_height" }]

/-- `version` -/
def ImageGrid.version : Name Nat := ⟨"version"⟩

/-- `flags` -/
def ImageGrid.flags : Name Nat := ⟨"flags"⟩

/-- `rows_minus_one` -/
def ImageGrid.rows_minus_one : Name Nat := ⟨"rows_minus_one"⟩

/-- `columns_minus_one` -/
def ImageGrid.columns_minus_one : Name Nat := ⟨"columns_minus_one"⟩

/-- `output_width` -/
def ImageGrid.output_width : Name Nat := ⟨"output_width"⟩

/-- `output_height` -/
def ImageGrid.output_height : Name Nat := ⟨"output_height"⟩

/-- 6.8.1.2.2 -/
def VisualEquivalenceEntry : Class where
  name := "VisualEquivalenceEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "eqiv"))]⟩
  body := [
    .field { kind := (.signed (.number 16)), name := "time_offset" },
    .field { kind := (.unsigned (.number 16)), name := "timescale_multiplier" }]

/-- `time_offset` -/
def VisualEquivalenceEntry.time_offset : Name Int := ⟨"time_offset"⟩

/-- `timescale_multiplier` -/
def VisualEquivalenceEntry.timescale_multiplier : Name Nat := ⟨"timescale_multiplier"⟩

/-- 6.8.6.2.2.2 -/
def AutoExposureBracketingEntry : Class where
  name := "AutoExposureBracketingEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "aebr"))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "exposure_step" },
    .field { kind := (.signed (.number 8)), name := "exposure_numerator" }]

/-- `exposure_step` -/
def AutoExposureBracketingEntry.exposure_step : Name Int := ⟨"exposure_step"⟩

/-- `exposure_numerator` -/
def AutoExposureBracketingEntry.exposure_numerator : Name Int := ⟨"exposure_numerator"⟩

/-- 6.8.6.3.2.2 -/
def WhiteBalanceBracketingEntry : Class where
  name := "WhiteBalanceBracketingEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "wbbr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "blue_amber" },
    .field { kind := (.signed (.number 8)), name := "green_magenta" }]

/-- `blue_amber` -/
def WhiteBalanceBracketingEntry.blue_amber : Name Nat := ⟨"blue_amber"⟩

/-- `green_magenta` -/
def WhiteBalanceBracketingEntry.green_magenta : Name Int := ⟨"green_magenta"⟩

/-- 6.8.6.4.2.2 -/
def FocusBracketingEntry : Class where
  name := "FocusBracketingEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "fobr"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "focus_distance_numerator" },
    .field { kind := (.unsigned (.number 16)), name := "focus_distance_denominator" }]

/-- `focus_distance_numerator` -/
def FocusBracketingEntry.focus_distance_numerator : Name Nat := ⟨"focus_distance_numerator"⟩

/-- `focus_distance_denominator` -/
def FocusBracketingEntry.focus_distance_denominator : Name Nat := ⟨"focus_distance_denominator"⟩

/-- 6.8.6.5.2.2 -/
def FlashExposureBracketingEntry : Class where
  name := "FlashExposureBracketingEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "afbr"))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "flash_exposure_numerator" },
    .field { kind := (.signed (.number 8)), name := "flash_exposure_denominator" }]

/-- `flash_exposure_numerator` -/
def FlashExposureBracketingEntry.flash_exposure_numerator : Name Int := ⟨"flash_exposure_numerator"⟩

/-- `flash_exposure_denominator` -/
def FlashExposureBracketingEntry.flash_exposure_denominator : Name Int := ⟨"flash_exposure_denominator"⟩

/-- 6.8.6.6.2.2 -/
def DepthOfFieldBracketingEntry : Class where
  name := "DepthOfFieldBracketingEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "dobr"))]⟩
  body := [
    .field { kind := (.signed (.number 8)), name := "f_stop_numerator" },
    .field { kind := (.signed (.number 8)), name := "f_stop_denominator" }]

/-- `f_stop_numerator` -/
def DepthOfFieldBracketingEntry.f_stop_numerator : Name Int := ⟨"f_stop_numerator"⟩

/-- `f_stop_denominator` -/
def DepthOfFieldBracketingEntry.f_stop_denominator : Name Int := ⟨"f_stop_denominator"⟩

/-- 6.8.8.2.2 -/
def PanoramaEntry : Class where
  name := "PanoramaEntry"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "pano"))]⟩
  body := [
    .field { kind := (.unsigned (.number 16)), name := "frame_number" }]

/-- `frame_number` -/
def PanoramaEntry.frame_number : Name Nat := ⟨"frame_number"⟩

/-- 6.10.2.1.2 -/
def TextLayoutProperty : Class where
  name := "TextLayoutProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "txlo")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .set "field_size" (.two .times (.two .plus (.two .bitAnd (.name "flags") (.number 1)) (.number 1)) (.number 16)),
    .field { kind := (.unsigned (.name "field_size")), name := "reference_width" },
    .field { kind := (.unsigned (.name "field_size")), name := "reference_height" },
    .field { kind := (.signed (.name "field_size")), name := "x" },
    .field { kind := (.signed (.name "field_size")), name := "y" },
    .field { kind := (.unsigned (.name "field_size")), name := "width" },
    .field { kind := (.unsigned (.name "field_size")), name := "height" },
    .field { kind := (.unsigned (.number 16)), name := "font_size" },
    .field { kind := (.text "utf8string"), name := "direction" },
    .field { kind := (.text "utf8string"), name := "writing_mode" }]

/-- `reference_width` -/
def TextLayoutProperty.reference_width : Name Nat := ⟨"reference_width"⟩

/-- `reference_height` -/
def TextLayoutProperty.reference_height : Name Nat := ⟨"reference_height"⟩

/-- `x` -/
def TextLayoutProperty.x : Name Int := ⟨"x"⟩

/-- `y` -/
def TextLayoutProperty.y : Name Int := ⟨"y"⟩

/-- `width` -/
def TextLayoutProperty.width : Name Nat := ⟨"width"⟩

/-- `height` -/
def TextLayoutProperty.height : Name Nat := ⟨"height"⟩

/-- `font_size` -/
def TextLayoutProperty.font_size : Name Nat := ⟨"font_size"⟩

/-- `direction` -/
def TextLayoutProperty.direction : Name ByteArray := ⟨"direction"⟩

/-- `writing_mode` -/
def TextLayoutProperty.writing_mode : Name ByteArray := ⟨"writing_mode"⟩

/-- 6.10.4.1.2 -/
def FontCharacteristicsProperty : Class where
  name := "FontCharacteristicsProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "fnch")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "font_family" },
    .field { kind := (.text "utf8string"), name := "font_style" },
    .field { kind := (.text "utf8string"), name := "font_weight" }]

/-- `font_family` -/
def FontCharacteristicsProperty.font_family : Name ByteArray := ⟨"font_family"⟩

/-- `font_style` -/
def FontCharacteristicsProperty.font_style : Name ByteArray := ⟨"font_style"⟩

/-- `font_weight` -/
def FontCharacteristicsProperty.font_weight : Name ByteArray := ⟨"font_weight"⟩

/-- 7.2.3.3 -/
def CodingConstraintsBox : Class where
  name := "CodingConstraintsBox"
  parent := some ⟨"FullBox", [(none, (.code "ccst")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 1)), name := "all_ref_pics_intra" },
    .field { kind := (.unsigned (.number 1)), name := "intra_pred_used" },
    .field { kind := (.unsigned (.number 4)), name := "max_ref_per_pic" },
    .field { kind := (.unsigned (.number 26)), name := "reserved" }]

/-- `all_ref_pics_intra` -/
def CodingConstraintsBox.all_ref_pics_intra : Name Nat := ⟨"all_ref_pics_intra"⟩

/-- `intra_pred_used` -/
def CodingConstraintsBox.intra_pred_used : Name Nat := ⟨"intra_pred_used"⟩

/-- `max_ref_per_pic` -/
def CodingConstraintsBox.max_ref_per_pic : Name Nat := ⟨"max_ref_per_pic"⟩

/-- `reserved` -/
def CodingConstraintsBox.reserved : Name Nat := ⟨"reserved"⟩

/-- 7.4.1.2 -/
def DirectReferenceSamplesList : Class where
  name := "DirectReferenceSamplesList"
  parent := some ⟨"VisualSampleGroupEntry", [(none, (.code "refs"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sample_id" },
    .field { kind := (.unsigned (.number 8)), name := "num_direct_reference_samples" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_direct_reference_samples"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "direct_reference_sample_id" }]]

/-- `sample_id` -/
def DirectReferenceSamplesList.sample_id : Name Nat := ⟨"sample_id"⟩

/-- `num_direct_reference_samples` -/
def DirectReferenceSamplesList.num_direct_reference_samples : Name Nat := ⟨"num_direct_reference_samples"⟩

/-- `i` -/
def DirectReferenceSamplesList.i : Name (List Fields) := ⟨"i"⟩

/-- `direct_reference_sample_id` -/
def DirectReferenceSamplesList.direct_reference_sample_id : Name Nat := ⟨"direct_reference_sample_id"⟩

/-- 7.5.3.3 -/
def AuxiliaryTypeInfoBox : Class where
  name := "AuxiliaryTypeInfoBox"
  parent := some ⟨"FullBox", [(none, (.code "auxi")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.text "string"), name := "aux_track_type" }]

/-- `aux_track_type` -/
def AuxiliaryTypeInfoBox.aux_track_type : Name ByteArray := ⟨"aux_track_type"⟩

/-- 8.4.2 -/
def DataIntegrity : Class where
  name := "DataIntegrity"
  body := [
    .while_ (.call "MoreDataInItem" []) [
      .field { kind := (.class_ ⟨"MD5IntegrityBox", []⟩), name := "MD5IntegrityBox" }]]

/-- `MD5IntegrityBox` -/
def DataIntegrity.MD5IntegrityBox : Name Value := ⟨"MD5IntegrityBox"⟩

/-- 8.4.2 -/
def MD5IntegrityBox : Class where
  name := "MD5IntegrityBox"
  parent := some ⟨"FullBox", [(none, (.code "md5i")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "input_MD5", size := some (some (.number 16)) },
    .field { kind := (.unsigned (.number 32)), name := "input_4cc" },
    .if_ (.two .equal (.name "input_4cc") (.code "sgpd")) [
      .field { kind := (.unsigned (.number 32)), name := "grouping_type" },
      .if_ (.two .bitAnd (.name "flags") (.number 1)) [
        .field { kind := (.unsigned (.number 32)), name := "grouping_type_parameter" }] [],
      .field { kind := (.unsigned (.number 32)), name := "num_entries" },
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_entries"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "group_description_index", place := some (.name "i") }]] []]

/-- `input_MD5` -/
def MD5IntegrityBox.input_MD5 : Name ByteArray := ⟨"input_MD5"⟩

/-- `input_4cc` -/
def MD5IntegrityBox.input_4cc : Name Nat := ⟨"input_4cc"⟩

/-- `grouping_type` -/
def MD5IntegrityBox.grouping_type : Name Nat := ⟨"grouping_type"⟩

/-- `grouping_type_parameter` -/
def MD5IntegrityBox.grouping_type_parameter : Name Nat := ⟨"grouping_type_parameter"⟩

/-- `num_entries` -/
def MD5IntegrityBox.num_entries : Name Nat := ⟨"num_entries"⟩

/-- `i` -/
def MD5IntegrityBox.i : Name (List Fields) := ⟨"i"⟩

/-- `group_description_index` -/
def MD5IntegrityBox.group_description_index : Name Nat := ⟨"group_description_index"⟩

/-- 11.2.1.2 -/
def RegionGeometryStruct : Class where
  name := "RegionGeometryStruct"
  parameters := ["version", "flags", "is_region_track"]
  body := [
    .set "field_size" (.choice (.two .equal (.two .bitAnd (.name "flags") (.number 1)) (.number 1)) (.number 32) (.number 16)),
    .field { kind := (.unsigned (.number 8)), name := "geometry_type" },
    .if_ (.two .atLeast (.name "version") (.number 0)) [
      .if_ (.two .equal (.name "geometry_type") (.number 0)) [
        .field { kind := (.signed (.name "field_size")), name := "x" },
        .field { kind := (.signed (.name "field_size")), name := "y" }] [
        .if_ (.two .equal (.name "geometry_type") (.number 1)) [
          .field { kind := (.signed (.name "field_size")), name := "x" },
          .field { kind := (.signed (.name "field_size")), name := "y" },
          .field { kind := (.unsigned (.name "field_size")), name := "width" },
          .field { kind := (.unsigned (.name "field_size")), name := "height" }] [
          .if_ (.two .equal (.name "geometry_type") (.number 2)) [
            .field { kind := (.signed (.name "field_size")), name := "x" },
            .field { kind := (.signed (.name "field_size")), name := "y" },
            .field { kind := (.unsigned (.name "field_size")), name := "radius_x" },
            .field { kind := (.unsigned (.name "field_size")), name := "radius_y" }] [
            .if_ (.two .or (.two .equal (.name "geometry_type") (.number 3)) (.two .equal (.name "geometry_type") (.number 6))) [
              .field { kind := (.unsigned (.name "field_size")), name := "point_count" },
              .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "point_count"))) (some (.two .plus (.name "i") (.number 1))) [
                .field { kind := (.signed (.name "field_size")), name := "px" },
                .field { kind := (.signed (.name "field_size")), name := "py" }]] [
              .if_ (.two .equal (.name "geometry_type") (.number 4)) [
                .field { kind := (.signed (.name "field_size")), name := "x" },
                .field { kind := (.signed (.name "field_size")), name := "y" },
                .field { kind := (.unsigned (.name "field_size")), name := "width" },
                .field { kind := (.unsigned (.name "field_size")), name := "height" },
                .if_ (.name "is_region_track") [
                  .field { kind := (.unsigned (.name "field_size")), name := "mask_ref_idx" }] []] [
                .if_ (.two .equal (.name "geometry_type") (.number 5)) [
                  .field { kind := (.signed (.name "field_size")), name := "x" },
                  .field { kind := (.signed (.name "field_size")), name := "y" },
                  .field { kind := (.unsigned (.name "field_size")), name := "width" },
                  .field { kind := (.unsigned (.name "field_size")), name := "height" },
                  .field { kind := (.unsigned (.number 8)), name := "mask_coding_method" },
                  .if_ (.two .notEqual (.name "mask_coding_method") (.number 0)) [
                    .field { kind := (.unsigned (.number 32)), name := "mask_coding_parameters" }] [],
                  .field { kind := (.unsigned (.number 8)), name := "data", size := some none }] []]]]]]] []]

/-- `geometry_type` -/
def RegionGeometryStruct.geometry_type : Name Nat := ⟨"geometry_type"⟩

/-- `x` -/
def RegionGeometryStruct.x : Name Int := ⟨"x"⟩

/-- `y` -/
def RegionGeometryStruct.y : Name Int := ⟨"y"⟩

/-- `width` -/
def RegionGeometryStruct.width : Name Nat := ⟨"width"⟩

/-- `height` -/
def RegionGeometryStruct.height : Name Nat := ⟨"height"⟩

/-- `radius_x` -/
def RegionGeometryStruct.radius_x : Name Nat := ⟨"radius_x"⟩

/-- `radius_y` -/
def RegionGeometryStruct.radius_y : Name Nat := ⟨"radius_y"⟩

/-- `point_count` -/
def RegionGeometryStruct.point_count : Name Nat := ⟨"point_count"⟩

/-- `i` -/
def RegionGeometryStruct.i : Name (List Fields) := ⟨"i"⟩

/-- `px` -/
def RegionGeometryStruct.px : Name Int := ⟨"px"⟩

/-- `py` -/
def RegionGeometryStruct.py : Name Int := ⟨"py"⟩

/-- `mask_ref_idx` -/
def RegionGeometryStruct.mask_ref_idx : Name Nat := ⟨"mask_ref_idx"⟩

/-- `mask_coding_method` -/
def RegionGeometryStruct.mask_coding_method : Name Nat := ⟨"mask_coding_method"⟩

/-- `mask_coding_parameters` -/
def RegionGeometryStruct.mask_coding_parameters : Name Nat := ⟨"mask_coding_parameters"⟩

/-- `data` -/
def RegionGeometryStruct.data : Name ByteArray := ⟨"data"⟩

/-- 11.2.2.2.2 -/
def MaskConfigurationProperty : Class where
  name := "MaskConfigurationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "mskC")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "bits_per_pixel" }]

/-- `bits_per_pixel` -/
def MaskConfigurationProperty.bits_per_pixel : Name Nat := ⟨"bits_per_pixel"⟩

/-- 11.3.2.2 -/
def RegionItem : Class where
  name := "RegionItem"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "version", value := some (.number 0) },
    .field { kind := (.unsigned (.number 8)), name := "flags" },
    .set "field_size" (.two .times (.two .plus (.two .bitAnd (.name "flags") (.number 1)) (.number 1)) (.number 16)),
    .field { kind := (.unsigned (.name "field_size")), name := "reference_width" },
    .field { kind := (.unsigned (.name "field_size")), name := "reference_height" },
    .field { kind := (.unsigned (.number 8)), name := "region_count" },
    .for_ "r" (some (.number 0)) (some (.two .less (.name "r") (.name "region_count"))) (some (.two .plus (.name "r") (.number 1))) [
      .field { kind := (.class_ ⟨"RegionGeometryStruct", [(none, (.name "version")), (none, (.name "flags")), (none, (.number 0))]⟩), name := "region_geometry" }]]

/-- `version` -/
def RegionItem.version : Name Nat := ⟨"version"⟩

/-- `flags` -/
def RegionItem.flags : Name Nat := ⟨"flags"⟩

/-- `reference_width` -/
def RegionItem.reference_width : Name Nat := ⟨"reference_width"⟩

/-- `reference_height` -/
def RegionItem.reference_height : Name Nat := ⟨"reference_height"⟩

/-- `region_count` -/
def RegionItem.region_count : Name Nat := ⟨"region_count"⟩

/-- `r` -/
def RegionItem.r : Name (List Fields) := ⟨"r"⟩

/-- `region_geometry` -/
def RegionItem.region_geometry : Name Value := ⟨"region_geometry"⟩

/-- 11.4.2.2.2 -/
def RegionTrackConfigBox : Class where
  name := "RegionTrackConfigBox"
  parent := some ⟨"FullBox", [(none, (.code "rgaC")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.unsigned (.two .times (.two .plus (.name "field_length_size") (.number 1)) (.number 16))), name := "reference_width" },
    .field { kind := (.unsigned (.two .times (.two .plus (.name "field_length_size") (.number 1)) (.number 16))), name := "reference_height" }]

/-- `reference_width` -/
def RegionTrackConfigBox.reference_width : Name Nat := ⟨"reference_width"⟩

/-- `reference_height` -/
def RegionTrackConfigBox.reference_height : Name Nat := ⟨"reference_height"⟩

/-- 11.4.2.2.2 -/
def RegionSampleEntry : Class where
  name := "RegionSampleEntry"
  parent := some ⟨"MetadataSampleEntry", [(none, (.code "rgan"))]⟩
  body := [
    .field { kind := (.class_ ⟨"RegionTrackConfigBox", []⟩), name := "config" }]

/-- `config` -/
def RegionSampleEntry.config : Name Value := ⟨"config"⟩

/-- 11.4.2.3.2 -/
def RegionSample : Class where
  name := "RegionSample"
  body := [
    .field { kind := (.unsigned (.number 32)), name := "region_count" },
    .for_ "r" (some (.number 0)) (some (.two .less (.name "r") (.name "region_count"))) (some (.two .plus (.name "r") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "region_identifier" },
      .field { kind := (.class_ ⟨"RegionGeometryStruct", [(none, (.name "RegionTrackConfigBox.version")), (none, (.two .bitAnd (.name "RegionTrackConfigBox.flags") (.number 255))), (none, (.number 1))]⟩), name := "region_geometry" }]]

/-- `region_count` -/
def RegionSample.region_count : Name Nat := ⟨"region_count"⟩

/-- `r` -/
def RegionSample.r : Name (List Fields) := ⟨"r"⟩

/-- `region_identifier` -/
def RegionSample.region_identifier : Name Nat := ⟨"region_identifier"⟩

/-- `region_geometry` -/
def RegionSample.region_geometry : Name Value := ⟨"region_geometry"⟩

/-- 11.4.3.1.2 -/
def SampleToRegionIdMappingEntry : Class where
  name := "SampleToRegionIdMappingEntry"
  parent := some ⟨"SampleGroupDescriptionEntry", [(none, (.code "regm"))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "entry_count" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.name "entry_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "region_id" },
      .field { kind := (.unsigned (.number 16)), name := "association_count" },
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "association_count"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 5)), name := "reserved" },
        .field { kind := (.unsigned (.number 3)), name := "annotation_container_type" },
        .field { kind := (.unsigned (.number 32)), name := "annotation_reference_type" },
        .field { kind := (.unsigned (.number 32)), name := "annotation_idx" }]]]

/-- `entry_count` -/
def SampleToRegionIdMappingEntry.entry_count : Name Nat := ⟨"entry_count"⟩

/-- `i` -/
def SampleToRegionIdMappingEntry.i : Name (List Fields) := ⟨"i"⟩

/-- `region_id` -/
def SampleToRegionIdMappingEntry.region_id : Name Nat := ⟨"region_id"⟩

/-- `association_count` -/
def SampleToRegionIdMappingEntry.association_count : Name Nat := ⟨"association_count"⟩

/-- `reserved` -/
def SampleToRegionIdMappingEntry.reserved : Name Nat := ⟨"reserved"⟩

/-- `annotation_container_type` -/
def SampleToRegionIdMappingEntry.annotation_container_type : Name Nat := ⟨"annotation_container_type"⟩

/-- `annotation_reference_type` -/
def SampleToRegionIdMappingEntry.annotation_reference_type : Name Nat := ⟨"annotation_reference_type"⟩

/-- `annotation_idx` -/
def SampleToRegionIdMappingEntry.annotation_idx : Name Nat := ⟨"annotation_idx"⟩

/-- 11.4.3.2.2 -/
def UserDescriptionSampleGroupEntry : Class where
  name := "UserDescriptionSampleGroupEntry"
  parent := some ⟨"MetadataSampleGroupEntry", [(none, (.code "udes"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "lang" },
    .field { kind := (.text "utf8string"), name := "name" },
    .field { kind := (.text "utf8string"), name := "description" },
    .field { kind := (.text "utf8string"), name := "tags" }]

/-- `lang` -/
def UserDescriptionSampleGroupEntry.lang : Name ByteArray := ⟨"lang"⟩

/-- `name` -/
def UserDescriptionSampleGroupEntry.name : Name ByteArray := ⟨"name"⟩

/-- `description` -/
def UserDescriptionSampleGroupEntry.description : Name ByteArray := ⟨"description"⟩

/-- `tags` -/
def UserDescriptionSampleGroupEntry.tags : Name ByteArray := ⟨"tags"⟩

/-- A.2.1 -/
def ExifDataBlock : Class where
  name := "ExifDataBlock"
  body := [
    .field { kind := (.unsigned (.number 32)), name := "exif_tiff_header_offset" },
    .field { kind := (.unsigned (.number 8)), name := "exif_payload", size := some none }]

/-- `exif_tiff_header_offset` -/
def ExifDataBlock.exif_tiff_header_offset : Name Nat := ⟨"exif_tiff_header_offset"⟩

/-- `exif_payload` -/
def ExifDataBlock.exif_payload : Name ByteArray := ⟨"exif_payload"⟩

/-- B.2.2.2 -/
def HEVCItemData : Class where
  name := "HEVCItemData"
  body := [
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "item_size"))) none [
      .field { kind := (.unsigned (.two .times (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.number 8))), name := "NALUnitLength" },
      .field { kind := (.unsigned (.two .times (.name "NALUnitLength") (.number 8))), name := "NALUnit" },
      .set "i" (.two .plus (.name "i") (.two .plus (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.name "NALUnitLength")))]]

/-- `i` -/
def HEVCItemData.i : Name (List Fields) := ⟨"i"⟩

/-- `NALUnitLength` -/
def HEVCItemData.NALUnitLength : Name Nat := ⟨"NALUnitLength"⟩

/-- `NALUnit` -/
def HEVCItemData.NALUnit : Name Nat := ⟨"NALUnit"⟩

/-- B.2.3.3.2 -/
def OperatingPointsInformationProperty : Class where
  name := "OperatingPointsInformationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "oinf")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.class_ ⟨"OperatingPointsRecord", []⟩), name := "op_info" }]

/-- `op_info` -/
def OperatingPointsInformationProperty.op_info : Name Value := ⟨"op_info"⟩

/-- B.2.4.2 -/
def HEVCAuxConfigSubType : Class where
  name := "HEVCAuxConfigSubType"
  body := [
    .field { kind := (.unsigned (.number 32)), name := "sei_msg_len" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "sei_msg_len"))) none [
      .field { kind := (.unsigned (.two .times (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.number 8))), name := "nalu_len" },
      .field { kind := (.unsigned (.two .times (.name "nalu_len") (.number 8))), name := "nal_unit" },
      .set "i" (.two .plus (.name "i") (.two .plus (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.name "nalu_len")))]]

/-- `sei_msg_len` -/
def HEVCAuxConfigSubType.sei_msg_len : Name Nat := ⟨"sei_msg_len"⟩

/-- `i` -/
def HEVCAuxConfigSubType.i : Name (List Fields) := ⟨"i"⟩

/-- `nalu_len` -/
def HEVCAuxConfigSubType.nalu_len : Name Nat := ⟨"nalu_len"⟩

/-- `nal_unit` -/
def HEVCAuxConfigSubType.nal_unit : Name Nat := ⟨"nal_unit"⟩

/-- E.2.2.2 -/
def AVCItemData : Class where
  name := "AVCItemData"
  body := [
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "item_size"))) none [
      .field { kind := (.unsigned (.two .times (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.number 8))), name := "NALUnitLength" },
      .field { kind := (.unsigned (.two .times (.name "NALUnitLength") (.number 8))), name := "NALUnit" },
      .set "i" (.two .plus (.name "i") (.two .plus (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.name "NALUnitLength")))]]

/-- `i` -/
def AVCItemData.i : Name (List Fields) := ⟨"i"⟩

/-- `NALUnitLength` -/
def AVCItemData.NALUnitLength : Name Nat := ⟨"NALUnitLength"⟩

/-- `NALUnit` -/
def AVCItemData.NALUnit : Name Nat := ⟨"NALUnit"⟩

/-- H.2.2.2 -/
def JPEGConfigurationProperty : Class where
  name := "JPEGConfigurationProperty"
  parent := some ⟨"Box", [(none, (.code "jpgC"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "JPEGprefix", size := some none }]

/-- `JPEGprefix` -/
def JPEGConfigurationProperty.JPEGprefix : Name ByteArray := ⟨"JPEGprefix"⟩

/-- H.3.2.2 -/
def JPEGConfigurationBox : Class where
  name := "JPEGConfigurationBox"
  parent := some ⟨"Box", [(none, (.code "jpgC"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "JPEGprefix", size := some none }]

/-- `JPEGprefix` -/
def JPEGConfigurationBox.JPEGprefix : Name ByteArray := ⟨"JPEGprefix"⟩

/-- L.2.2.2 -/
def VVCItemData : Class where
  name := "VVCItemData"
  body := [
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "item_size"))) none [
      .field { kind := (.unsigned (.two .times (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.number 8))), name := "NALUnitLength" },
      .field { kind := (.unsigned (.two .times (.name "NALUnitLength") (.number 8))), name := "NALUnit" },
      .set "i" (.two .plus (.name "i") (.two .plus (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.name "NALUnitLength")))]]

/-- `i` -/
def VVCItemData.i : Name (List Fields) := ⟨"i"⟩

/-- `NALUnitLength` -/
def VVCItemData.NALUnitLength : Name Nat := ⟨"NALUnitLength"⟩

/-- `NALUnit` -/
def VVCItemData.NALUnit : Name Nat := ⟨"NALUnit"⟩

/-- L.2.3.2.2 -/
def VvcOperatingPointsInformationProperty : Class where
  name := "VvcOperatingPointsInformationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "vopi")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.class_ ⟨"VvcOperatingPointsRecord", []⟩), name := "op_info" }]

/-- `op_info` -/
def VvcOperatingPointsInformationProperty.op_info : Name Value := ⟨"op_info"⟩

/-- L.2.4.4.2 -/
def VvcSubpicIDProperty : Class where
  name := "VvcSubpicIDProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "spid")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.class_ ⟨"VvcSubpicIDEntry", []⟩), name := "sid_info" }]

/-- `sid_info` -/
def VvcSubpicIDProperty.sid_info : Name Value := ⟨"sid_info"⟩

/-- L.2.4.5.2 -/
def VvcSubpicOrderProperty : Class where
  name := "VvcSubpicOrderProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "spor")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.class_ ⟨"VvcSubpicOrderEntry", []⟩), name := "sor_info" }]

/-- `sor_info` -/
def VvcSubpicOrderProperty.sor_info : Name Value := ⟨"sor_info"⟩

/-- M.2.2.2 -/
def EVCItemData : Class where
  name := "EVCItemData"
  body := [
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "item_size"))) none [
      .field { kind := (.unsigned (.two .times (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.number 8))), name := "NALUnitLength" },
      .field { kind := (.unsigned (.two .times (.name "NALUnitLength") (.number 8))), name := "NALUnit" },
      .set "i" (.two .plus (.name "i") (.two .plus (.two .plus (.name "DecoderConfigurationRecord.LengthSizeMinusOne") (.number 1)) (.name "NALUnitLength")))]]

/-- `i` -/
def EVCItemData.i : Name (List Fields) := ⟨"i"⟩

/-- `NALUnitLength` -/
def EVCItemData.NALUnitLength : Name Nat := ⟨"NALUnitLength"⟩

/-- `NALUnit` -/
def EVCItemData.NALUnit : Name Nat := ⟨"NALUnit"⟩

/-- amendment 1, page 9 -/
def ConstrainedExtentsGridProperty : Class where
  name := "ConstrainedExtentsGridProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "cexg")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .set "FieldLength" (.two .times (.two .plus (.two .bitAnd (.name "flags") (.name "field_length_flag")) (.number 1)) (.number 16)),
    .field { kind := (.unsigned (.number 16)), name := "rows_minus_one" },
    .field { kind := (.unsigned (.number 16)), name := "columns_minus_one" },
    .field { kind := (.unsigned (.name "FieldLength")), name := "image_tile_width" },
    .field { kind := (.unsigned (.name "FieldLength")), name := "image_tile_height" },
    .if_ (.two .bitAnd (.name "flags") (.name "tile_config_info_present_flag")) [
      .field { kind := (.class_ ⟨"ExtentDecoderConfigurationRecord", []⟩), name := "extent_config" }] []]

/-- `rows_minus_one` -/
def ConstrainedExtentsGridProperty.rows_minus_one : Name Nat := ⟨"rows_minus_one"⟩

/-- `columns_minus_one` -/
def ConstrainedExtentsGridProperty.columns_minus_one : Name Nat := ⟨"columns_minus_one"⟩

/-- `image_tile_width` -/
def ConstrainedExtentsGridProperty.image_tile_width : Name Nat := ⟨"image_tile_width"⟩

/-- `image_tile_height` -/
def ConstrainedExtentsGridProperty.image_tile_height : Name Nat := ⟨"image_tile_height"⟩

/-- `extent_config` -/
def ConstrainedExtentsGridProperty.extent_config : Name Value := ⟨"extent_config"⟩

/-- amendment 1, page 10 -/
def DisparityAdjustmentProperty : Class where
  name := "DisparityAdjustmentProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "dadj")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.signed (.number 32)), name := "disparity_adjustment" }]

/-- `disparity_adjustment` -/
def DisparityAdjustmentProperty.disparity_adjustment : Name Int := ⟨"disparity_adjustment"⟩

/-- amendment 1, page 11 -/
def StereoAggressorsProperty : Class where
  name := "StereoAggressorsProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "stag")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "aggressor_count_minus_one" },
    .for_ "i" (some (.number 1)) (some (.two .atMost (.name "i") (.two .plus (.name "aggressor_count_minus_one") (.number 1)))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "aggressor_type" },
      .field { kind := (.unsigned (.number 1)), name := "sub_type_present" },
      .field { kind := (.unsigned (.number 7)), name := "aggressor_severity" },
      .if_ (.name "sub_type_present") [
        .field { kind := (.text "utf8string"), name := "sub_type_uri" }] []]]

/-- `aggressor_count_minus_one` -/
def StereoAggressorsProperty.aggressor_count_minus_one : Name Nat := ⟨"aggressor_count_minus_one"⟩

/-- `i` -/
def StereoAggressorsProperty.i : Name (List Fields) := ⟨"i"⟩

/-- `aggressor_type` -/
def StereoAggressorsProperty.aggressor_type : Name Nat := ⟨"aggressor_type"⟩

/-- `sub_type_present` -/
def StereoAggressorsProperty.sub_type_present : Name Nat := ⟨"sub_type_present"⟩

/-- `aggressor_severity` -/
def StereoAggressorsProperty.aggressor_severity : Name Nat := ⟨"aggressor_severity"⟩

/-- `sub_type_uri` -/
def StereoAggressorsProperty.sub_type_uri : Name ByteArray := ⟨"sub_type_uri"⟩

/-- amendment 1, page 12 -/
def ReferenceViewingEnvironmentBox : Class where
  name := "ReferenceViewingEnvironmentBox"
  parent := some ⟨"ItemFullProperty", [(none, (.code "reve")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "surround_luminance" },
    .field { kind := (.unsigned (.number 16)), name := "surround_light_x" },
    .field { kind := (.unsigned (.number 16)), name := "surround_light_y" },
    .field { kind := (.unsigned (.number 32)), name := "periphery_luminance" },
    .field { kind := (.unsigned (.number 16)), name := "periphery_light_x" },
    .field { kind := (.unsigned (.number 16)), name := "periphery_light_y" }]

/-- `surround_luminance` -/
def ReferenceViewingEnvironmentBox.surround_luminance : Name Nat := ⟨"surround_luminance"⟩

/-- `surround_light_x` -/
def ReferenceViewingEnvironmentBox.surround_light_x : Name Nat := ⟨"surround_light_x"⟩

/-- `surround_light_y` -/
def ReferenceViewingEnvironmentBox.surround_light_y : Name Nat := ⟨"surround_light_y"⟩

/-- `periphery_luminance` -/
def ReferenceViewingEnvironmentBox.periphery_luminance : Name Nat := ⟨"periphery_luminance"⟩

/-- `periphery_light_x` -/
def ReferenceViewingEnvironmentBox.periphery_light_x : Name Nat := ⟨"periphery_light_x"⟩

/-- `periphery_light_y` -/
def ReferenceViewingEnvironmentBox.periphery_light_y : Name Nat := ⟨"periphery_light_y"⟩

/-- amendment 1, page 13 -/
def NominalDiffuseWhiteBox : Class where
  name := "NominalDiffuseWhiteBox"
  parent := some ⟨"ItemFullProperty", [(none, (.code "ndwt")), (none, (.number 0)), (none, (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "diffuse_white_luminance" }]

/-- `diffuse_white_luminance` -/
def NominalDiffuseWhiteBox.diffuse_white_luminance : Name Nat := ⟨"diffuse_white_luminance"⟩

/-- amendment 1, page 16 -/
def ToneMapImage : Class where
  name := "ToneMapImage"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "version", value := some (.number 0) },
    .if_ (.two .equal (.name "version") (.number 0)) [
      .field { kind := (.unsigned (.number 8)), name := "gain_map_metadata", size := some none }] []]

/-- `version` -/
def ToneMapImage.version : Name Nat := ⟨"version"⟩

/-- `gain_map_metadata` -/
def ToneMapImage.gain_map_metadata : Name ByteArray := ⟨"gain_map_metadata"⟩

/-- amendment 1, page 17 -/
def ColourFormatEnhancement : Class where
  name := "ColourFormatEnhancement"
  body := [
    .field { kind := (.unsigned (.number 8)), name := "version", value := some (.number 0) },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "reference_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 7)), name := "reserved" },
      .field { kind := (.unsigned (.number 1)), name := "is_packed_flag" },
      .if_ (.two .equal (.name "is_packed_flag") (.number 1)) [
        .field { kind := (.unsigned (.number 3)), name := "num_cols_minus1" },
        .field { kind := (.unsigned (.number 3)), name := "num_rows_minus1" },
        .field { kind := (.unsigned (.number 5)), name := "hor_guard_band_mul2" },
        .field { kind := (.unsigned (.number 5)), name := "ver_guard_band_mul2" },
        .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.two .plus (.name "num_rows_minus1") (.number 1)))) (some (.two .plus (.name "j") (.number 1))) [
          .for_ "k" (some (.number 0)) (some (.two .less (.name "k") (.two .plus (.name "num_cols_minus1") (.number 1)))) (some (.two .plus (.name "k") (.number 1))) [
            .field { kind := (.unsigned (.number 8)), name := "packed_channel_id" }]]] [
        .field { kind := (.unsigned (.number 8)), name := "channel_id" }]]]

/-- `version` -/
def ColourFormatEnhancement.version : Name Nat := ⟨"version"⟩

/-- `i` -/
def ColourFormatEnhancement.i : Name (List Fields) := ⟨"i"⟩

/-- `reserved` -/
def ColourFormatEnhancement.reserved : Name Nat := ⟨"reserved"⟩

/-- `is_packed_flag` -/
def ColourFormatEnhancement.is_packed_flag : Name Nat := ⟨"is_packed_flag"⟩

/-- `num_cols_minus1` -/
def ColourFormatEnhancement.num_cols_minus1 : Name Nat := ⟨"num_cols_minus1"⟩

/-- `num_rows_minus1` -/
def ColourFormatEnhancement.num_rows_minus1 : Name Nat := ⟨"num_rows_minus1"⟩

/-- `hor_guard_band_mul2` -/
def ColourFormatEnhancement.hor_guard_band_mul2 : Name Nat := ⟨"hor_guard_band_mul2"⟩

/-- `ver_guard_band_mul2` -/
def ColourFormatEnhancement.ver_guard_band_mul2 : Name Nat := ⟨"ver_guard_band_mul2"⟩

/-- `j` -/
def ColourFormatEnhancement.j : Name (List Fields) := ⟨"j"⟩

/-- `k` -/
def ColourFormatEnhancement.k : Name (List Fields) := ⟨"k"⟩

/-- `packed_channel_id` -/
def ColourFormatEnhancement.packed_channel_id : Name Nat := ⟨"packed_channel_id"⟩

/-- `channel_id` -/
def ColourFormatEnhancement.channel_id : Name Nat := ⟨"channel_id"⟩

/-- amendment 1, page 20 -/
def ImagePyramidEntityGroup : Class where
  name := "ImagePyramidEntityGroup"
  parent := some ⟨"EntityToGroupBox", [(none, (.code "pymd")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .if_ (.two .bitAnd (.name "flags") (.name "tile_info_present_flag")) [
      .set "num_of_tile_info" (.number 0),
      .if_ (.two .bitAnd (.name "flags") (.name "tile_info_constant_flag")) [
        .set "num_of_tile_info" (.number 1)] [
        .set "num_of_tile_info" (.name "num_entities_in_group")],
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_of_tile_info"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 32)), name := "tile_size_x" },
        .field { kind := (.unsigned (.number 32)), name := "tile_size_y" }]] []]

/-- `i` -/
def ImagePyramidEntityGroup.i : Name (List Fields) := ⟨"i"⟩

/-- `tile_size_x` -/
def ImagePyramidEntityGroup.tile_size_x : Name Nat := ⟨"tile_size_x"⟩

/-- `tile_size_y` -/
def ImagePyramidEntityGroup.tile_size_y : Name Nat := ⟨"tile_size_y"⟩

/-- amendment 1, page 23 -/
def RegionPartitionGroupBox : Class where
  name := "RegionPartitionGroupBox"
  parent := some ⟨"EntityToGroupBox", [(none, (.code "rgpa")), (none, (.name "version")), (none, (.name "flags"))]⟩
  body := [
    .set "field_size" (.choice (.two .bitAnd (.name "flags") (.name "large_field_length")) (.number 32) (.number 16)),
    .if_ (.two .bitAnd (.name "flags") (.name "area_info_present")) [
      .field { kind := (.unsigned (.name "field_size")), name := "reference_width" },
      .field { kind := (.unsigned (.name "field_size")), name := "reference_height" },
      .field { kind := (.unsigned (.name "field_size")), name := "top" },
      .field { kind := (.unsigned (.name "field_size")), name := "left" },
      .field { kind := (.unsigned (.name "field_size")), name := "width" },
      .field { kind := (.unsigned (.name "field_size")), name := "height" }] []]

/-- `reference_width` -/
def RegionPartitionGroupBox.reference_width : Name Nat := ⟨"reference_width"⟩

/-- `reference_height` -/
def RegionPartitionGroupBox.reference_height : Name Nat := ⟨"reference_height"⟩

/-- `top` -/
def RegionPartitionGroupBox.top : Name Nat := ⟨"top"⟩

/-- `left` -/
def RegionPartitionGroupBox.left : Name Nat := ⟨"left"⟩

/-- `width` -/
def RegionPartitionGroupBox.width : Name Nat := ⟨"width"⟩

/-- `height` -/
def RegionPartitionGroupBox.height : Name Nat := ⟨"height"⟩

/-- amendment 2, page 6 -/
def PixelInformationProperty : Class where
  name := "PixelInformationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "pixi")), (some "version", (.number 0)), (none, (.name "px_flags"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "num_channels" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_channels"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "bits_per_channel" }],
    .if_ (.two .notEqual (.two .bitAnd (.name "px_flags") (.number 1)) (.number 0)) [
      .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "num_channels"))) (some (.two .plus (.name "i") (.number 1))) [
        .field { kind := (.unsigned (.number 3)), name := "channel_idc" },
        .field { kind := (.unsigned (.number 1)), name := "reserved" },
        .field { kind := (.unsigned (.number 2)), name := "component_format" },
        .field { kind := (.unsigned (.number 1)), name := "subsampling_flag" },
        .field { kind := (.unsigned (.number 1)), name := "channel_label_flag" },
        .if_ (.name "subsampling_flag") [
          .field { kind := (.unsigned (.number 4)), name := "subsampling_type" },
          .field { kind := (.unsigned (.number 4)), name := "subsampling_location" }] [],
        .if_ (.name "channel_label_flag") [
          .field { kind := (.text "utf8string"), name := "channel_label" }] []]] []]

/-- `num_channels` -/
def PixelInformationProperty.num_channels : Name Nat := ⟨"num_channels"⟩

/-- `i` -/
def PixelInformationProperty.i : Name (List Fields) := ⟨"i"⟩

/-- `bits_per_channel` -/
def PixelInformationProperty.bits_per_channel : Name Nat := ⟨"bits_per_channel"⟩

/-- `channel_idc` -/
def PixelInformationProperty.channel_idc : Name Nat := ⟨"channel_idc"⟩

/-- `reserved` -/
def PixelInformationProperty.reserved : Name Nat := ⟨"reserved"⟩

/-- `component_format` -/
def PixelInformationProperty.component_format : Name Nat := ⟨"component_format"⟩

/-- `subsampling_flag` -/
def PixelInformationProperty.subsampling_flag : Name Nat := ⟨"subsampling_flag"⟩

/-- `channel_label_flag` -/
def PixelInformationProperty.channel_label_flag : Name Nat := ⟨"channel_label_flag"⟩

/-- `subsampling_type` -/
def PixelInformationProperty.subsampling_type : Name Nat := ⟨"subsampling_type"⟩

/-- `subsampling_location` -/
def PixelInformationProperty.subsampling_location : Name Nat := ⟨"subsampling_location"⟩

/-- `channel_label` -/
def PixelInformationProperty.channel_label : Name ByteArray := ⟨"channel_label"⟩

/-- amendment 2, page 8 -/
def AuxiliaryTypeProperty : Class where
  name := "AuxiliaryTypeProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "auxC")), (some "version", (.number 0)), (none, (.name "flags"))]⟩
  body := [
    .field { kind := (.text "utf8string"), name := "aux_type" },
    .field { kind := (.unsigned (.number 8)), name := "aux_subtype", size := some none }]

/-- `aux_type` -/
def AuxiliaryTypeProperty.aux_type : Name ByteArray := ⟨"aux_type"⟩

/-- `aux_subtype` -/
def AuxiliaryTypeProperty.aux_subtype : Name ByteArray := ⟨"aux_subtype"⟩

/-- amendment 2, page 11 -/
def TileItemPropertyAssociationBox : Class where
  name := "TileItemPropertyAssociationBox"
  parent := some ⟨"FullBox", [(none, (.code "tipa")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "association_count" },
    .for_ "j" (some (.number 0)) (some (.two .less (.name "j") (.name "association_count"))) (some (.two .plus (.name "j") (.number 1))) [
      .field { kind := (.unsigned (.number 1)), name := "essential" },
      .if_ (.two .bitAnd (.name "flags") (.number 1)) [
        .field { kind := (.unsigned (.number 15)), name := "property_index" }] [
        .field { kind := (.unsigned (.number 7)), name := "property_index" }]]]

/-- `association_count` -/
def TileItemPropertyAssociationBox.association_count : Name Nat := ⟨"association_count"⟩

/-- `j` -/
def TileItemPropertyAssociationBox.j : Name (List Fields) := ⟨"j"⟩

/-- `essential` -/
def TileItemPropertyAssociationBox.essential : Name Nat := ⟨"essential"⟩

/-- `property_index` -/
def TileItemPropertyAssociationBox.property_index : Name Nat := ⟨"property_index"⟩

/-- amendment 2, page 11 -/
def TiledImageConfigurationProperty : Class where
  name := "TiledImageConfigurationProperty"
  parent := some ⟨"ItemFullProperty", [(none, (.code "tilC")), (some "version", (.number 0)), (some "flags", (.number 0))]⟩
  body := [
    .field { kind := (.unsigned (.number 32)), name := "tile_width" },
    .field { kind := (.unsigned (.number 32)), name := "tile_height" },
    .field { kind := (.unsigned (.number 8)), name := "number_of_extra_dimensions" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "number_of_extra_dimensions"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 32)), name := "dimension_size", place := some (.name "i") }],
    .if_ (.two .equal (.name "DataEntryTiledItemBox.external_tiles_urls") (.number 0)) [
      .field { kind := (.unsigned (.number 32)), name := "tile_item_type" },
      .field { kind := (.class_ ⟨"TileItemPropertyAssociationBox", []⟩), name := "tile_association" }] []]

/-- `tile_width` -/
def TiledImageConfigurationProperty.tile_width : Name Nat := ⟨"tile_width"⟩

/-- `tile_height` -/
def TiledImageConfigurationProperty.tile_height : Name Nat := ⟨"tile_height"⟩

/-- `number_of_extra_dimensions` -/
def TiledImageConfigurationProperty.number_of_extra_dimensions : Name Nat := ⟨"number_of_extra_dimensions"⟩

/-- `i` -/
def TiledImageConfigurationProperty.i : Name (List Fields) := ⟨"i"⟩

/-- `dimension_size` -/
def TiledImageConfigurationProperty.dimension_size : Name Nat := ⟨"dimension_size"⟩

/-- `tile_item_type` -/
def TiledImageConfigurationProperty.tile_item_type : Name Nat := ⟨"tile_item_type"⟩

/-- `tile_association` -/
def TiledImageConfigurationProperty.tile_association : Name Value := ⟨"tile_association"⟩

/-- amendment 2, page 13 -/
def TiledImageOffsetTable : Class where
  name := "TiledImageOffsetTable"
  body := [
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "NumTiles"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.name "DataEntryTiledItemBox.offset_field_length")), name := "tile_start_offset", place := some (.name "i") },
      .if_ (.two .more (.name "DataEntryTiledItemBox.size_field_length") (.number 0)) [
        .field { kind := (.unsigned (.name "DataEntryTiledItemBox.size_field_length")), name := "tile_size", place := some (.name "i") }] []]]

/-- `i` -/
def TiledImageOffsetTable.i : Name (List Fields) := ⟨"i"⟩

/-- `tile_start_offset` -/
def TiledImageOffsetTable.tile_start_offset : Name Nat := ⟨"tile_start_offset"⟩

/-- `tile_size` -/
def TiledImageOffsetTable.tile_size : Name Nat := ⟨"tile_size"⟩

/-- amendment 2, page 13 -/
def DataEntryTiledItemBox : Class where
  name := "DataEntryTiledItemBox"
  parameters := ["flags"]
  parent := some ⟨"DataEntryBaseBox", [(none, (.code "deti")), (none, (.name "flags"))]⟩
  body := [
    .switch (.two .bitAnd (.name "flags") (.number 3)) [((some (.number 0)), [
      .set "offset_field_length" (.number 32),
      .break_]), ((some (.number 1)), [
      .set "offset_field_length" (.number 40),
      .break_]), ((some (.number 2)), [
      .set "offset_field_length" (.number 48),
      .break_]), ((some (.number 3)), [
      .set "offset_field_length" (.number 64),
      .break_])],
    .switch (.two .bitAnd (.two .right (.name "flags") (.number 2)) (.number 3)) [((some (.number 0)), [
      .set "size_field_length" (.number 0),
      .break_]), ((some (.number 1)), [
      .set "size_field_length" (.number 24),
      .break_]), ((some (.number 2)), [
      .set "size_field_length" (.number 32),
      .break_]), ((some (.number 3)), [
      .set "size_field_length" (.number 64),
      .break_])],
    .set "sequential_order" (.two .bitAnd (.two .right (.name "flags") (.number 4)) (.number 1)),
    .switch (.two .bitAnd (.two .right (.name "flags") (.number 5)) (.number 3)) [((some (.number 0)), [
      .set "input_items_size_index" (.number 8),
      .break_]), ((some (.number 1)), [
      .set "input_items_size_index" (.number 16),
      .break_]), ((some (.number 2)), [
      .set "input_items_size_index" (.number 32),
      .break_]), ((some (.number 3)), [
      .set "input_items_size_index" (.number 64),
      .break_])],
    .set "external_tiles_urls" (.two .bitAnd (.two .right (.name "flags") (.number 7)) (.number 1)),
    .field { kind := (.unsigned (.name "input_items_size_index")), name := "no_of_input_items" },
    .if_ (.name "external_tiles_urls") [
      .field { kind := (.unsigned (.number 7)), name := "reserved" },
      .field { kind := (.unsigned (.number 1)), name := "directory_ID_flag" },
      .if_ (.name "directory_ID_flag") [
        .field { kind := (.unsigned (.number 16)), name := "directoryIDstart" },
        .field { kind := (.unsigned (.number 16)), name := "directoryIDend" }] [],
      .field { kind := (.unsigned (.number 64)), name := "tileIDstart" },
      .field { kind := (.text "utf8string"), name := "baseurl" },
      .field { kind := (.text "utf8string"), name := "urlextension" },
      .field { kind := (.text "utf8string"), name := "tileitemrequesttemplate" }] [
      .field { kind := (.unsigned (.name "DataEntryTiledItemBox.offset_field_length")), name := "tile_offset_table_start_offset" },
      .field { kind := (.unsigned (.number 32)), name := "tile_offset_table_size" }]]

/-- `no_of_input_items` -/
def DataEntryTiledItemBox.no_of_input_items : Name Nat := ⟨"no_of_input_items"⟩

/-- `reserved` -/
def DataEntryTiledItemBox.reserved : Name Nat := ⟨"reserved"⟩

/-- `directory_ID_flag` -/
def DataEntryTiledItemBox.directory_ID_flag : Name Nat := ⟨"directory_ID_flag"⟩

/-- `directoryIDstart` -/
def DataEntryTiledItemBox.directoryIDstart : Name Nat := ⟨"directoryIDstart"⟩

/-- `directoryIDend` -/
def DataEntryTiledItemBox.directoryIDend : Name Nat := ⟨"directoryIDend"⟩

/-- `tileIDstart` -/
def DataEntryTiledItemBox.tileIDstart : Name Nat := ⟨"tileIDstart"⟩

/-- `baseurl` -/
def DataEntryTiledItemBox.baseurl : Name ByteArray := ⟨"baseurl"⟩

/-- `urlextension` -/
def DataEntryTiledItemBox.urlextension : Name ByteArray := ⟨"urlextension"⟩

/-- `tileitemrequesttemplate` -/
def DataEntryTiledItemBox.tileitemrequesttemplate : Name ByteArray := ⟨"tileitemrequesttemplate"⟩

/-- `tile_offset_table_start_offset` -/
def DataEntryTiledItemBox.tile_offset_table_start_offset : Name Nat := ⟨"tile_offset_table_start_offset"⟩

/-- `tile_offset_table_size` -/
def DataEntryTiledItemBox.tile_offset_table_size : Name Nat := ⟨"tile_offset_table_size"⟩

/-- amendment 2, page 21 -/
def CompactVvcDecoderConfigurationRecord : Class where
  name := "CompactVvcDecoderConfigurationRecord"
  body := [
    .field { kind := (.unsigned (.number 1)), name := "multi_layer_flag" },
    .field { kind := (.unsigned (.number 2)), name := "lengthSizeMinusOne" },
    .field { kind := (.unsigned (.number 5)), name := "num_nal_units_minus2" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.two .plus (.name "num_nal_units_minus2") (.number 2)))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "nal_unit_length", place := some (.name "i") },
      .field { kind := (.unsigned (.two .times (.number 8) (.name "nal_unit_length"))), name := "nal_unit", place := some (.name "i") }]]

/-- `multi_layer_flag` -/
def CompactVvcDecoderConfigurationRecord.multi_layer_flag : Name Nat := ⟨"multi_layer_flag"⟩

/-- `lengthSizeMinusOne` -/
def CompactVvcDecoderConfigurationRecord.lengthSizeMinusOne : Name Nat := ⟨"lengthSizeMinusOne"⟩

/-- `num_nal_units_minus2` -/
def CompactVvcDecoderConfigurationRecord.num_nal_units_minus2 : Name Nat := ⟨"num_nal_units_minus2"⟩

/-- `i` -/
def CompactVvcDecoderConfigurationRecord.i : Name (List Fields) := ⟨"i"⟩

/-- `nal_unit_length` -/
def CompactVvcDecoderConfigurationRecord.nal_unit_length : Name Nat := ⟨"nal_unit_length"⟩

/-- `nal_unit` -/
def CompactVvcDecoderConfigurationRecord.nal_unit : Name Nat := ⟨"nal_unit"⟩

/-- amendment 2, O.3.2 -/
def MinimizedImageBox : Class where
  name := "MinimizedImageBox"
  parent := some ⟨"Box", [(none, (.code "mini"))]⟩
  body := [
    .field { kind := (.unsigned (.number 2)), name := "version", value := some (.number 0) },
    .field { kind := (.unsigned (.number 1)), name := "explicit_codec_types_flag" },
    .field { kind := (.unsigned (.number 1)), name := "float_flag" },
    .field { kind := (.unsigned (.number 1)), name := "full_range_flag" },
    .field { kind := (.unsigned (.number 1)), name := "alpha_flag" },
    .field { kind := (.unsigned (.number 1)), name := "explicit_cicp_flag" },
    .field { kind := (.unsigned (.number 1)), name := "hdr_flag" },
    .field { kind := (.unsigned (.number 1)), name := "icc_flag" },
    .field { kind := (.unsigned (.number 1)), name := "exif_flag" },
    .field { kind := (.unsigned (.number 1)), name := "xmp_flag" },
    .field { kind := (.unsigned (.number 2)), name := "chroma_subsampling" },
    .field { kind := (.unsigned (.number 3)), name := "orientation_minus1" },
    .field { kind := (.unsigned (.number 1)), name := "large_dimensions_flag" },
    .field { kind := (.unsigned (.choice (.name "large_dimensions_flag") (.number 15) (.number 7))), name := "width_minus1" },
    .field { kind := (.unsigned (.choice (.name "large_dimensions_flag") (.number 15) (.number 7))), name := "height_minus1" },
    .if_ (.two .or (.two .equal (.name "chroma_subsampling") (.number 1)) (.two .equal (.name "chroma_subsampling") (.number 2))) [
      .field { kind := (.unsigned (.number 1)), name := "chroma_is_horizontally_centered" }] [],
    .if_ (.two .equal (.name "chroma_subsampling") (.number 1)) [
      .field { kind := (.unsigned (.number 1)), name := "chroma_is_vertically_centered" }] [],
    .if_ (.name "float_flag") [
      .field { kind := (.unsigned (.number 2)), name := "bit_depth_log2_minus4" }] [
      .field { kind := (.unsigned (.number 1)), name := "high_bit_depth_flag" },
      .if_ (.name "high_bit_depth_flag") [
        .field { kind := (.unsigned (.number 3)), name := "bit_depth_minus9" }] []],
    .if_ (.name "alpha_flag") [
      .field { kind := (.unsigned (.number 1)), name := "alpha_is_premultiplied" }] [],
    .if_ (.name "explicit_cicp_flag") [
      .field { kind := (.unsigned (.number 8)), name := "colour_primaries" },
      .field { kind := (.unsigned (.number 8)), name := "transfer_characteristics" },
      .field { kind := (.unsigned (.number 8)), name := "matrix_coefficients" }] [
      .set "colour_primaries" (.choice (.name "icc_flag") (.number 2) (.number 1)),
      .set "transfer_characteristics" (.choice (.name "icc_flag") (.number 2) (.number 13)),
      .set "matrix_coefficients" (.choice (.two .equal (.name "chroma_subsampling") (.number 0)) (.number 2) (.number 6))],
    .if_ (.name "explicit_codec_types_flag") [
      .field { kind := (.unsigned (.number 32)), name := "infe_type" },
      .field { kind := (.unsigned (.number 32)), name := "codec_config_type" }] [],
    .if_ (.name "hdr_flag") [
      .field { kind := (.unsigned (.number 1)), name := "gainmap_flag" },
      .if_ (.name "gainmap_flag") [
        .field { kind := (.unsigned (.number 1)), name := "gainmap_dimension_same_as_main_item_flag" },
        .if_ (.name "gainmap_dimension_same_as_main_item_flag") [
          .set "gainmap_width_minus1" (.name "width_minus1"),
          .set "gainmap_height_minus1" (.name "height_minus1")] [
          .field { kind := (.unsigned (.choice (.name "large_dimensions_flag") (.number 15) (.number 7))), name := "gainmap_width_minus1" },
          .field { kind := (.unsigned (.choice (.name "large_dimensions_flag") (.number 15) (.number 7))), name := "gainmap_height_minus1" }],
        .field { kind := (.unsigned (.number 8)), name := "gainmap_matrix_coefficients" },
        .field { kind := (.unsigned (.number 1)), name := "gainmap_full_range_flag" },
        .field { kind := (.unsigned (.number 2)), name := "gainmap_chroma_subsampling" },
        .if_ (.two .or (.two .equal (.name "gainmap_chroma_subsampling") (.number 1)) (.two .equal (.name "gainmap_chroma_subsampling") (.number 2))) [
          .field { kind := (.unsigned (.number 1)), name := "gainmap_chroma_is_horizontally_centered" }] [],
        .if_ (.two .equal (.name "gainmap_chroma_subsampling") (.number 1)) [
          .field { kind := (.unsigned (.number 1)), name := "gainmap_chroma_is_vertically_centered" }] [],
        .field { kind := (.unsigned (.number 1)), name := "gainmap_float_flag" },
        .if_ (.name "gainmap_float_flag") [
          .field { kind := (.unsigned (.number 2)), name := "gainmap_bit_depth_log2_minus4" }] [
          .field { kind := (.unsigned (.number 1)), name := "gainmap_high_bit_depth_flag" },
          .if_ (.name "gainmap_high_bit_depth_flag") [
            .field { kind := (.unsigned (.number 3)), name := "gainmap_bit_depth_minus9" }] []],
        .field { kind := (.unsigned (.number 1)), name := "tmap_icc_flag" },
        .field { kind := (.unsigned (.number 1)), name := "tmap_explicit_cicp_flag" },
        .if_ (.name "tmap_explicit_cicp_flag") [
          .field { kind := (.unsigned (.number 8)), name := "tmap_colour_primaries" },
          .field { kind := (.unsigned (.number 8)), name := "tmap_transfer_characteristics" },
          .field { kind := (.unsigned (.number 8)), name := "tmap_matrix_coefficients" },
          .field { kind := (.unsigned (.number 1)), name := "tmap_full_range_flag" }] [
          .set "tmap_colour_primaries" (.number 1),
          .set "tmap_transfer_characteristics" (.number 13),
          .set "tmap_matrix_coefficients" (.number 6),
          .set "tmap_full_range_flag" (.number 1)]] [],
      .field { kind := (.unsigned (.number 1)), name := "clli_flag" },
      .field { kind := (.unsigned (.number 1)), name := "mdcv_flag" },
      .field { kind := (.unsigned (.number 1)), name := "cclv_flag" },
      .field { kind := (.unsigned (.number 1)), name := "amve_flag" },
      .field { kind := (.unsigned (.number 1)), name := "reve_flag" },
      .field { kind := (.unsigned (.number 1)), name := "ndwt_flag" },
      .if_ (.name "clli_flag") [
        .field { kind := (.class_ ⟨"ContentLightLevel", []⟩), name := "clli" }] [],
      .if_ (.name "mdcv_flag") [
        .field { kind := (.class_ ⟨"MasteringDisplayColourVolume", []⟩), name := "mdcv" }] [],
      .if_ (.name "cclv_flag") [
        .field { kind := (.class_ ⟨"ContentColourVolume", []⟩), name := "cclv" }] [],
      .if_ (.name "amve_flag") [
        .field { kind := (.class_ ⟨"AmbientViewingEnvironment", []⟩), name := "amve" }] [],
      .if_ (.name "reve_flag") [
        .field { kind := (.class_ ⟨"ReferenceViewingEnvironment", []⟩), name := "reve" }] [],
      .if_ (.name "ndwt_flag") [
        .field { kind := (.class_ ⟨"NominalDiffuseWhite", []⟩), name := "ndwt" }] [],
      .if_ (.name "gainmap_flag") [
        .field { kind := (.unsigned (.number 1)), name := "tmap_clli_flag" },
        .field { kind := (.unsigned (.number 1)), name := "tmap_mdcv_flag" },
        .field { kind := (.unsigned (.number 1)), name := "tmap_cclv_flag" },
        .field { kind := (.unsigned (.number 1)), name := "tmap_amve_flag" },
        .field { kind := (.unsigned (.number 1)), name := "tmap_reve_flag" },
        .field { kind := (.unsigned (.number 1)), name := "tmap_ndwt_flag" },
        .if_ (.name "tmap_clli_flag") [
          .field { kind := (.class_ ⟨"ContentLightLevel", []⟩), name := "tmap_clli" }] [],
        .if_ (.name "tmap_mdcv_flag") [
          .field { kind := (.class_ ⟨"MasteringDisplayColourVolume", []⟩), name := "tmap_mdcv" }] [],
        .if_ (.name "tmap_cclv_flag") [
          .field { kind := (.class_ ⟨"ContentColourVolume", []⟩), name := "tmap_cclv" }] [],
        .if_ (.name "tmap_amve_flag") [
          .field { kind := (.class_ ⟨"AmbientViewingEnvironment", []⟩), name := "tmap_amve" }] [],
        .if_ (.name "tmap_reve_flag") [
          .field { kind := (.class_ ⟨"ReferenceViewingEnvironment", []⟩), name := "tmap_reve" }] [],
        .if_ (.name "tmap_ndwt_flag") [
          .field { kind := (.class_ ⟨"NominalDiffuseWhite", []⟩), name := "tmap_ndwt" }] []] []] [],
    .if_ (.two .or (.two .or (.two .or (.name "icc_flag") (.name "exif_flag")) (.name "xmp_flag")) (.two .and (.name "hdr_flag") (.name "gainmap_flag"))) [
      .field { kind := (.unsigned (.number 1)), name := "large_metadata_flag" }] [],
    .field { kind := (.unsigned (.number 1)), name := "large_codec_config_flag" },
    .field { kind := (.unsigned (.number 1)), name := "large_item_data_flag" },
    .if_ (.name "icc_flag") [
      .field { kind := (.unsigned (.choice (.name "large_metadata_flag") (.number 20) (.number 10))), name := "icc_data_size_minus1" }] [],
    .if_ (.two .and (.two .and (.name "hdr_flag") (.name "gainmap_flag")) (.name "tmap_icc_flag")) [
      .field { kind := (.unsigned (.choice (.name "large_metadata_flag") (.number 20) (.number 10))), name := "tmap_icc_data_size_minus1" }] [],
    .if_ (.two .and (.name "hdr_flag") (.name "gainmap_flag")) [
      .field { kind := (.unsigned (.choice (.name "large_metadata_flag") (.number 20) (.number 10))), name := "gainmap_metadata_size" }] [],
    .if_ (.two .and (.name "hdr_flag") (.name "gainmap_flag")) [
      .field { kind := (.unsigned (.choice (.name "large_item_data_flag") (.number 28) (.number 15))), name := "gainmap_item_data_size" }] [],
    .if_ (.two .and (.two .and (.name "hdr_flag") (.name "gainmap_flag")) (.two .more (.name "gainmap_item_data_size") (.number 0))) [
      .field { kind := (.unsigned (.choice (.name "large_codec_config_flag") (.number 12) (.number 3))), name := "gainmap_item_codec_config_size" }] [],
    .field { kind := (.unsigned (.choice (.name "large_codec_config_flag") (.number 12) (.number 3))), name := "main_item_codec_config_size" },
    .field { kind := (.unsigned (.choice (.name "large_item_data_flag") (.number 28) (.number 15))), name := "main_item_data_size_minus1" },
    .if_ (.name "alpha_flag") [
      .field { kind := (.unsigned (.choice (.name "large_item_data_flag") (.number 28) (.number 15))), name := "alpha_item_data_size" }] [],
    .if_ (.two .and (.name "alpha_flag") (.two .more (.name "alpha_item_data_size") (.number 0))) [
      .field { kind := (.unsigned (.choice (.name "large_codec_config_flag") (.number 12) (.number 3))), name := "alpha_item_codec_config_size" }] [],
    .if_ (.two .or (.name "exif_flag") (.name "xmp_flag")) [
      .field { kind := (.unsigned (.number 1)), name := "exif_xmp_compressed_flag" }] [],
    .if_ (.name "exif_flag") [
      .field { kind := (.unsigned (.choice (.name "large_metadata_flag") (.number 20) (.number 10))), name := "exif_data_size_minus1" }] [],
    .if_ (.name "xmp_flag") [
      .field { kind := (.unsigned (.choice (.name "large_metadata_flag") (.number 20) (.number 10))), name := "xmp_data_size_minus1" }] [],
    .field { kind := .padding, name := "trailing_bits" },
    .field { kind := (.unsigned (.number 8)), name := "main_item_codec_config", size := some (some (.name "main_item_codec_config_size")) },
    .if_ (.two .and (.name "alpha_flag") (.two .more (.name "alpha_item_data_size") (.number 0))) [
      .if_ (.two .equal (.name "alpha_item_codec_config_size") (.number 0)) [
        .set "alpha_item_codec_config_size" (.name "main_item_codec_config_size")] [
        .field { kind := (.unsigned (.number 8)), name := "alpha_item_explicit_codec_config", size := some (some (.name "alpha_item_codec_config_size")) }]] [],
    .if_ (.two .and (.two .and (.name "hdr_flag") (.name "gainmap_flag")) (.two .more (.name "gainmap_item_data_size") (.number 0))) [
      .if_ (.two .equal (.name "gainmap_item_codec_config_size") (.number 0)) [
        .set "gainmap_item_codec_config_size" (.name "main_item_codec_config_size")] [
        .field { kind := (.unsigned (.number 8)), name := "gainmap_item_explicit_codec_config", size := some (some (.name "gainmap_item_codec_config_size")) }]] [],
    .if_ (.name "icc_flag") [
      .field { kind := (.unsigned (.number 8)), name := "icc_data", size := some (some (.two .plus (.name "icc_data_size_minus1") (.number 1))) }] [],
    .if_ (.two .and (.two .and (.name "hdr_flag") (.name "gainmap_flag")) (.name "tmap_icc_flag")) [
      .field { kind := (.unsigned (.number 8)), name := "tmap_icc_data", size := some (some (.two .plus (.name "tmap_icc_data_size_minus1") (.number 1))) }] [],
    .if_ (.two .and (.two .and (.name "hdr_flag") (.name "gainmap_flag")) (.two .more (.name "gainmap_metadata_size") (.number 0))) [
      .field { kind := (.unsigned (.number 8)), name := "gainmap_metadata", size := some (some (.name "gainmap_metadata_size")) }] [],
    .if_ (.two .and (.name "alpha_flag") (.two .more (.name "alpha_item_data_size") (.number 0))) [
      .field { kind := (.unsigned (.number 8)), name := "alpha_item_data", size := some (some (.name "alpha_item_data_size")) }] [],
    .if_ (.two .and (.two .and (.name "hdr_flag") (.name "gainmap_flag")) (.two .more (.name "gainmap_item_data_size") (.number 0))) [
      .field { kind := (.unsigned (.number 8)), name := "gainmap_item_data", size := some (some (.name "gainmap_item_data_size")) }] [],
    .field { kind := (.unsigned (.number 8)), name := "main_item_data", size := some (some (.two .plus (.name "main_item_data_size_minus1") (.number 1))) },
    .if_ (.name "exif_flag") [
      .field { kind := (.unsigned (.number 8)), name := "exif_data", size := some (some (.two .plus (.name "exif_data_size_minus1") (.number 1))) }] [],
    .if_ (.name "xmp_flag") [
      .field { kind := (.unsigned (.number 8)), name := "xmp_data", size := some (some (.two .plus (.name "xmp_data_size_minus1") (.number 1))) }] []]

/-- `version` -/
def MinimizedImageBox.version : Name Nat := ⟨"version"⟩

/-- `explicit_codec_types_flag` -/
def MinimizedImageBox.explicit_codec_types_flag : Name Nat := ⟨"explicit_codec_types_flag"⟩

/-- `float_flag` -/
def MinimizedImageBox.float_flag : Name Nat := ⟨"float_flag"⟩

/-- `full_range_flag` -/
def MinimizedImageBox.full_range_flag : Name Nat := ⟨"full_range_flag"⟩

/-- `alpha_flag` -/
def MinimizedImageBox.alpha_flag : Name Nat := ⟨"alpha_flag"⟩

/-- `explicit_cicp_flag` -/
def MinimizedImageBox.explicit_cicp_flag : Name Nat := ⟨"explicit_cicp_flag"⟩

/-- `hdr_flag` -/
def MinimizedImageBox.hdr_flag : Name Nat := ⟨"hdr_flag"⟩

/-- `icc_flag` -/
def MinimizedImageBox.icc_flag : Name Nat := ⟨"icc_flag"⟩

/-- `exif_flag` -/
def MinimizedImageBox.exif_flag : Name Nat := ⟨"exif_flag"⟩

/-- `xmp_flag` -/
def MinimizedImageBox.xmp_flag : Name Nat := ⟨"xmp_flag"⟩

/-- `chroma_subsampling` -/
def MinimizedImageBox.chroma_subsampling : Name Nat := ⟨"chroma_subsampling"⟩

/-- `orientation_minus1` -/
def MinimizedImageBox.orientation_minus1 : Name Nat := ⟨"orientation_minus1"⟩

/-- `large_dimensions_flag` -/
def MinimizedImageBox.large_dimensions_flag : Name Nat := ⟨"large_dimensions_flag"⟩

/-- `width_minus1` -/
def MinimizedImageBox.width_minus1 : Name Nat := ⟨"width_minus1"⟩

/-- `height_minus1` -/
def MinimizedImageBox.height_minus1 : Name Nat := ⟨"height_minus1"⟩

/-- `chroma_is_horizontally_centered` -/
def MinimizedImageBox.chroma_is_horizontally_centered : Name Nat := ⟨"chroma_is_horizontally_centered"⟩

/-- `chroma_is_vertically_centered` -/
def MinimizedImageBox.chroma_is_vertically_centered : Name Nat := ⟨"chroma_is_vertically_centered"⟩

/-- `bit_depth_log2_minus4` -/
def MinimizedImageBox.bit_depth_log2_minus4 : Name Nat := ⟨"bit_depth_log2_minus4"⟩

/-- `high_bit_depth_flag` -/
def MinimizedImageBox.high_bit_depth_flag : Name Nat := ⟨"high_bit_depth_flag"⟩

/-- `bit_depth_minus9` -/
def MinimizedImageBox.bit_depth_minus9 : Name Nat := ⟨"bit_depth_minus9"⟩

/-- `alpha_is_premultiplied` -/
def MinimizedImageBox.alpha_is_premultiplied : Name Nat := ⟨"alpha_is_premultiplied"⟩

/-- `colour_primaries` -/
def MinimizedImageBox.colour_primaries : Name Nat := ⟨"colour_primaries"⟩

/-- `transfer_characteristics` -/
def MinimizedImageBox.transfer_characteristics : Name Nat := ⟨"transfer_characteristics"⟩

/-- `matrix_coefficients` -/
def MinimizedImageBox.matrix_coefficients : Name Nat := ⟨"matrix_coefficients"⟩

/-- `infe_type` -/
def MinimizedImageBox.infe_type : Name Nat := ⟨"infe_type"⟩

/-- `codec_config_type` -/
def MinimizedImageBox.codec_config_type : Name Nat := ⟨"codec_config_type"⟩

/-- `gainmap_flag` -/
def MinimizedImageBox.gainmap_flag : Name Nat := ⟨"gainmap_flag"⟩

/-- `gainmap_dimension_same_as_main_item_flag` -/
def MinimizedImageBox.gainmap_dimension_same_as_main_item_flag : Name Nat := ⟨"gainmap_dimension_same_as_main_item_flag"⟩

/-- `gainmap_width_minus1` -/
def MinimizedImageBox.gainmap_width_minus1 : Name Nat := ⟨"gainmap_width_minus1"⟩

/-- `gainmap_height_minus1` -/
def MinimizedImageBox.gainmap_height_minus1 : Name Nat := ⟨"gainmap_height_minus1"⟩

/-- `gainmap_matrix_coefficients` -/
def MinimizedImageBox.gainmap_matrix_coefficients : Name Nat := ⟨"gainmap_matrix_coefficients"⟩

/-- `gainmap_full_range_flag` -/
def MinimizedImageBox.gainmap_full_range_flag : Name Nat := ⟨"gainmap_full_range_flag"⟩

/-- `gainmap_chroma_subsampling` -/
def MinimizedImageBox.gainmap_chroma_subsampling : Name Nat := ⟨"gainmap_chroma_subsampling"⟩

/-- `gainmap_chroma_is_horizontally_centered` -/
def MinimizedImageBox.gainmap_chroma_is_horizontally_centered : Name Nat := ⟨"gainmap_chroma_is_horizontally_centered"⟩

/-- `gainmap_chroma_is_vertically_centered` -/
def MinimizedImageBox.gainmap_chroma_is_vertically_centered : Name Nat := ⟨"gainmap_chroma_is_vertically_centered"⟩

/-- `gainmap_float_flag` -/
def MinimizedImageBox.gainmap_float_flag : Name Nat := ⟨"gainmap_float_flag"⟩

/-- `gainmap_bit_depth_log2_minus4` -/
def MinimizedImageBox.gainmap_bit_depth_log2_minus4 : Name Nat := ⟨"gainmap_bit_depth_log2_minus4"⟩

/-- `gainmap_high_bit_depth_flag` -/
def MinimizedImageBox.gainmap_high_bit_depth_flag : Name Nat := ⟨"gainmap_high_bit_depth_flag"⟩

/-- `gainmap_bit_depth_minus9` -/
def MinimizedImageBox.gainmap_bit_depth_minus9 : Name Nat := ⟨"gainmap_bit_depth_minus9"⟩

/-- `tmap_icc_flag` -/
def MinimizedImageBox.tmap_icc_flag : Name Nat := ⟨"tmap_icc_flag"⟩

/-- `tmap_explicit_cicp_flag` -/
def MinimizedImageBox.tmap_explicit_cicp_flag : Name Nat := ⟨"tmap_explicit_cicp_flag"⟩

/-- `tmap_colour_primaries` -/
def MinimizedImageBox.tmap_colour_primaries : Name Nat := ⟨"tmap_colour_primaries"⟩

/-- `tmap_transfer_characteristics` -/
def MinimizedImageBox.tmap_transfer_characteristics : Name Nat := ⟨"tmap_transfer_characteristics"⟩

/-- `tmap_matrix_coefficients` -/
def MinimizedImageBox.tmap_matrix_coefficients : Name Nat := ⟨"tmap_matrix_coefficients"⟩

/-- `tmap_full_range_flag` -/
def MinimizedImageBox.tmap_full_range_flag : Name Nat := ⟨"tmap_full_range_flag"⟩

/-- `clli_flag` -/
def MinimizedImageBox.clli_flag : Name Nat := ⟨"clli_flag"⟩

/-- `mdcv_flag` -/
def MinimizedImageBox.mdcv_flag : Name Nat := ⟨"mdcv_flag"⟩

/-- `cclv_flag` -/
def MinimizedImageBox.cclv_flag : Name Nat := ⟨"cclv_flag"⟩

/-- `amve_flag` -/
def MinimizedImageBox.amve_flag : Name Nat := ⟨"amve_flag"⟩

/-- `reve_flag` -/
def MinimizedImageBox.reve_flag : Name Nat := ⟨"reve_flag"⟩

/-- `ndwt_flag` -/
def MinimizedImageBox.ndwt_flag : Name Nat := ⟨"ndwt_flag"⟩

/-- `clli` -/
def MinimizedImageBox.clli : Name Value := ⟨"clli"⟩

/-- `mdcv` -/
def MinimizedImageBox.mdcv : Name Value := ⟨"mdcv"⟩

/-- `cclv` -/
def MinimizedImageBox.cclv : Name Value := ⟨"cclv"⟩

/-- `amve` -/
def MinimizedImageBox.amve : Name Value := ⟨"amve"⟩

/-- `reve` -/
def MinimizedImageBox.reve : Name Value := ⟨"reve"⟩

/-- `ndwt` -/
def MinimizedImageBox.ndwt : Name Value := ⟨"ndwt"⟩

/-- `tmap_clli_flag` -/
def MinimizedImageBox.tmap_clli_flag : Name Nat := ⟨"tmap_clli_flag"⟩

/-- `tmap_mdcv_flag` -/
def MinimizedImageBox.tmap_mdcv_flag : Name Nat := ⟨"tmap_mdcv_flag"⟩

/-- `tmap_cclv_flag` -/
def MinimizedImageBox.tmap_cclv_flag : Name Nat := ⟨"tmap_cclv_flag"⟩

/-- `tmap_amve_flag` -/
def MinimizedImageBox.tmap_amve_flag : Name Nat := ⟨"tmap_amve_flag"⟩

/-- `tmap_reve_flag` -/
def MinimizedImageBox.tmap_reve_flag : Name Nat := ⟨"tmap_reve_flag"⟩

/-- `tmap_ndwt_flag` -/
def MinimizedImageBox.tmap_ndwt_flag : Name Nat := ⟨"tmap_ndwt_flag"⟩

/-- `tmap_clli` -/
def MinimizedImageBox.tmap_clli : Name Value := ⟨"tmap_clli"⟩

/-- `tmap_mdcv` -/
def MinimizedImageBox.tmap_mdcv : Name Value := ⟨"tmap_mdcv"⟩

/-- `tmap_cclv` -/
def MinimizedImageBox.tmap_cclv : Name Value := ⟨"tmap_cclv"⟩

/-- `tmap_amve` -/
def MinimizedImageBox.tmap_amve : Name Value := ⟨"tmap_amve"⟩

/-- `tmap_reve` -/
def MinimizedImageBox.tmap_reve : Name Value := ⟨"tmap_reve"⟩

/-- `tmap_ndwt` -/
def MinimizedImageBox.tmap_ndwt : Name Value := ⟨"tmap_ndwt"⟩

/-- `large_metadata_flag` -/
def MinimizedImageBox.large_metadata_flag : Name Nat := ⟨"large_metadata_flag"⟩

/-- `large_codec_config_flag` -/
def MinimizedImageBox.large_codec_config_flag : Name Nat := ⟨"large_codec_config_flag"⟩

/-- `large_item_data_flag` -/
def MinimizedImageBox.large_item_data_flag : Name Nat := ⟨"large_item_data_flag"⟩

/-- `icc_data_size_minus1` -/
def MinimizedImageBox.icc_data_size_minus1 : Name Nat := ⟨"icc_data_size_minus1"⟩

/-- `tmap_icc_data_size_minus1` -/
def MinimizedImageBox.tmap_icc_data_size_minus1 : Name Nat := ⟨"tmap_icc_data_size_minus1"⟩

/-- `gainmap_metadata_size` -/
def MinimizedImageBox.gainmap_metadata_size : Name Nat := ⟨"gainmap_metadata_size"⟩

/-- `gainmap_item_data_size` -/
def MinimizedImageBox.gainmap_item_data_size : Name Nat := ⟨"gainmap_item_data_size"⟩

/-- `gainmap_item_codec_config_size` -/
def MinimizedImageBox.gainmap_item_codec_config_size : Name Nat := ⟨"gainmap_item_codec_config_size"⟩

/-- `main_item_codec_config_size` -/
def MinimizedImageBox.main_item_codec_config_size : Name Nat := ⟨"main_item_codec_config_size"⟩

/-- `main_item_data_size_minus1` -/
def MinimizedImageBox.main_item_data_size_minus1 : Name Nat := ⟨"main_item_data_size_minus1"⟩

/-- `alpha_item_data_size` -/
def MinimizedImageBox.alpha_item_data_size : Name Nat := ⟨"alpha_item_data_size"⟩

/-- `alpha_item_codec_config_size` -/
def MinimizedImageBox.alpha_item_codec_config_size : Name Nat := ⟨"alpha_item_codec_config_size"⟩

/-- `exif_xmp_compressed_flag` -/
def MinimizedImageBox.exif_xmp_compressed_flag : Name Nat := ⟨"exif_xmp_compressed_flag"⟩

/-- `exif_data_size_minus1` -/
def MinimizedImageBox.exif_data_size_minus1 : Name Nat := ⟨"exif_data_size_minus1"⟩

/-- `xmp_data_size_minus1` -/
def MinimizedImageBox.xmp_data_size_minus1 : Name Nat := ⟨"xmp_data_size_minus1"⟩

/-- `trailing_bits` -/
def MinimizedImageBox.trailing_bits : Name Value := ⟨"trailing_bits"⟩

/-- `main_item_codec_config` -/
def MinimizedImageBox.main_item_codec_config : Name ByteArray := ⟨"main_item_codec_config"⟩

/-- `alpha_item_codec_config` -/
def MinimizedImageBox.alpha_item_codec_config : Name ByteArray := ⟨"alpha_item_codec_config"⟩

/-- `alpha_item_explicit_codec_config` -/
def MinimizedImageBox.alpha_item_explicit_codec_config : Name ByteArray := ⟨"alpha_item_explicit_codec_config"⟩

/-- `gainmap_item_codec_config` -/
def MinimizedImageBox.gainmap_item_codec_config : Name ByteArray := ⟨"gainmap_item_codec_config"⟩

/-- `gainmap_item_explicit_codec_config` -/
def MinimizedImageBox.gainmap_item_explicit_codec_config : Name ByteArray := ⟨"gainmap_item_explicit_codec_config"⟩

/-- `icc_data` -/
def MinimizedImageBox.icc_data : Name ByteArray := ⟨"icc_data"⟩

/-- `tmap_icc_data` -/
def MinimizedImageBox.tmap_icc_data : Name ByteArray := ⟨"tmap_icc_data"⟩

/-- `gainmap_metadata` -/
def MinimizedImageBox.gainmap_metadata : Name ByteArray := ⟨"gainmap_metadata"⟩

/-- `alpha_item_data` -/
def MinimizedImageBox.alpha_item_data : Name ByteArray := ⟨"alpha_item_data"⟩

/-- `gainmap_item_data` -/
def MinimizedImageBox.gainmap_item_data : Name ByteArray := ⟨"gainmap_item_data"⟩

/-- `main_item_data` -/
def MinimizedImageBox.main_item_data : Name ByteArray := ⟨"main_item_data"⟩

/-- `exif_data` -/
def MinimizedImageBox.exif_data : Name ByteArray := ⟨"exif_data"⟩

/-- `xmp_data` -/
def MinimizedImageBox.xmp_data : Name ByteArray := ⟨"xmp_data"⟩

/-- All classes of the text. -/
def classes : List Class := [
  ImageSpatialExtentsProperty, RelativeLocationProperty, ImageRotation, LayerSelectorProperty, ImageMirror, ImageScaling, RequiredReferenceTypesProperty,
  CreationTimeProperty, ModificationTimeProperty, UserDescriptionProperty, AccessibilityTextProperty, AutoExposureProperty, WhiteBalanceProperty,
  FocusProperty, FlashExposureProperty, DepthOfFieldProperty, PanoramaProperty, TargetOlsProperty, WipeTransitionEffectProperty,
  ZoomTransitionEffectProperty, FadeTransitionEffectProperty, SplitTransitionEffectProperty, SuggestedTransitionPeriodProperty,
  SuggestedTimeDisplayDurationProperty, ProgressiveDerivedImageItemInformationProperty, SingleStreamProperty, CameraExtrinsicMatrixProperty,
  CameraIntrinsicMatrixProperty, ImageOverlay, ImageGrid, VisualEquivalenceEntry, AutoExposureBracketingEntry, WhiteBalanceBracketingEntry,
  FocusBracketingEntry, FlashExposureBracketingEntry, DepthOfFieldBracketingEntry, PanoramaEntry, TextLayoutProperty, FontCharacteristicsProperty,
  CodingConstraintsBox, DirectReferenceSamplesList, AuxiliaryTypeInfoBox, DataIntegrity, MD5IntegrityBox, RegionGeometryStruct,
  MaskConfigurationProperty, RegionItem, RegionTrackConfigBox, RegionSampleEntry, RegionSample, SampleToRegionIdMappingEntry,
  UserDescriptionSampleGroupEntry, ExifDataBlock, HEVCItemData, OperatingPointsInformationProperty, HEVCAuxConfigSubType, AVCItemData,
  JPEGConfigurationProperty, JPEGConfigurationBox, VVCItemData, VvcOperatingPointsInformationProperty, VvcSubpicIDProperty, VvcSubpicOrderProperty,
  EVCItemData, ConstrainedExtentsGridProperty, DisparityAdjustmentProperty, StereoAggressorsProperty, ReferenceViewingEnvironmentBox,
  NominalDiffuseWhiteBox, ToneMapImage, ColourFormatEnhancement, ImagePyramidEntityGroup, RegionPartitionGroupBox, PixelInformationProperty,
  AuxiliaryTypeProperty, TileItemPropertyAssociationBox, TiledImageConfigurationProperty, TiledImageOffsetTable, DataEntryTiledItemBox,
  CompactVvcDecoderConfigurationRecord, MinimizedImageBox]

/-- The functions that they call. -/
def functions : List (String × (List Int → Option Int)) := []

end Heif.Gen.Iso23008_12
