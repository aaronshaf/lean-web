import Raster.Sdl

/-!
# The AV1 image file format

The classes of its boxes, by the section in which each stands. A program writes this from the text.
-/

namespace Heif.Gen.Avif

open Raster.Sdl

/-- operating-point-selector-property-syntax -/
def OperatingPointSelectorProperty : Class where
  name := "OperatingPointSelectorProperty"
  parent := some ⟨"ItemProperty", [(none, (.code "a1op"))]⟩
  body := [
    .field { kind := (.unsigned (.number 8)), name := "op_index" }]

/-- `op_index` -/
def OperatingPointSelectorProperty.op_index : Name Nat := ⟨"op_index"⟩

/-- layered-image-indexing-property-syntax -/
def AV1LayeredImageIndexingProperty : Class where
  name := "AV1LayeredImageIndexingProperty"
  parent := some ⟨"ItemProperty", [(none, (.code "a1lx"))]⟩
  body := [
    .field { kind := (.unsigned (.number 7)), name := "reserved" },
    .field { kind := (.unsigned (.number 1)), name := "large_size" },
    .set "FieldLength" (.two .times (.two .plus (.name "large_size") (.number 1)) (.number 16)),
    .field { kind := (.unsigned (.name "FieldLength")), name := "layer_size", size := some (some (.number 3)) }]

/-- `reserved` -/
def AV1LayeredImageIndexingProperty.reserved : Name Nat := ⟨"reserved"⟩

/-- `large_size` -/
def AV1LayeredImageIndexingProperty.large_size : Name Nat := ⟨"large_size"⟩

/-- `layer_size` -/
def AV1LayeredImageIndexingProperty.layer_size : Name (List Value) := ⟨"layer_size"⟩

/-- sample-transform-syntax -/
def SampleTransform : Class where
  name := "SampleTransform"
  body := [
    .field { kind := (.unsigned (.number 2)), name := "version", value := some (.number 0) },
    .field { kind := (.unsigned (.number 4)), name := "reserved" },
    .field { kind := (.unsigned (.number 2)), name := "bit_depth" },
    .field { kind := (.unsigned (.number 8)), name := "token_count" },
    .for_ "i" (some (.number 0)) (some (.two .less (.name "i") (.name "token_count"))) (some (.two .plus (.name "i") (.number 1))) [
      .field { kind := (.unsigned (.number 8)), name := "token" },
      .if_ (.two .equal (.name "token") (.number 0)) [
        .field { kind := (.signed (.two .left (.number 1) (.two .plus (.name "bit_depth") (.number 3)))), name := "constant" }] [
        .if_ (.two .atMost (.name "token") (.number 32)) [] [
          .if_ (.two .and (.two .atLeast (.name "token") (.number 64)) (.two .atMost (.name "token") (.number 67))) [] [
            .if_ (.two .and (.two .atLeast (.name "token") (.number 128)) (.two .atMost (.name "token") (.number 137))) [] []]]]]]

/-- `version` -/
def SampleTransform.version : Name Nat := ⟨"version"⟩

/-- `reserved` -/
def SampleTransform.reserved : Name Nat := ⟨"reserved"⟩

/-- `bit_depth` -/
def SampleTransform.bit_depth : Name Nat := ⟨"bit_depth"⟩

/-- `token_count` -/
def SampleTransform.token_count : Name Nat := ⟨"token_count"⟩

/-- `i` -/
def SampleTransform.i : Name (List Fields) := ⟨"i"⟩

/-- `token` -/
def SampleTransform.token : Name Nat := ⟨"token"⟩

/-- `constant` -/
def SampleTransform.constant : Name Int := ⟨"constant"⟩

/-- All classes of the text. -/
def classes : List Class := [
  OperatingPointSelectorProperty, AV1LayeredImageIndexingProperty, SampleTransform]

/-- The functions that they call. -/
def functions : List (String × (List Int → Option Int)) := []

end Heif.Gen.Avif
