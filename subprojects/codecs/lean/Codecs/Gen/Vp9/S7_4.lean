-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 7.4 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 7.4.1, from its words. -/
def clear_above_context : Function where
  name := "clear_above_context"
  «section» := "7.4.1"
  parameters := []
  body := [
    .assign (.name "AboveNonzeroContext") .is (.every (.num 0)),
    .assign (.name "AbovePartitionContext") .is (.every (.num 0)),
    .assign (.name "AboveSegPredContext") .is (.every (.num 0))]

/-- Vp9 7.4.2, from its words. -/
def clear_left_context : Function where
  name := "clear_left_context"
  «section» := "7.4.2"
  parameters := []
  body := [
    .assign (.name "LeftNonzeroContext") .is (.every (.num 0)),
    .assign (.name "LeftPartitionContext") .is (.every (.num 0)),
    .assign (.name "LeftSegPredContext") .is (.every (.num 0))]

end Codecs.Vp9
