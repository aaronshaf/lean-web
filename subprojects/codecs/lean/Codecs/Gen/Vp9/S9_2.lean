-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 9.2 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 9.2, from its words. -/
def process_9_2 : Function where
  name := "process_9_2"
  «section» := "9.2"
  parameters := []
  body := []

/-- Vp9 9.2.1, from its words. -/
def process_9_2_1 : Function where
  name := "process_9_2_1"
  «section» := "9.2.1"
  parameters := ["sz"]
  body := [
    .assign (.name "BoolValue") .is (.call "f" [.num 8]),
    .assign (.name "BoolRange") .is (.num 255),
    .assign (.name "BoolMaxBits") .is (.between .minus (.between .times (.num 8) (.name "sz")) (.num 8)),
    .assign (.name "Marker") .is (.call "process_9_2_2" [.num 128])]

/-- Vp9 9.2.2, from its words. -/
def process_9_2_2 : Function where
  name := "process_9_2_2"
  «section» := "9.2.2"
  parameters := ["p"]
  body := [
    .assign (.name "split") .is (.between .plus (.num 1) (.paren (.between .right (.paren (.between .times (.paren (.between .minus (.name "BoolRange") (.num 1))) (.name "p"))) (.num 8)))),
    .branch (.between .lt (.name "BoolValue") (.name "split"))
      (.block [
        .assign (.name "BoolRange") .is (.name "split"),
        .assign (.name "bool") .is (.num 0)])
      (.block [
        .assign (.name "BoolRange") .minus (.name "split"),
        .assign (.name "BoolValue") .minus (.name "split"),
        .assign (.name "bool") .is (.num 1)]),
    .whileLoop (.between .lt (.name "BoolRange") (.num 128))
      (.block [
        .branch (.between .gt (.name "BoolMaxBits") (.num 0))
          (.block [
            .assign (.name "newBit") .is (.call "f" [.num 1]),
            .assign (.name "BoolMaxBits") .minus (.num 1)])
          (.block [
            .assign (.name "newBit") .is (.num 0)]),
        .assign (.name "BoolRange") .is (.between .times (.name "BoolRange") (.num 2)),
        .assign (.name "BoolValue") .is (.between .plus (.paren (.between .left (.name "BoolValue") (.num 1))) (.name "newBit"))])]

/-- Vp9 9.2.3, from its words. -/
def process_9_2_3 : Function where
  name := "process_9_2_3"
  «section» := "9.2.3"
  parameters := []
  body := [
    .assign (.name "Padding_Start") .is (.call "get_position" []),
    .step (.call "advance" [.name "BoolMaxBits"])]

/-- Vp9 9.2.4, from its words. -/
def process_9_2_4 : Function where
  name := "process_9_2_4"
  «section» := "9.2.4"
  parameters := ["n"]
  body := [
    .assign (.name "x") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "x") .is (.between .plus (.between .times (.num 2) (.name "x")) (.call "read_bool" [.num 128]))]),
    .give (some (.name "x"))]

end Codecs.Vp9
