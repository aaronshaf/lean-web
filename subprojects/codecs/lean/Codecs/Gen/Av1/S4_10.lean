-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 4.10 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 4.10.3. -/
def uvlc : Function where
  name := "uvlc"
  «section» := "4.10.3"
  parameters := []
  body := [
    .assign (.name "leadingZeros") .is (.num 0),
    .whileLoop (.num 1)
      (.block [
        .read (.name "done") (some (.call "f" [.num 1])),
        .branch (.name "done")
          (.leave) .skip,
        .step (.after (.name "leadingZeros") true)]),
    .branch (.between .ge (.name "leadingZeros") (.num 32))
      (.block [
        .give (some (.between .minus (.paren (.between .left (.num 1) (.num 32))) (.num 1)))]) .skip,
    .read (.name "value") (some (.call "f" [.name "leadingZeros"])),
    .give (some (.between .minus (.between .plus (.name "value") (.paren (.between .left (.num 1) (.name "leadingZeros")))) (.num 1)))]

/-- Av1 4.10.4. -/
def le : Function where
  name := "le"
  «section» := "4.10.4"
  parameters := ["n"]
  body := [
    .assign (.name "t") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .read (.name "byte") (some (.call "f" [.num 8])),
        .assign (.name "t") .plus (.paren (.between .left (.name "byte") (.paren (.between .times (.name "i") (.num 8)))))]),
    .give (some (.name "t"))]

/-- Av1 4.10.5. -/
def leb128 : Function where
  name := "leb128"
  «section» := "4.10.5"
  parameters := []
  body := [
    .assign (.name "value") .is (.num 0),
    .assign (.name "Leb128Bytes") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .read (.name "leb128_byte") (some (.call "f" [.num 8])),
        .assign (.name "value") .bitOr (.paren (.between .left (.paren (.between .bitAnd (.name "leb128_byte") (.num 127))) (.paren (.between .times (.name "i") (.num 7))))),
        .assign (.name "Leb128Bytes") .plus (.num 1),
        .branch (.before .not (.paren (.between .bitAnd (.name "leb128_byte") (.num 128))))
          (.block [
            .leave]) .skip]),
    .give (some (.name "value"))]

/-- Av1 4.10.6. -/
def su : Function where
  name := "su"
  «section» := "4.10.6"
  parameters := ["n"]
  body := [
    .read (.name "value") (some (.call "f" [.name "n"])),
    .assign (.name "signMask") .is (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 1)))),
    .branch (.between .bitAnd (.name "value") (.name "signMask"))
      (.assign (.name "value") .is (.between .minus (.name "value") (.between .times (.num 2) (.name "signMask")))) .skip,
    .give (some (.name "value"))]

/-- Av1 4.10.7. -/
def ns : Function where
  name := "ns"
  «section» := "4.10.7"
  parameters := ["n"]
  body := [
    .assign (.name "w") .is (.between .plus (.call "FloorLog2" [.name "n"]) (.num 1)),
    .assign (.name "m") .is (.between .minus (.paren (.between .left (.num 1) (.name "w"))) (.name "n")),
    .read (.name "v") (some (.call "f" [.between .minus (.name "w") (.num 1)])),
    .branch (.between .lt (.name "v") (.name "m"))
      (.give (some (.name "v"))) .skip,
    .read (.name "extra_bit") (some (.call "f" [.num 1])),
    .give (some (.between .plus (.between .minus (.paren (.between .left (.name "v") (.num 1))) (.name "m")) (.name "extra_bit")))]

/-- Av1 4.10.10. -/
def NS : Function where
  name := "NS"
  «section» := "4.10.10"
  parameters := ["n"]
  body := [
    .assign (.name "w") .is (.between .plus (.call "FloorLog2" [.name "n"]) (.num 1)),
    .assign (.name "m") .is (.between .minus (.paren (.between .left (.num 1) (.name "w"))) (.name "n")),
    .read (.name "v") (some (.call "L" [.between .minus (.name "w") (.num 1)])),
    .branch (.between .lt (.name "v") (.name "m"))
      (.give (some (.name "v"))) .skip,
    .read (.name "extra_bit") (some (.call "L" [.num 1])),
    .give (some (.between .plus (.between .minus (.paren (.between .left (.name "v") (.num 1))) (.name "m")) (.name "extra_bit")))]

/-- Av1 4.10.8, from its words. -/
def L : Function where
  name := "L"
  «section» := "4.10.8"
  parameters := ["n"]
  body := [
    .give (some (.call "read_literal" [.name "n"]))]

end Codecs.Av1
