-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Cell

/-! # VP9, what printed tables say, and formulas about time -/

namespace Codecs.Vp9

open Codecs.Notation

/-- What some printed tables say to a program, a list for each row, by their units. -/
def printed : List (String × List (List Cell)) := [
  ("A.1/table-1", [
    [.number 1 0, .number 829440 0, .number 36864 0, .number 200 0, .number 400 0, .number 2 0, .number 1 0, .number 4 0, .number 8 0, .blank],
    [.number 11 1, .number 2764800 0, .number 73728 0, .number 800 0, .number 1000 0, .number 2 0, .number 1 0, .number 4 0, .number 8 0, .blank],
    [.number 2 0, .number 4608000 0, .number 122880 0, .number 1800 0, .number 1500 0, .number 2 0, .number 1 0, .number 4 0, .number 8 0, .blank],
    [.number 21 1, .number 9216000 0, .number 245760 0, .number 3600 0, .number 2800 0, .number 2 0, .number 2 0, .number 4 0, .number 8 0, .blank],
    [.number 3 0, .number 20736000 0, .number 552960 0, .number 7200 0, .number 6000 0, .number 2 0, .number 4 0, .number 4 0, .number 8 0, .blank],
    [.number 31 1, .number 36864000 0, .number 983040 0, .number 12000 0, .number 10000 0, .number 2 0, .number 4 0, .number 4 0, .number 8 0, .blank],
    [.number 4 0, .number 83558400 0, .number 2228224 0, .number 18000 0, .number 16000 0, .number 4 0, .number 4 0, .number 4 0, .number 8 0, .blank],
    [.number 41 1, .number 160432128 0, .number 2228224 0, .number 30000 0, .number 18000 0, .number 4 0, .number 4 0, .number 5 0, .number 6 0, .blank],
    [.number 5 0, .number 311951360 0, .number 8912896 0, .number 60000 0, .number 36000 0, .number 6 0, .number 8 0, .number 6 0, .number 4 0, .blank],
    [.number 51 1, .number 588251136 0, .number 8912896 0, .number 120000 0, .number 46000 0, .number 8 0, .number 8 0, .number 10 0, .number 4 0, .blank],
    [.number 52 1, .number 1176502272 0, .number 8912896 0, .number 180000 0, .blank, .number 8 0, .number 8 0, .number 10 0, .number 4 0, .blank],
    [.number 6 0, .number 1176502272 0, .number 35651584 0, .number 180000 0, .blank, .number 8 0, .number 16 0, .number 10 0, .number 4 0, .blank],
    [.number 61 1, .number 2353004544 0, .number 35651584 0, .number 240000 0, .blank, .number 8 0, .number 16 0, .number 10 0, .number 4 0, .blank],
    [.number 62 1, .number 4706009088 0, .number 35651584 0, .number 480000 0, .blank, .number 8 0, .number 16 0, .number 10 0, .number 4 0, .blank]])]

/-- Formulas about time, by their units. -/
def formulas : List (String × List Stmt) := [
  ]

/-- The functions of the model of a decoder. -/
def modelFunctions : List Function := []

end Codecs.Vp9
