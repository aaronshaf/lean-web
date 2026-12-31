namespace Pdf.Jbig2.Gen

/-- What a line of a table of words stands for: a range, one that goes on below or above, or no number. -/
inductive Kind where
  | range
  | lower
  | upper
  | none
deriving Repr, DecidableEq, Inhabited

/-- A line: the least number of its range, or the largest one where it goes on below; how long its word is; and how many bits stand behind that. -/
structure Line where
  kind : Kind
  least : Int
  wordLength : Nat
  rangeLength : Nat
deriving Repr, DecidableEq, Inhabited

/-- Where the adaptive pixels are by themselves: of a template, and whether it is the extended one, as how far right and down (T.88, table 5). -/
def nominal : List (Nat × Bool × List (Int × Int)) := [
  (0, true, [(-2, 0), (0, -2), (-2, -1), (-1, -2), (1, -2), (2, -1), (-3, 0), (-4, 0), (2, -2), (3, -1), (-2, -2), (-3, -1)]),
  (0, false, [(3, -1), (-3, -1), (2, -2), (-2, -2)]),
  (1, false, [(3, -1)]),
  (2, false, [(2, -1)]),
  (3, false, [(2, -1)])]

/-- The ranges of whole numbers without their signs: the least one, and how many bits it has (T.88, table A.1, Figure A.1). -/
def integers : List (Nat × Nat) := [(0, 2), (4, 4), (20, 6), (84, 8), (340, 12), (4436, 32)]

/-- The standard tables, B.1 to B.15 (T.88, B.5). -/
def tables : List (List Line) := [
  [⟨.range, 0, 1, 4⟩, ⟨.range, 16, 2, 8⟩, ⟨.range, 272, 3, 16⟩, ⟨.upper, 65808, 3, 32⟩],
  [⟨.range, 0, 1, 0⟩, ⟨.range, 1, 2, 0⟩, ⟨.range, 2, 3, 0⟩, ⟨.range, 3, 4, 3⟩,
    ⟨.range, 11, 5, 6⟩, ⟨.upper, 75, 6, 32⟩, ⟨.none, 0, 6, 0⟩],
  [⟨.range, (-256), 8, 8⟩, ⟨.range, 0, 1, 0⟩, ⟨.range, 1, 2, 0⟩, ⟨.range, 2, 3, 0⟩,
    ⟨.range, 3, 4, 3⟩, ⟨.range, 11, 5, 6⟩, ⟨.lower, (-257), 8, 32⟩, ⟨.upper, 75, 7, 32⟩,
    ⟨.none, 0, 6, 0⟩],
  [⟨.range, 1, 1, 0⟩, ⟨.range, 2, 2, 0⟩, ⟨.range, 3, 3, 0⟩, ⟨.range, 4, 4, 3⟩,
    ⟨.range, 12, 5, 6⟩, ⟨.upper, 76, 5, 32⟩],
  [⟨.range, (-255), 7, 8⟩, ⟨.range, 1, 1, 0⟩, ⟨.range, 2, 2, 0⟩, ⟨.range, 3, 3, 0⟩,
    ⟨.range, 4, 4, 3⟩, ⟨.range, 12, 5, 6⟩, ⟨.lower, (-256), 7, 32⟩, ⟨.upper, 76, 6, 32⟩],
  [⟨.range, (-2048), 5, 10⟩, ⟨.range, (-1024), 4, 9⟩, ⟨.range, (-512), 4, 8⟩, ⟨.range, (-256), 4, 7⟩,
    ⟨.range, (-128), 5, 6⟩, ⟨.range, (-64), 5, 5⟩, ⟨.range, (-32), 4, 5⟩, ⟨.range, 0, 2, 7⟩,
    ⟨.range, 128, 3, 7⟩, ⟨.range, 256, 3, 8⟩, ⟨.range, 512, 4, 9⟩, ⟨.range, 1024, 4, 10⟩,
    ⟨.lower, (-2049), 6, 32⟩, ⟨.upper, 2048, 6, 32⟩],
  [⟨.range, (-1024), 4, 9⟩, ⟨.range, (-512), 3, 8⟩, ⟨.range, (-256), 4, 7⟩, ⟨.range, (-128), 5, 6⟩,
    ⟨.range, (-64), 5, 5⟩, ⟨.range, (-32), 4, 5⟩, ⟨.range, 0, 4, 5⟩, ⟨.range, 32, 5, 5⟩,
    ⟨.range, 64, 5, 6⟩, ⟨.range, 128, 4, 7⟩, ⟨.range, 256, 3, 8⟩, ⟨.range, 512, 3, 9⟩,
    ⟨.range, 1024, 3, 10⟩, ⟨.lower, (-1025), 5, 32⟩, ⟨.upper, 2048, 5, 32⟩],
  [⟨.range, (-15), 8, 3⟩, ⟨.range, (-7), 9, 1⟩, ⟨.range, (-5), 8, 1⟩, ⟨.range, (-3), 9, 0⟩,
    ⟨.range, (-2), 7, 0⟩, ⟨.range, (-1), 4, 0⟩, ⟨.range, 0, 2, 1⟩, ⟨.range, 2, 5, 0⟩,
    ⟨.range, 3, 6, 0⟩, ⟨.range, 4, 3, 4⟩, ⟨.range, 20, 6, 1⟩, ⟨.range, 22, 4, 4⟩,
    ⟨.range, 38, 4, 5⟩, ⟨.range, 70, 5, 6⟩, ⟨.range, 134, 5, 7⟩, ⟨.range, 262, 6, 7⟩,
    ⟨.range, 390, 7, 8⟩, ⟨.range, 646, 6, 10⟩, ⟨.lower, (-16), 9, 32⟩, ⟨.upper, 1670, 9, 32⟩,
    ⟨.none, 0, 2, 0⟩],
  [⟨.range, (-31), 8, 4⟩, ⟨.range, (-15), 9, 2⟩, ⟨.range, (-11), 8, 2⟩, ⟨.range, (-7), 9, 1⟩,
    ⟨.range, (-5), 7, 1⟩, ⟨.range, (-3), 4, 1⟩, ⟨.range, (-1), 3, 1⟩, ⟨.range, 1, 3, 1⟩,
    ⟨.range, 3, 5, 1⟩, ⟨.range, 5, 6, 1⟩, ⟨.range, 7, 3, 5⟩, ⟨.range, 39, 6, 2⟩,
    ⟨.range, 43, 4, 5⟩, ⟨.range, 75, 4, 6⟩, ⟨.range, 139, 5, 7⟩, ⟨.range, 267, 5, 8⟩,
    ⟨.range, 523, 6, 8⟩, ⟨.range, 779, 7, 9⟩, ⟨.range, 1291, 6, 11⟩, ⟨.lower, (-32), 9, 32⟩,
    ⟨.upper, 3339, 9, 32⟩, ⟨.none, 0, 2, 0⟩],
  [⟨.range, (-21), 7, 4⟩, ⟨.range, (-5), 8, 0⟩, ⟨.range, (-4), 7, 0⟩, ⟨.range, (-3), 5, 0⟩,
    ⟨.range, (-2), 2, 2⟩, ⟨.range, 2, 5, 0⟩, ⟨.range, 3, 6, 0⟩, ⟨.range, 4, 7, 0⟩,
    ⟨.range, 5, 8, 0⟩, ⟨.range, 6, 2, 6⟩, ⟨.range, 70, 5, 5⟩, ⟨.range, 102, 6, 5⟩,
    ⟨.range, 134, 6, 6⟩, ⟨.range, 198, 6, 7⟩, ⟨.range, 326, 6, 8⟩, ⟨.range, 582, 6, 9⟩,
    ⟨.range, 1094, 6, 10⟩, ⟨.range, 2118, 7, 11⟩, ⟨.lower, (-22), 8, 32⟩, ⟨.upper, 4166, 8, 32⟩,
    ⟨.none, 0, 2, 0⟩],
  [⟨.range, 1, 1, 0⟩, ⟨.range, 2, 2, 1⟩, ⟨.range, 4, 4, 0⟩, ⟨.range, 5, 4, 1⟩,
    ⟨.range, 7, 5, 1⟩, ⟨.range, 9, 5, 2⟩, ⟨.range, 13, 6, 2⟩, ⟨.range, 17, 7, 2⟩,
    ⟨.range, 21, 7, 3⟩, ⟨.range, 29, 7, 4⟩, ⟨.range, 45, 7, 5⟩, ⟨.range, 77, 7, 6⟩,
    ⟨.upper, 141, 7, 32⟩],
  [⟨.range, 1, 1, 0⟩, ⟨.range, 2, 2, 0⟩, ⟨.range, 3, 3, 1⟩, ⟨.range, 5, 5, 0⟩,
    ⟨.range, 6, 5, 1⟩, ⟨.range, 8, 6, 1⟩, ⟨.range, 10, 7, 0⟩, ⟨.range, 11, 7, 1⟩,
    ⟨.range, 13, 7, 2⟩, ⟨.range, 17, 7, 3⟩, ⟨.range, 25, 7, 4⟩, ⟨.range, 41, 8, 5⟩,
    ⟨.upper, 73, 8, 32⟩],
  [⟨.range, 1, 1, 0⟩, ⟨.range, 2, 3, 0⟩, ⟨.range, 3, 4, 0⟩, ⟨.range, 4, 5, 0⟩,
    ⟨.range, 5, 4, 1⟩, ⟨.range, 7, 3, 3⟩, ⟨.range, 15, 6, 1⟩, ⟨.range, 17, 6, 2⟩,
    ⟨.range, 21, 6, 3⟩, ⟨.range, 29, 6, 4⟩, ⟨.range, 45, 6, 5⟩, ⟨.range, 77, 7, 6⟩,
    ⟨.upper, 141, 7, 32⟩],
  [⟨.range, (-2), 3, 0⟩, ⟨.range, (-1), 3, 0⟩, ⟨.range, 0, 1, 0⟩, ⟨.range, 1, 3, 0⟩,
    ⟨.range, 2, 3, 0⟩],
  [⟨.range, (-24), 7, 4⟩, ⟨.range, (-8), 6, 2⟩, ⟨.range, (-4), 5, 1⟩, ⟨.range, (-2), 4, 0⟩,
    ⟨.range, (-1), 3, 0⟩, ⟨.range, 0, 1, 0⟩, ⟨.range, 1, 3, 0⟩, ⟨.range, 2, 4, 0⟩,
    ⟨.range, 3, 5, 1⟩, ⟨.range, 5, 6, 2⟩, ⟨.range, 9, 7, 4⟩, ⟨.lower, (-25), 7, 32⟩,
    ⟨.upper, 25, 7, 32⟩]]

/-- The estimates of the arithmetic coder: how much of the interval is the less probable decision's, the next estimate behind the more probable one
and behind the other, and whether they change their places then (T.88, table E.1). -/
def estimates : List (Nat × Nat × Nat × Bool) := [
  (0x5601, 1, 1, true), (0x3401, 2, 6, false), (0x1801, 3, 9, false), (0x0AC1, 4, 12, false), (0x0521, 5, 29, false),
  (0x0221, 38, 33, false), (0x5601, 7, 6, true), (0x5401, 8, 14, false), (0x4801, 9, 14, false), (0x3801, 10, 14, false),
  (0x3001, 11, 17, false), (0x2401, 12, 18, false), (0x1C01, 13, 20, false), (0x1601, 29, 21, false), (0x5601, 15, 14, true),
  (0x5401, 16, 14, false), (0x5101, 17, 15, false), (0x4801, 18, 16, false), (0x3801, 19, 17, false), (0x3401, 20, 18, false),
  (0x3001, 21, 19, false), (0x2801, 22, 19, false), (0x2401, 23, 20, false), (0x2201, 24, 21, false), (0x1C01, 25, 22, false),
  (0x1801, 26, 23, false), (0x1601, 27, 24, false), (0x1401, 28, 25, false), (0x1201, 29, 26, false), (0x1101, 30, 27, false),
  (0x0AC1, 31, 28, false), (0x09C1, 32, 29, false), (0x08A1, 33, 30, false), (0x0521, 34, 31, false), (0x0441, 35, 32, false),
  (0x02A1, 36, 33, false), (0x0221, 37, 34, false), (0x0141, 38, 35, false), (0x0111, 39, 36, false), (0x0085, 40, 37, false),
  (0x0049, 41, 38, false), (0x0025, 42, 39, false), (0x0015, 43, 40, false), (0x0009, 44, 41, false), (0x0005, 45, 42, false),
  (0x0001, 45, 43, false), (0x5601, 46, 46, false)]

end Pdf.Jbig2.Gen
