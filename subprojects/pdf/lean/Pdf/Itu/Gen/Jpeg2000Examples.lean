namespace Pdf.Jpeg2000.Examples

/-- The samples of a component, 13 in a row (T.800, table J.3). -/
def picture : List Int := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
  2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 3, 3, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12,
  4, 4, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11, 12, 5, 5, 5, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13,
  6, 6, 6, 6, 7, 7, 8, 9, 10, 10, 11, 12, 13, 7, 7, 7, 7, 8, 8, 9, 9, 10, 11, 12, 13, 13,
  8, 8, 8, 8, 8, 9, 10, 10, 11, 12, 12, 13, 14, 9, 9, 9, 9, 9, 10, 10, 11, 12, 12, 13, 14, 15,
  10, 10, 10, 10, 10, 11, 11, 12, 12, 13, 14, 14, 15, 11, 11, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 16,
  12, 12, 12, 12, 12, 13, 13, 13, 14, 15, 15, 16, 16, 13, 13, 13, 13, 13, 13, 14, 14, 15, 15, 16, 17, 17,
  14, 14, 14, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 15, 15, 15, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 19, 20]

/-- What the irreversible filter makes of it on two levels, rounded: the sub-bands from the lowest one on, each with how many coefficients stand in a row
(T.800, tables J.4 to J.17). -/
def irreversible : List (Nat × List Int) := [
  (4, [1, 4, 8, 11, 4, 5, 8, 11, 8, 9, 11, 13, 12, 12, 14, 16, 15, 15, 17, 18]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3, [-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (6, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0]),
  (7, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (6, [-1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 0, 0, 0, -1, 0])]

/-- What the reversible filter makes of it on two levels, rounded: the sub-bands from the lowest one on, each with how many coefficients stand in a row
(T.800, tables J.4 to J.17). -/
def reversible : List (Nat × List Int) := [
  (4, [0, 4, 8, 12, 4, 5, 8, 12, 8, 8, 11, 15, 12, 12, 14, 18, 16, 16, 18, 20]),
  (3, [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]),
  (4, [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3, [-1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0]),
  (6, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (7, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0]),
  (6, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]

/-- A codestream (T.800, J.10). -/
def stream : List UInt8 := [
  0xFF, 0x4F, 0xFF, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x01, 0x07, 0x01, 0x01, 0xFF, 0x5C, 0x00, 0x07, 0x40, 0x40, 0x48, 0x48, 0x50, 0xFF, 0x52, 0x00, 0x0C, 0x00, 0x00,
  0x00, 0x01, 0x00, 0x01, 0x04, 0x04, 0x00, 0x01, 0xFF, 0x90, 0x00, 0x0A, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1E, 0x00, 0x01,
  0xFF, 0x93, 0xC7, 0xD4, 0x0C, 0x01, 0x8F, 0x0D, 0xC8, 0x75, 0x5D, 0xC0, 0x7C, 0x21, 0x80, 0x0F, 0xB1, 0x76, 0xFF, 0xD9]

/-- The decisions of its first code-block, each with the label of its context (T.800, table J.22). -/
def firstDecisions : List (Nat × Nat) := [
  (17, 1), (18, 1), (18, 1), (9, 1), (3, 0), (3, 1), (10, 0), (3, 1), (10, 0), (15, 0), (0, 1), (9, 1), (4, 1), (10, 0), (15, 1), (15, 0),
  (15, 1), (16, 0), (15, 0), (16, 0), (16, 1), (16, 1), (16, 0), (16, 0), (16, 1), (16, 1), (16, 1), (16, 0), (16, 1), (16, 0), (16, 0), (16, 0),
  (16, 0), (16, 1)]

/-- The decisions of its second code-block, each with the label of its context (T.800, table J.23). -/
def secondDecisions : List (Nat × Nat) := [
  (17, 1), (18, 0), (18, 1), (9, 0), (3, 0), (0, 0), (3, 0), (3, 0), (14, 0), (0, 0), (3, 1), (10, 0), (3, 1), (10, 0), (3, 0), (16, 1)]

/-- The coefficients of both, and the samples (T.800, J.10.4, J.10.5). -/
def firstCoefficients : List Int := [-26, -22, -30, -32, -19]
def secondCoefficients : List Int := [1, 5, 1, 0]
def samples : List Int := [101, 103, 104, 105, 96, 97, 96, 102, 109]

/-- All pairs of numbers of an example of tiles, in their order, and the left and right sides of its columns and the upper and lower ones of its rows
(T.800, B.4). -/
def tilePairs : List (Nat × Nat) := [
  (1432, 954), (152, 234), (152, 234), (1431, 953), (76, 117), (715, 476), (396, 297), (0, 0), (1, 1), (1, 2), (2, 1), (2, 2), (1, 1), (2, 2),
  (1, 1), (2, 1), (1, 2), (2, 2), (792, 594), (396, 297), (1188, 891), (396, 297)]
def tileEdges : List (List Nat) := [[152, 396, 792, 1188], [396, 792, 1188, 1432], [234, 297, 594, 891], [297, 594, 891, 954]]

/-- The bits for the first three numbers of a tag tree (T.800, B.10.2). -/
def treeCodes : List String := ["01111", "001", "101"]

/-- The bits for lengths (T.800, B.10.7.1). -/
def oneLength : List String := ["0110", "0011111", "110101100", "1010000110"]

/-- The bits for lengths (T.800, B.10.7.2). -/
def manyLengths : List String := ["111110", "00000110", "001001011", "10000110", "11000000"]

/-- The headers of two packets of a precinct with three code-blocks in a row and two rows, up to the end of its first sub-band, and what they say of a block
by its column and its row: a 0 for how many bit-planes are missing, a 1 for how many passes come and a 2 for how many bytes (T.800, table B.5). -/
def headers : List (String × List (Nat × Nat × Nat × Nat)) := [
  ("1111000111110000100101101000100000", [(0, 0, 0, 3), (0, 0, 1, 3), (0, 0, 2, 4), (1, 0, 0, 4), (1, 0, 1, 2), (1, 0, 2, 4)]),
  ("111100010100100110000110001100010", [(0, 0, 1, 3), (0, 0, 2, 10), (1, 1, 0, 3), (1, 1, 1, 1), (1, 1, 2, 1), (2, 1, 0, 6), (2, 1, 1, 1), (2, 1, 2, 2)])]

/-- Four coefficients below each other, and in which pass each of their bits is coded, from the first pass on (T.800, table D.6). -/
def column : List Int := [10, 1, 3, -7]
def columnPasses : List (List (Option Nat)) := [
  [some 1, some 0, some 0, some 0],
  [none, some 0, none, none],
  [some 0, none, none, none],
  [none, none, some 0, some 1],
  [none, some 0, some 1, none],
  [some 1, none, none, some 1],
  [none, none, none, none],
  [none, some 1, none, none],
  [some 0, none, some 1, some 1],
  [none, none, none, none]]

/-- The impulse responses of the irreversible analysis filters, the low-pass and the high-pass one, by their places and in 10⁻¹⁵ (T.800, table J.1). -/
def analysis : List (List (Int × Int)) := [
  [(-4, 26748757410810), (-3, -16864118442875), (-2, -78223266528990), (-1, 266864118442875), (0, 602949018236360), (1, 266864118442875), (2, -78223266528990), (3, -16864118442875), (4, 26748757410810)],
  [(-4, 91271763114250), (-3, -57543526228500), (-2, -591271763114250), (-1, 1115087052457000), (0, -591271763114250), (1, -57543526228500), (2, 91271763114250)]]

/-- The impulse responses of the irreversible synthesis filters, the low-pass and the high-pass one, by their places and in 10⁻¹⁵ (T.800, table J.2). -/
def synthesis : List (List (Int × Int)) := [
  [(-3, -91271763114250), (-2, -57543526228500), (-1, 591271763114250), (0, 1115087052457000), (1, 591271763114250), (2, -57543526228500), (3, -91271763114250)],
  [(-3, 26748757410811), (-2, 16864118442875), (-1, -78223266528990), (0, -266864118442875), (1, 602949018236360), (2, -266864118442875), (3, -78223266528990), (4, 16864118442875), (5, 26748757410811)]]

end Pdf.Jpeg2000.Examples
