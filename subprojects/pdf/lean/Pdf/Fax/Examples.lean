/-!
# The examples that T.4 and T.6 draw

A figure has two lines, one above the other, and the modes or the bits by which the lower one is coded (ITU-T T.4, 4.2.1.3.2, 4.4 and 4.4.3;
T.6, 2.2). Here is what each of them draws, in the order of the figures. `Pdf.FaxTest` codes and reads them.
-/

namespace Pdf.Fax.Examples

/-- A line below another one: the changes of both, as places from 0 on, and the bits of the lower line, a group for each word. What a figure
draws from the middle of a line on begins at `a0`, where the line has a color, with the changes behind that. `rest` has the bits up to the end
of the line where the figure doesn't go so far. -/
structure Drawn where
  columns : Nat
  above : List Nat
  a0 : Int := -1
  isBlack : Bool := false
  changes : List Nat
  bits : String
  rest : String := ""
deriving Repr, Inhabited

/-- The coding modes, each in a line that begins and ends with what is drawn: a pass mode; `b2` right above `a1`, which is no pass mode; and a
change two places left of `b1`, for which the vertical mode comes (Figures 4 to 6 of T.4, 2 to 4 of T.6). -/
def modes : List Drawn := [
  { columns := 14, above := [0, 4, 6, 9], changes := [0, 2, 12], bits := "1 000010 0001 000010 1" },
  { columns := 14, above := [0, 4, 6, 9], changes := [0, 2, 9], bits := "1 000010 0000011 1" },
  { columns := 21, above := [1, 6, 14, 18], changes := [12, 19], bits := "0001 000010 011 1" }]

/-- The last of these lines with the horizontal mode, whose two runs the figure shows as well. Whoever writes a line takes the vertical one
there, and whoever reads it takes both. -/
def horizontal : Drawn :=
  { columns := 21, above := [1, 6, 14, 18], changes := [12, 19], bits := "0001 001 1110 00011 1" }

/-- The beginnings of five lines with 1728 elements, each with the rest of its line in black or white (T.4, Figure 10). -/
def beginnings : List Drawn := [
  { columns := 1728, above := [0], changes := [0], bits := "1", rest := "1" },
  { columns := 1728, above := [1], changes := [0], bits := "010", rest := "1" },
  { columns := 1728, above := [0, 3], changes := [], bits := "0001", rest := "1" },
  { columns := 1728, above := [0], changes := [2], bits := "000011", rest := "1" },
  { columns := 1728, above := [9], changes := [0, 3, 10], bits := "001 00110101 10 011", rest := "1" }]

/-- The ends of eight lines with 1728 elements, each from a place on that is before its first change (T.4, Figure 11). -/
def endings : List Drawn := [
  { columns := 1728, above := [1724], a0 := 1700, changes := [1724], bits := "1 1" },
  { columns := 1728, above := [1724, 1726], a0 := 1700, changes := [1724], bits := "1 000011" },
  { columns := 1728, above := [1722, 1723], a0 := 1722, isBlack := true, changes := [1723, 1726], bits := "1 000010 1" },
  { columns := 1728, above := [1724], a0 := 1723, changes := [1724, 1726], bits := "1 000010 1" },
  { columns := 1728, above := [1722, 1723, 1725], a0 := 1722, isBlack := true, changes := [1723], bits := "1 0000011" },
  { columns := 1728, above := [1725, 1727], a0 := 1723, changes := [], bits := "0001 1" },
  { columns := 1728, above := [1718], a0 := 1720, changes := [1722], bits := "001 0111 0010" },
  { columns := 1728, above := [1719, 1721, 1723], a0 := 1719, isBlack := true, changes := [1721], bits := "1 001 1111 0000110111" }]

/-- Three lines with several modes each (T.4, Figure 12). The third one has its bits there, from one pass mode to another. -/
def withBits : List Drawn := [
  { columns := 12, above := [2, 5, 7, 10, 11], changes := [5, 8, 11], bits := "0000011 000010 1", rest := "1" },
  { columns := 12, above := [4, 11], a0 := 2, changes := [9, 11], bits := "001 1111 11", rest := "1" },
  { columns := 40, above := [1, 3, 5, 7, 10, 12, 20, 24], a0 := 2, changes := [9, 12, 15, 19]
    bits := "0001 010 1 001 1000 011 0001", rest := "1" }]

end Pdf.Fax.Examples
