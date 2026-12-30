import Fonts.Cff.Test

/-!
# Every operator of a charstring, in the kernel

One charstring or more for each operator of Adobe Technical Note #5177, §3 and §4, with the steps that the text gives it.
-/

namespace Fonts.Cff.OperatorTest

open Fonts.FileTest Fonts.Cff.Test

/-- What a charstring leads to, with these global and local subroutines. -/
def runs (charString : List UInt8) (globals locals : List (List UInt8) := []) : Read State := do
  let (globalSubrs, _) ← Index.read false (window (index globals)) 0
  let (localSubrs, _) ← Index.read false (window (index locals)) 0
  let env : Env := { cff2 := false, globalSubrs, localSubrs, scalars := scalars none #[] }
  run env 1000 [] (window charString) 0 { x := 0, y := 0, widthDone := false }

/-- What an operator draws from (0, 0) on, with these numbers before it. -/
def path (numbers : List Int) (operator : List UInt8) : Option (List Step) :=
  (runs ([n 0, 22] ++ numbers.map n ++ operator ++ [14])).toOption.map (·.steps.toList.drop 1)

/-- spec 064 FR2: numbers in their five forms (§3.2). -/
theorem numbers_of_charstrings :
    let start (bytes : List UInt8) := (runs (bytes ++ [22, 14])).toOption.map (·.steps.toList)
    start [32] = some [.moveTo (-107) 0] ∧ start [246] = some [.moveTo 107 0] ∧
    start [247, 0] = some [.moveTo 108 0] ∧ start [250, 255] = some [.moveTo 1131 0] ∧
    start [251, 0] = some [.moveTo (-108) 0] ∧ start [254, 255] = some [.moveTo (-1131) 0] ∧
    start [28, 0x7F, 0xFF] = some [.moveTo 32767 0] ∧ start [28, 0x80, 0] = some [.moveTo (-32768) 0] ∧
    start [255, 0, 1, 0x80, 0] = some [.moveTo (3 / 2) 0] ∧ start [255, 0xFF, 0xFF, 0xC0, 0] = some [.moveTo (-1 / 4) 0] := by
  decide +kernel

/-- spec 064 FR2: the three moves, and the width that can come before the first operator (§4.1, Note 4). -/
theorem moves_and_widths :
    let moved (bytes : List UInt8) := (runs bytes).toOption.map fun s => (s.width?, s.steps.toList)
    moved [n 1, n 2, 21, n 3, 22, n 4, 4, 14] = some (none, [.moveTo 1 2, .moveTo 4 2, .moveTo 4 6]) ∧
    moved [n 9, n 1, n 2, 21, 14] = some (some 9, [.moveTo 1 2]) ∧ moved [n 9, n 1, 22, 14] = some (some 9, [.moveTo 1 0]) ∧
    moved [n 9, n 1, 4, 14] = some (some 9, [.moveTo 0 1]) ∧ moved [n 9, 14] = some (some 9, []) ∧
    moved [n 9, n 1, n 2, 1, n 0, 22, 14] = some (some 9, [.hstem 1 3, .moveTo 0 0]) ∧
    -- only the first one can have it
    moved [n 1, 22, n 9, n 1, 22, 14] = none := by
  decide +kernel

/-- spec 064 FR2: lines, and lines with curves (§4.1). -/
theorem lines_of_charstrings :
    path [1, 2, 3, 4] [5] = some [.lineTo 1 2, .lineTo 4 6] ∧
    path [5, 6, 7] [6] = some [.lineTo 5 0, .lineTo 5 6, .lineTo 12 6] ∧
    path [5, 6, 7] [7] = some [.lineTo 0 5, .lineTo 6 5, .lineTo 6 12] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8] [24] = some [.curveTo 1 2 4 6 9 12, .lineTo 16 20] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8] [25] = some [.lineTo 1 2, .curveTo 4 6 9 12 16 20] ∧
    path [1, 2, 3] [5] = none ∧ path [] [6] = none ∧ path [1, 2, 3, 4, 5, 6] [24] = none := by
  decide +kernel

/-- spec 064 FR2: curves (§4.1). `hhcurveto` and `vvcurveto` can begin with a number across, and the last curve of `hvcurveto` and
`vhcurveto` can have one more. -/
theorem curves_of_charstrings :
    path [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [8] = some [.curveTo 1 2 4 6 9 12, .curveTo 16 20 25 30 36 42] ∧
    path [1, 2, 3, 4] [27] = some [.curveTo 1 0 3 3 7 3] ∧ path [9, 1, 2, 3, 4] [27] = some [.curveTo 1 9 3 12 7 12] ∧
    path [1, 2, 3, 4] [26] = some [.curveTo 0 1 2 4 2 8] ∧ path [9, 1, 2, 3, 4] [26] = some [.curveTo 9 1 11 4 11 8] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8] [27] = some [.curveTo 1 0 3 3 7 3, .curveTo 12 3 18 10 26 10] ∧
    -- only the first curve has the number across
    path [9, 1, 2, 3, 4, 5, 6, 7, 8] [27] = some [.curveTo 1 9 3 12 7 12, .curveTo 12 12 18 19 26 19] ∧
    path [9, 1, 2, 3, 4, 5, 6, 7, 8] [26] = some [.curveTo 9 1 11 4 11 8, .curveTo 11 13 17 20 17 28] ∧
    path [1, 2, 3, 4] [31] = some [.curveTo 1 0 3 3 3 7] ∧ path [1, 2, 3, 4, 5] [31] = some [.curveTo 1 0 3 3 8 7] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8, 9] [31] = some [.curveTo 1 0 3 3 3 7, .curveTo 3 12 9 19 17 28] ∧
    path [1, 2, 3, 4] [30] = some [.curveTo 0 1 2 4 6 4] ∧ path [1, 2, 3, 4, 5] [30] = some [.curveTo 0 1 2 4 6 9] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8, 9] [30] = some [.curveTo 0 1 2 4 6 4, .curveTo 11 4 17 11 26 19] ∧
    path [1, 2, 3, 4, 5, 6, 7] [8] = none ∧ path [1, 2, 3] [27] = none := by
  decide +kernel

/-- spec 064 FR2: the four flexes (§4.1). The last point of `flex1` is at the height where the first curve starts, or right above or
below it, by which way the curves go further. -/
theorem flexes_of_charstrings :
    path [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40] [12, 35] =
      some [.flex 40, .curveTo 1 2 4 6 9 12, .curveTo 16 20 25 30 36 42] ∧
    path [1, 2, 3, 4, 5, 6, 7] [12, 34] = some [.flex 50, .curveTo 1 0 3 3 7 3, .curveTo 12 3 18 0 25 0] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8, 9] [12, 36] = some [.flex 50, .curveTo 1 2 4 6 9 6, .curveTo 15 6 22 14 31 0] ∧
    path [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [12, 37] =
      some [.flex 50, .curveTo 1 2 4 6 9 12, .curveTo 16 20 25 30 0 41] ∧
    path [2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 11] [12, 37] =
      some [.flex 50, .curveTo 2 1 6 4 12 9, .curveTo 20 16 30 25 41 0] := by
  decide +kernel

/-- spec 064 FR2: the operators that compute (§4.4 to §4.6): each leaves the two numbers of an `rmoveto`. -/
theorem arithmetic_of_charstrings :
    let two (bytes : List UInt8) := (runs (bytes ++ [21, 14])).toOption.map (·.steps.toList)
    let is (x y : Rat) : Option (List Step) := some [.moveTo x y]
    two [n 3, n 4, 12, 10, n 10, n 4, 12, 11] = is 7 6 ∧ two [n 3, n 4, 12, 24, n 3, n 4, 12, 12] = is 12 (3 / 4) ∧
    two [n (-3), 12, 9, n 3, 12, 14] = is 3 (-3) ∧ two [n 9, 12, 26, n 2, 12, 26] = is 3 (92681 / 65536) ∧
    two [n 1, n 0, 12, 3, n 2, n 3, 12, 3] = is 0 1 ∧ two [n 0, n 0, 12, 4, n 0, n 5, 12, 4] = is 0 1 ∧
    two [n 0, 12, 5, n 5, 12, 5] = is 1 0 ∧ two [n 3, n 3, 12, 15, n 3, n 4, 12, 15] = is 1 0 ∧
    two [n 1, n 2, n 3, 12, 18] = is 1 2 ∧ two [n 7, n 5, 12, 20, n 8, n 5, 12, 21] = is 8 7 ∧
    two [n 1, n 2, n 3, n 4, 12, 22, n 1, n 2, n 4, n 3, 12, 22] = is 1 2 ∧ two [n 1, n 2, n 3, n 3, 12, 22, n 0] = is 1 0 ∧
    two [n 5, 12, 27] = is 5 5 ∧ two [n 1, n 2, 12, 28] = is 2 1 ∧
    two [n 4, n 5, n 1, 12, 29, 12, 28, 12, 18] = is 4 4 ∧ two [n 4, n 5, n (-1), 12, 29, 12, 18, n 0, 12, 10] = is 4 5 ∧
    two [n 1, n 2, n 3, n 3, n 1, 12, 30, 12, 18] = is 3 1 ∧ two [n 1, n 2, n 3, n 3, n (-1), 12, 30, 12, 18] = is 2 3 := by
  decide +kernel

/-- spec 064 FR2: subroutines (§4.7), whose numbers count from -107 on when there are few. One ends with `return` or with `endchar`,
ten can be inside of each other, and none is outside of one. -/
theorem subroutines_of_charstrings :
    let drawn (charString : List UInt8) (globals locals : List (List UInt8) := []) :=
      (runs charString globals locals).toOption.map (·.steps.toList)
    let line : Option (List Step) := some [.moveTo 1 0, .lineTo 3 0]
    drawn [n 1, 22, n 2, n (-106), 10, 14] [] [[14], [6, 11]] = line ∧ drawn [n 1, 22, n 2, n (-107), 29, 14] [[6, 11]] = line ∧
    drawn [n 1, 22, n 2, n (-107), 10] [[14]] [[6, n (-107), 29]] = line ∧
    -- each subroutine calls the next one, and the last one ends the glyph
    let chain (count : Nat) := (List.range count).map (fun (k : Nat) => [n ((k : Int) - 106), 10, 11]) ++ [[14]]
    drawn [n (-107), 10, 14] [] (chain 9) = some [] ∧
    fault (runs [n (-107), 10, 14] [] (chain 10)) = some (.broken "subroutines are nested too deep") ∧
    fault (runs [n 1, 22, 11]) = some (.broken "return outside of a subroutine") ∧
    fault (runs [n 1, 22, n (-107), 10] [] [[]]) = some (.broken "a charstring without an end") := by
  decide +kernel

/-- spec 064 FR2: what is added to the number of a subroutine follows from how many there are (§4.7). -/
theorem biases_of_subroutines :
    [0, 1239, 1240, 33899, 33900, 65535].map bias = [107, 107, 1131, 1131, 32768, 32768] := by decide +kernel

/-- spec 064 FR2: vertical stems by both of their operators, and counters (§4.3): each operator begins at 0 again, and the parts of
a charstring have an order (§3.1). -/
theorem stems_and_counters :
    let steps (bytes : List UInt8) := runs (bytes ++ [n 0, 22, 14])
    let get (bytes : List UInt8) := (steps bytes).toOption.map (·.steps.toList)
    get [n 1, n 2, n 3, n 4, 3, n 5, n 6, 23, 20, 0x40] =
      some [.vstem 1 3, .vstem 6 10, .vstem 5 11, .cntrmask #[false, true, false], .moveTo 0 0] ∧
    get [n 1, n 2, 18, n 5, n 6, 20, 0xC0, 20, 0x80, 19, 0x40] =
      some [.hstem 1 3, .vstem 5 11, .cntrmask #[true, true], .cntrmask #[true, false], .hintmask #[false, true], .moveTo 0 0] ∧
    fault (steps [n 1, n 2, 1, 19, 0x80, 20, 0x80]) = some (.broken "counters after a mask") ∧
    fault (steps [n 1, n 2, 3, n 1, n 2, 1]) = some (.broken "a stem after what has to follow it") := by
  decide +kernel

/-- spec 064 FR2: `dotsection` does nothing but clear the stack (Appendix C): the numbers before it are neither those of the next operator
nor the width, and four of them make no glyph of two. An operator that is not defined is a fault. -/
theorem other_operators :
    path [] [12, 0] = some [] ∧ path [3, 4] [12, 0, n 5, 6] = some [.lineTo 5 0] ∧
    ((runs [n 9, 12, 0, n 1, 22, 14]).toOption.map fun s => (s.width?, s.steps.toList)) = some (none, [.moveTo 1 0]) ∧
    ((runs [n 0, n 0, n 65, n 66, 12, 0, 14]).toOption.map fun s => (s.accent?.isSome, s.steps.toList)) = some (false, []) ∧
    fault (runs [n 0, 22, 12, 99, 14]) = some (.broken "an operator that is not defined") ∧
    fault (runs [n 0, 22, 2, 14]) = some (.broken "an operator that is not defined") := by
  decide +kernel

/-! ## Glyphs made of two -/

/-- Four glyphs: `.notdef`, `A` with a line, `grave` with another one, and both in one, the second moved by (5, 7). The charset
names them by their SIDs, 34 and 124, and `endchar` by their codes 65 and 193 in the Standard Encoding (Appendix C). -/
def accented : ByteArray :=
  cff [[14], [n 0, 22, n 10, 6, n 20, 7, 14], [n 1, 22, n 2, 6, n 3, 7, 14], [n 5, n 7, n 65, 247, 85, 14]]
    (charset? := some [34, 124, 200])

/-- spec 064 FR2: four numbers before `endchar` stand for an accent, which is moved, and a letter. One glyph has parts and no parts
of parts. -/
theorem accented_glyphs :
    let glyph (data : ByteArray) := (glyphAt data #[] 3).toOption.map fun o =>
      (o.points.toList.map fun p => (p.x, p.y), o.ends.toList)
    glyph accented = some ([(6, 7), (8, 7), (8, 10), (0, 0), (10, 0), (10, 20)], [2, 5]) ∧
    fault (glyphAt (cff [[14], [14], [14], [n 5, n 7, n 65, n 66, 14]] (charset? := some [34, 124, 200])) #[] 3) =
      some (.broken "a part of a glyph that is not in the font") := by
  decide +kernel

/-! ## CFF2 -/

/-- What a charstring of CFF2 draws, where the one region of `vsindex` 0 counts half, and of the two of 1 the first counts all and the
second half. -/
def blended (charString : List UInt8) : Read (List Step) := do
  let scalars (k : Nat) : Read (Array Rat) := match k with
    | 0 => return #[1 / 2]
    | 1 => return #[1, 1 / 2]
    | _ => throw "no regions with this number"
  let env : Env := { cff2 := true, globalSubrs := .empty, localSubrs := .empty, scalars }
  return (← run env 1000 [] (window charString) 0 { x := 0, y := 0, widthDone := true }).steps.toList

/-- spec 064 FR2, FR3: `blend` takes the regions that `vsindex` picks, which comes once and before it. The end of the bytes is the
end of a charstring, and an operator that is not known is left out with its numbers. -/
theorem operators_of_cff2 :
    (blended [n 10, n 4, n 1, 16, 22]).toOption = some [.moveTo 12 0] ∧
    (blended [n 1, 15, n 10, n 4, n 6, n 1, 16, 22]).toOption = some [.moveTo 17 0] ∧
    -- two values, and then the two deltas of each
    (blended [n 1, 15, n 10, n 20, n 1, n 2, n 3, n 4, n 2, 16, 21]).toOption = some [.moveTo 12 25] ∧
    (blended [n 10, n 20, n 4, n 6, n 2, 16, 21]).toOption = some [.moveTo 12 23] ∧
    fault (blended [n 1, 15, n 0, 15]) = some (.broken "vsindex after blend, or a second time") ∧
    fault (blended [n 10, n 4, n 1, 16, n 0, 15]) = some (.broken "vsindex after blend, or a second time") ∧
    fault (blended [n 4, n 1, 16]) = some (.broken "blend without enough numbers") ∧
    (blended [n 1, n 2, n 3, 12, 10, n 5, 22, n 9, 14, n 6, 6]).toOption = some [.moveTo 5 0, .lineTo 11 0] := by
  decide +kernel

/-- The scalars of the regions by the algorithm for them alone, without the exception for the default. -/
def unguardedScalars (variations? : Option ItemVariations) (instance_ : Array Int) (vsindex _ : Nat) : Read (Array Rat) := do
  let some v := variations? | throw "a blend without variations"
  (← (← v.regionsOf vsindex).toArray).mapM fun k => return regionScalar (← v.region k).toList instance_.toList

/-- spec 064 FR3: `scalars_default` refuses scalars with which a region that has its peak at the default counts there, too (spec 005
FR13). -/
theorem unguardedScalars_is_wrong : ¬ Cff.CountNothingAtDefault unguardedScalars := by
  intro h
  -- a store with that region alone
  let store := (ItemVariations.read (window (words [1, 0, 12, 1, 0, 22, 1, 1, 0, 0, 0x4000, 0, 0, 1, 0])) 1).toOption.getD default
  have one : (unguardedScalars (some store) #[0] 0 0).toOption = some #[1] := by decide +kernel
  cases hs : unguardedScalars (some store) #[0] 0 0 with
  | error e => rw [hs] at one; cases one
  | ok a =>
    rw [hs] at one
    cases one
    exact absurd (h _ _ (by decide) _ _ _ hs 1 (by simp)) (by decide)

/-- spec 064 FR10: what `blend` leaves has a length, too, in a charstring and in a Private DICT, also when nothing uses it. Here 7 and 7
make 14, a number of 3 bits after its first one. -/
theorem lengths_of_blended_numbers :
    let limit := some (Fault.limit "digits of a number")
    let one (_ : Nat) : Read (Array Rat) := return #[1]
    let glyph (most : Nat) := run { cff2 := true, globalSubrs := .empty, localSubrs := .empty, scalars := one, mostBits := most } 100 []
      (window [n 7, n 7, n 1, 16, 12, 99]) 0 { x := 0, y := 0, widthDone := true }
    let dict (most : Nat) := Table.readFont (window [n 7, n 7, n 1, 23, 10]) true [(18, #[5, 0])] one most
    (glyph 3).toOption.isSome ∧ fault (glyph 2) = limit ∧ (dict 3).toOption.isSome ∧ fault (dict 2) = limit ∧
    -- without regions the values are left as they are
    (blendWithin 2 #[] #[14, 7, 2]).toOption = some #[14, 7] ∧ (blendWithin 2 #[] #[14, 7, 1]).toOption = some #[14, 7] ∧
    fault (blendWithin 2 #[] #[14, 7, 3]) = some (.broken "blend without enough numbers") := by
  decide +kernel

/-- spec 064 FR2: the three formats of FDSelect, the last of which is for CFF2 alone. -/
theorem formats_of_fdselect :
    let read (isCff2 : Bool) (bytes : List UInt8) := (List.range 4).map fun g =>
      (FontSelect.read isCff2 (window bytes) 0 4 >>= (·.get g)).toOption
    let two := [some 1, some 1, some 1, some 0]
    (∀ isCff2, read isCff2 [0, 1, 1, 1, 0] = two ∧
      read isCff2 ([3] ++ words [2, 0] ++ [1] ++ words [3] ++ [0] ++ words [4]) = two) ∧
    read true ([4] ++ long 2 ++ long 0 ++ words [1] ++ long 3 ++ words [0] ++ long 4) = two ∧
    let unknown := some (Fault.broken "an unknown format of FDSelect")
    fault (FontSelect.read false (window ([4] ++ long 2 ++ long 0 ++ words [1] ++ long 3 ++ words [0] ++ long 4)) 0 4) = unknown ∧
    fault (FontSelect.read true (window [5]) 0 4) = unknown ∧
    -- no ranges for no glyphs
    fault (FontSelect.read true (window ([3] ++ words [0, 0])) 0 0) = none ∧
    fault (FontSelect.read true (window ([3] ++ words [0, 0])) 0 0 >>= (·.get 0)) =
      some (.broken "an index beyond the end of an array") := by
  decide +kernel

end Fonts.Cff.OperatorTest
