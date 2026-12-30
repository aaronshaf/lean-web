import Unicode.Collation.Search
import Unicode.Collation.WellFormed
import Unicode.Combination
import Unicode.Text

/-!
# Tests of collation

The examples of UTS #10, each step with texts that need it, and laws that wrong functions would break.
-/

namespace Unicode.CollationTest

open Unicode Collation

/-- The default table with its default settings, or with others. -/
def collator (settings : Settings := {}) (db : Database := reference) : Collator := { table := ofDatabase db, settings }

/-- Whether each of some strings compares with the next one in the same way. -/
def inOrder (c : Collator) (order : Ordering) (all : List String) : Bool :=
  (all.zip (all.drop 1)).all fun (a, b) => decide (c.compare (String.codePoints a) (String.codePoints b) = order)

/-! ## The levels (§7.4) -/

/-- spec 061 FR5: figure 3: a letter counts before an accent, and an accent before a capital, wherever in the text they
are. -/
theorem differences_by_level :
    inOrder (collator) .lt ["nil", "Nil", "n\u00EDl", "oil"] = true ∧
    inOrder (collator { strength := 2 }) .eq ["nil", "Nil", "NIL"] = true ∧
    inOrder (collator { strength := 1 }) .eq ["nil", "Nil", "n\u00EDl"] = true ∧
    (sortKey (ofDatabase reference) {} "Nil".codePoints).filter (· < 0x100) = [0, 0x20, 0x20, 0x20, 0, 8, 2, 2] := by
  decide +kernel

/-- spec 061 FR5: accents from the end of a word on, as some dictionaries of French have them (UTS10-D46), and the letters
from its beginning; and since 18.0.0 the parts of a text on both sides of U+FFFE for themselves (§10.1.5). -/
theorem accents_from_the_end :
    inOrder (collator) .lt ["peche", "pech\u00E9", "p\u00E9che", "p\u00E9ch\u00E9"] = true ∧
    inOrder (collator { backwards := [2] }) .lt ["peche", "p\u00E9che", "pech\u00E9", "p\u00E9ch\u00E9"] = true ∧
    inOrder (collator { backwards := [2] }) .lt ["ab", "ba"] = true ∧
    inOrder (collator { backwards := [2] }) .lt ["a\uFFFE\u00E1", "\u00E1\uFFFEa"] = true ∧
    inOrder (collator { backwards := [2] } v17_0_0) .lt ["\u00E1\uFFFEa", "a\uFFFE\u00E1"] = true := by
  decide +kernel

/-! ## Variable weighting (§4) -/

/-- spec 061 FR5: the columns of table 12 for a space, a hyphen-minus and a hyphen. What is blanked has no fourth weight
either. -/
theorem ways_to_weigh_punctuation :
    inOrder (collator { variables := .nonIgnorable }) .lt
      ["ro bin", "ro Bin", "ro-bin", "ro-Bin", "ro\u2010bin", "ro\u2010Bin", "road", "robin", "roBin", "rock"] = true ∧
    inOrder (collator { variables := .blanked, isIdentical := true }) .lt
      ["road", "ro bin", "ro-bin", "robin", "ro\u2010bin", "ro Bin", "ro-Bin", "roBin", "ro\u2010Bin", "rock"] = true ∧
    inOrder (collator { strength := 4 }) .lt
      ["road", "ro bin", "ro-bin", "ro\u2010bin", "robin", "ro Bin", "ro-Bin", "ro\u2010Bin", "roBin", "rock"] = true ∧
    inOrder (collator { variables := .shiftTrimmed, strength := 4 } v17_0_0) .lt
      ["road", "robin", "ro bin", "ro-bin", "ro\u2010bin", "roBin", "ro Bin", "ro-Bin", "ro\u2010Bin", "rock"] = true ∧
    inOrder (collator { variables := .blanked, strength := 4 }) .eq ["ro bin", "robin", "ro-bin"] = true := by
  decide +kernel

/-- spec 061 FR5: table 11: an accent goes with the variable character before it, and counts after a letter. -/
theorem accents_behind_punctuation :
    weightsFrom .shifted false ((ofDatabase reference).elements "-\u0301E\u0301".codePoints) =
      [⟨0, 0, 0, 0x20D⟩, ⟨0, 0, 0, 0⟩, ⟨0x24F8, 0x20, 8, 0xFFFF⟩, ⟨0, 0x24, 2, 0xFFFF⟩] := by
  decide +kernel

/-! ## Finding strings of the table (S2.1) -/

/-- The first weights of a text. -/
def primaries (s : String) (db : Database := reference) : List Nat := ((ofDatabase db).elements s.codePoints).map (·.primary)

/-- spec 061 FR5: a contraction is found with a mark between its characters (S2.1.1 to S2.1.3): U+0439 is an U+0438 with a
breve, and a cedilla is between the two in NFD. A mark of the breve's class before it is in the way, and so is U+034F
(§8.3). -/
theorem contractions_with_marks_between :
    primaries "\u0438\u0327\u0306" = primaries "\u0439\u0327" ∧ (primaries "\u0438\u0327\u0306").head? = (primaries "\u0439").head? ∧
    (primaries "\u0438\u0301\u0306").head? = (primaries "\u0438").head? ∧
    (primaries "\u0438\u034F\u0306").head? = (primaries "\u0438").head? ∧ primaries "\u0438" ≠ primaries "\u0439" := by
  decide +kernel

/-- spec 061 FR5: a mark that is in the way of another one ends no search: S2.1.1 looks at each non-starter. The two cedillas
block each other and not the breve behind them. A note in §3.5 says that the search ends there
(`contractions-behind-blocked-marks`). -/
theorem blocked_marks_end_no_search :
    (primaries "\u0438\u0327\u0327\u0306").head? = (primaries "\u0439").head? := by
  decide +kernel

/-- spec 061 FR5: Thai has some vowels in front of the consonant that they are spoken after, and the table has both together
(§6.1.1). -/
theorem vowels_in_front : inOrder (collator) .lt ["\u0E01\u0E30", "\u0E40\u0E01", "\u0E02\u0E30"] = true := by decide +kernel

/-! ## Derived weights (§10.1.3) -/

/-- spec 061 FR5: a row of table 16 each: Tangut and its components with their supplements, Nushu, Khitan, Jurchen, Seal, both
kinds of Han ideographs, and a code point that is not assigned, also in the ranges of a script. U+18CD6 is new in 18.0.0. The
unified ideographs among the compatibility ones have entries, so only `implicitElements` shows their row. -/
theorem weights_of_table_16 :
    [0x17000, 0x18D00, 0x18800, 0x18D80, 0x1B170, 0x18B00, 0x18E01, 0x3D001, 0x18CD6].map
        (fun c => ((ofDatabase reference).elements [c]).map (·.primary)) =
      [[0xFB00, 0x8000], [0xFB00, 0x9D00], [0xFB01, 0x8000], [0xFB01, 0x8580], [0xFB02, 0x8000], [0xFB03, 0x8000],
        [0xFB04, 0x8001], [0xFB05, 0x8001], [0xFB03, 0x81D6]] ∧
    [0x4E00, 0xFA0E, 0x3400, 0x20000, 0x378, 0x18E01, 0x18CD6].map (fun c => ((ofDatabase v17_0_0).elements [c]).map (·.primary)) =
      [[0xFB40, 0xCE00], [0xFB41, 0xFA0E], [0xFB80, 0xB400], [0xFB84, 0x8000], [0xFBC0, 0x8378], [0xFBC3, 0x8E01], [0xFBC3, 0x8CD6]] ∧
    (implicitElements reference 0xFA0E).map (·.primary) = [0xFB41, 0xFA0E] ∧
    (ofDatabase reference).elements [0x4E00] = [⟨false, 0xFB40, 0x20, 2⟩, ⟨false, 0xCE00, 0, 0⟩] := by
  decide +kernel

/-! ## The text itself as a level (S3.10) -/

/-- spec 061 FR5: with the text as the last level, what no weight tells apart is told apart, but for equivalent texts. -/
theorem texts_with_the_same_weights :
    inOrder (collator) .eq ["a", "a\u200D", "a\u0000"] = true ∧
    inOrder (collator { isIdentical := true }) .lt ["a", "a\u0000", "a\u200D"] = true ∧
    inOrder (collator { isIdentical := true }) .eq ["\u00E9", "e\u0301"] = true := by
  decide +kernel

/-- spec 061 FR5: S3.10 appends the text and says nothing of a separator. Without one an ideograph with a hyphen behind it
would come before the ideograph alone, whose fourth weights are the first ones of the other:
`sort-keys-without-a-separator`. -/
theorem text_without_a_separator :
    let t := ofDatabase reference
    let (short, long) := ("\u4E00".codePoints, "\u4E00-".codePoints)
    let literal (text : List Nat) : List Nat := sortKey t { strength := 4 } text ++ t.db.normalize .nfd text
    inOrder (collator { strength := 4 }) .lt ["\u4E00", "\u4E00-"] = true ∧
    inOrder (collator { strength := 4, isIdentical := true }) .lt ["\u4E00", "\u4E00-"] = true ∧
    compare (literal short) (literal long) = .gt := by
  decide +kernel

/-- spec 061 FR5: since 18.0.0, U+FFFE is before every other character, also at the last level, so that names with it between
their parts are sorted like pairs (§1.6, §10.1.5). In 17.0.0 it has the place of its number there. -/
theorem names_in_two_parts :
    inOrder (collator { isIdentical := true }) .lt ["a\u0000", "a\uFFFEb", "a\uFFFEc", "ab"] = true ∧
    inOrder (collator { strength := 2 }) .lt
      ["el Toro\uFFFEAna", "elt\u00F3ro\uFFFEAna", "el Toro\uFFFEEva", "elt\u00F3ro\uFFFEEva"] = true ∧
    (sortKey (ofDatabase v17_0_0) { isIdentical := true, strength := 1 } [0xFFFE]).getLast? = some 0x10000 := by
  decide +kernel

/-! ## Searching (§11) -/

def codePlaces (all : List Place) : List (Nat × Nat) := all.map fun p => (p.start, p.stop)

/-- spec 061 FR5: a pattern without case and punctuation, as in figure 5: the smallest match and the largest one. -/
theorem minimal_and_maximal :
    let find := matchesOf (collator { strength := 2 }) (fun _ => true) "?!mno!?".codePoints "jkl;!Mno;-pqr".codePoints
    (codePlaces (find .minimal), codePlaces (find .maximal)) = ([(5, 8)], [(3, 10)]) := by
  decide +kernel

/-- spec 061 FR5: the four ends of figure 6, by the first level alone, and the two that are left where no mark may be cut
off. -/
theorem ends_of_a_match :
    let text := "mno\u0327-\u030Ap".codePoints
    let find (isBoundary : Boundary) := allMatches (collator { strength := 1 }) isBoundary "mno".codePoints text
    codePlaces (find fun _ => true) = [(0, 3), (0, 4), (0, 5), (0, 6)] ∧
    codePlaces (find fun offset => (text[offset]?).all fun c => !reference.isCombining c) = [(0, 4), (0, 6)] := by
  decide +kernel

/-- spec 061 FR5: a match begins and ends only where it may (DS2), and the smallest one is the smallest of those, also when it
has a character more on each side. -/
theorem matches_where_they_may_be :
    codePlaces (allMatches (collator { strength := 1 }) (· != 1) "mn".codePoints "-mn".codePoints) = [(0, 3)] ∧
    codePlaces (matchesOf (collator { strength := 1 }) (fun o => o != 1 && o != 3) "mn".codePoints "-mn-".codePoints .minimal) = [(0, 4)] := by
  decide +kernel

/-- spec 061 FR5: the example of DS3: a dot below stands between a letter and its accent, so the letter with the accent is not
in the text as it is written, and in an equivalent one. -/
theorem a_canonical_match :
    let (pattern, text) := ("\u00C9".codePoints, "E\u0323\u0301".codePoints)
    allMatches (collator) (fun _ => true) pattern text = [] ∧
    IsCanonicalMatch (collator) pattern text ⟨0, 3⟩ := by
  refine ⟨by decide +kernel, "E\u0301\u0323".codePoints, ⟨0, 2⟩, by decide +kernel, by decide +kernel⟩

/-- spec 061 FR5: the first match from an offset on, and the last one before (DS6, DS7). -/
theorem searching_both_ways :
    let c := collator { strength := 1 }
    let (pattern, text) := ("a".codePoints, "xAx\u00E1x".codePoints)
    (List.range 5).map (fun i => (nextMatch c (fun _ => true) pattern text .minimal i).map (·.start)) =
      [some 1, some 1, some 3, some 3, none] ∧
    (List.range 5).map (fun i => (previousMatch c (fun _ => true) pattern text .minimal i).map (·.start)) =
      [none, some 1, some 1, some 3, some 3] := by
  decide +kernel

/-! ## What the laws refuse -/

/-- A table of three characters, in which "n" is another "m" by its second weight. -/
def tableWith (second : Nat) : ElementTable where
  db := reference
  find? := fun text => match text with
    | [0x6D] => some [⟨false, 0x1234, 0x20, 2⟩]
    | [0x6E] => some [⟨false, 0x1234, second, 2⟩]
    | [0x300] => some [⟨false, 0, 0x30, 2⟩]
    | _ => none
  longest := 1
  implicit := implicitElements reference

/-- spec 061 FR5, spec 005 FR13: the example of §7.5: with a second weight above that of the accent, which WF2 does not allow,
the second letter counts before the accent of the first one. -/
theorem ill_formed_tables_sort_wrongly :
    inOrder { table := tableWith 0x21 } .lt ["mm", "mn", "m\u0300m"] = true ∧
    inOrder { table := tableWith 0x40 } .lt ["mm", "m\u0300m", "mn"] = true ∧ ¬(tableWith 0x40).IsWellFormed := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h.secondaries ⟨false, 0, 0x30, 2⟩ ⟨false, 0x1234, 0x40, 2⟩ ⟨[0x300], _, rfl, List.mem_cons_self⟩
    ⟨[0x6E], _, rfl, List.mem_cons_self⟩ rfl (by decide) (by decide)
  exact absurd this (by decide)

end Unicode.CollationTest
