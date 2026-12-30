import Unicode.Collation.Terms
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

/-- spec 061 FR5: the rows of table 2: an accent and a capital count less than a letter behind them. A word in quotation marks comes before the word alone with the
shifted option, and behind it with the one that 18.0.0 does not have any more, which is what the last two rows show (`uts10-slips`). -/
theorem words_in_quotation_marks :
    let trimmed := collator { strength := 4, variables := .shiftTrimmed, isIdentical := true } v17_0_0
    inOrder (collator) .lt ["mole", "moles", "mule"] = true ∧ inOrder (collator) .lt ["mole", "m\u00F4le", "moles"] = true ∧
    inOrder (collator) .lt ["mole", "Mole", "m\u00F4le"] = true ∧ inOrder (collator { strength := 4 }) .lt ["\u201Cmole\u201D", "mole", "Mole"] = true ∧
    inOrder trimmed .lt ["mole", "\u201Cmole\u201D", "Mole"] = true ∧ inOrder trimmed .lt ["mole", "mo\u200Dle", "\u201Cmole\u201D"] = true := by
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

/-- spec 061 FR5: a code point that is not assigned has the weights of its kind, also inside a block of Han ideographs. -/
theorem not_assigned_in_a_block_of_ideographs :
    reference.block 0x2CEAE = reference.block 0x2CEAD ∧ reference.generalCategory 0x2CEAE = .Cn ∧
    [0x2CEAD, 0x2CEAE].map (fun c => ((ofDatabase reference).elements [c]).map (·.primary)) = [[0xFB85, 0xCEAD], [0xFBC5, 0xCEAE]] := by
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

/-- spec 061 FR5: a pattern without case and punctuation, as in figure 5, by its five rows: the smallest match, the medial one, which has the mark in front of the
letters that the pattern has there, too, and not the one behind them, and the largest one. -/
theorem minimal_medial_and_maximal :
    let find := matchesOf (collator { strength := 2 }) (fun _ _ => true) "?!mno!?".codePoints "jkl;!Mno;-pqr".codePoints
    (codePlaces (find .minimal), codePlaces (find .medial), codePlaces (find .maximal)) = ([(5, 8)], [(4, 8)], [(3, 10)]) := by
  decide +kernel

/-- spec 061 FR5: a medial match has on each side as much of the pattern as the text has there, next to the letters (UTS10-DS4a): two marks or one, and nothing
where another one stands between. Marks in another order are the same when they are canonically equivalent. -/
theorem sides_of_a_medial_match :
    let find (pattern text : String) :=
      codePlaces (matchesOf (collator { strength := 1 }) (fun _ _ => true) pattern.codePoints text.codePoints .medial)
    [find "?!m!?" "?!m!?", find "?!m!?" "!!m!!", find "?!m!?" "?-m-?", find "?!m!?" ";?!M!?;", find "m" "!m!"] =
      [[(0, 5)], [(1, 4)], [(2, 3)], [(1, 6)], [(1, 2)]] ∧
    [find "m\u0301\u0323" "m\u0323\u0301", find "m\u0301\u0323" "m\u0323", find "?!" "a?!"] =
      [[(0, 3)], [(0, 1)], [(0, 0), (1, 1), (2, 2), (1, 3)]] := by
  decide +kernel

/-- A condition for the ends of a match: that no mark is cut off from what it stands on. -/
def withMarks : Boundary := fun text offset => (text[offset]?).all fun c => !reference.isCombining c

/-- spec 061 FR5: with a condition the offsets of a medial match, too, are only those that meet it. Without 1 and 4 the match has two marks on each side, without 0
one in front. Without 0 and 5 it is the smallest one, for then nothing of the pattern can be left out, whose end is 5. -/
theorem medial_matches_where_they_may_be :
    let find (isBoundary : Boundary) :=
      codePlaces (matchesOf (collator { strength := 1 }) isBoundary "?!m!?".codePoints "?!m!?".codePoints .medial)
    [find fun _ offset => offset != 1 && offset != 4, find fun _ offset => offset != 0, find fun _ offset => offset != 0 && offset != 5] =
      [[(0, 5)], [(1, 5)], [(2, 3)]] := by
  decide +kernel

/-- spec 061 FR5: the part of the pattern that counts has to meet the condition, too (UTS10-DS4a, its second step): a pattern whose last letter has a mark is not cut in
front of the mark, so what stands behind it belongs to a medial match. Each pattern is found in itself, all of it. -/
theorem no_mark_is_cut_off_in_the_pattern :
    ["m\u0302!", "!m\u0302!", "m\u0302 n\u0301?"].map (fun s =>
      codePlaces (matchesOf (collator { strength := 1 }) withMarks s.codePoints s.codePoints .medial)) = [[(0, 3)], [(0, 4)], [(0, 6)]] := by
  decide +kernel

/-- spec 061 FR5: the four ends of figure 6, by the first level alone, and the two that are left where no mark may be cut
off. -/
theorem ends_of_a_match :
    let text := "mno\u0327-\u030Ap".codePoints
    let find (isBoundary : Boundary) := allMatches (collator { strength := 1 }) isBoundary "mno".codePoints text
    codePlaces (find fun _ _ => true) = [(0, 3), (0, 4), (0, 5), (0, 6)] ∧
    codePlaces (find withMarks) = [(0, 4), (0, 6)] := by
  decide +kernel

/-- spec 061 FR5: a match begins and ends only where it may (DS2), and the smallest one is the smallest of those, also when it
has a character more on each side. -/
theorem matches_where_they_may_be :
    codePlaces (allMatches (collator { strength := 1 }) (fun _ o => o != 1) "mn".codePoints "-mn".codePoints) = [(0, 3)] ∧
    codePlaces (matchesOf (collator { strength := 1 }) (fun _ o => o != 1 && o != 3) "mn".codePoints "-mn-".codePoints .minimal) = [(0, 4)] := by
  decide +kernel

/-- spec 061 FR5: the example of DS3: a dot below stands between a letter and its accent, so the letter with the accent is not
in the text as it is written, and in an equivalent one. -/
theorem a_canonical_match :
    let (pattern, text) := ("\u00C9".codePoints, "E\u0323\u0301".codePoints)
    allMatches (collator) (fun _ _ => true) pattern text = [] ∧
    IsCanonicalMatch (collator) (fun _ _ => true) pattern text ⟨0, 3⟩ := by
  refine ⟨by decide +kernel, "E\u0301\u0323".codePoints, ⟨0, 2⟩, by decide +kernel, by decide +kernel⟩

/-- spec 061 FR5: the first match from an offset on, and the last one before (DS6, DS7). -/
theorem searching_both_ways :
    let c := collator { strength := 1 }
    let (pattern, text) := ("a".codePoints, "xAx\u00E1x".codePoints)
    (List.range 5).map (fun i => (nextMatch c (fun _ _ => true) pattern text .minimal i).map (·.start)) =
      [some 1, some 1, some 3, some 3, none] ∧
    (List.range 5).map (fun i => (previousMatch c (fun _ _ => true) pattern text .minimal i).map (·.start)) =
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

/-- spec 061 FR5, spec 005 FR13: the other example of §7.5: letters without a second weight, against WF1. Then the place of an accent is not known any more,
and the capital counts before it. -/
theorem lost_places_of_accents :
    let t := ofDatabase reference
    let bare := t.tailored ([(0x6D, 2), (0x4D, 8), (0x6E, 2)].map fun (c, third) => ([c], some [⟨false, 0x1000 + c % 32, 0, third⟩]))
    inOrder { table := t } .lt ["Mn\u0301", "m\u0301n"] = true ∧ inOrder { table := bare } .gt ["Mn\u0301", "m\u0301n"] = true := by
  decide +kernel

/-! ## The default table (§6) -/

/-- spec 061 FR5: the array of elements and the sort key of one text, as in figures 1 and 2: every weight of a level, and then a 0. -/
theorem an_array_and_its_key :
    (ofDatabase reference).elements "n\u00EDl".codePoints =
      [⟨false, 0x2627, 0x20, 2⟩, ⟨false, 0x258E, 0x20, 2⟩, ⟨false, 0, 0x24, 2⟩, ⟨false, 0x25DB, 0x20, 2⟩] ∧
    sortKey (ofDatabase reference) {} "n\u00EDl".codePoints = [0x2627, 0x258E, 0x25DB, 0, 0x20, 0x20, 0x24, 0x20, 0, 2, 2, 2, 2] := by
  decide +kernel

/-- spec 061 FR5: the rows of table 13, with a character or two of each: what counts for nothing, a mark, U+FFFE, a space, punctuation, a symbol that is
variable and one that is not, money, a number, letters, an ideograph, a code point that is not assigned, and the two with the highest weights. An accent of
Hebrew counts for nothing, like the tatweel of Arabic, and a point does not (`uts10-slips`). -/
theorem groups_in_order :
    inOrder (collator { variables := .nonIgnorable }) .lt
      ["\u200D", "\u0301", "\uFFFE", " ", ";", "\u2603", "\u02D0", "$", "7", "m", "\u03BC", "\u043C", "\u4E00", "\u0378", "\uFFFD", "\uFFFF"] = true ∧
    ["\u0640", "\u0591", "\u05B0"].map (fun s => ((ofDatabase reference).elements (String.codePoints s)).map (·.secondary)) = [[0], [0], [0x52]] := by
  decide +kernel

/-- spec 061 FR5: the weights that are reserved (§10.1.5): the lowest one for U+FFFE and the highest ones for U+FFFD and U+FFFF, none of which is variable. The
variable ones begin right behind the lowest. -/
theorem reserved_weights :
    [0xFFFE, 0xFFFD, 0xFFFF, 9].map (fun c => (ofDatabase reference).elements [c]) =
      [[⟨false, 0x200, 0x20, 2⟩], [⟨false, 0xFFFD, 0x20, 2⟩], [⟨false, 0xFFFF, 0x20, 2⟩], [⟨true, 0x201, 0x20, 2⟩]] ∧
    inOrder (collator) .lt ["mn", "mnop", "mn\u4E00", "mn\uFFFF", "mo"] = true := by
  decide +kernel

/-- spec 061 FR5: the least second weight that is not 0 (UTS10-D26). `isRight` says that every letter has it, and every mark a greater one (§6.6). -/
theorem least_second_weight {db : Database} (h : db ∈ editions) : (ofDatabase db).IsMinimumAt (·.secondary) 0x20 := by
  have hm : ∀ db ∈ editions, ((db.collationEntry? [0x6D]).getD []).any (·.secondary == 0x20) = true := by decide +kernel
  obtain ⟨e, he, hs⟩ := List.any_eq_true.1 (hm db h)
  refine ⟨⟨e, ?_, beq_iff_eq.1 hs⟩, by decide, fun e he hn => ?_⟩
  · cases hf : db.collationEntry? [0x6D] with
    | none => rw [hf] at he; exact absurd he List.not_mem_nil
    | some elements => rw [hf] at he; exact ⟨[0x6D], elements, hf, he⟩
  · have hr := isRight_of_lists h he
    obtain ⟨isVariable, primary, secondary, tertiary⟩ := e
    unfold isRight at hr
    split at hr <;> simp_all [Nat.blt_eq, Nat.beq_eq] <;> omega

/-- spec 061 FR5: the letters of the alphabet differ in the first weight, and have the least second and third ones; a capital, a wide letter, a wide capital and one in a
circle have the first two weights of theirs, and a greater third one (§6.6). -/
theorem variants_by_level :
    let element (c : Nat) := ((ofDatabase reference).elements [c]).head?.getD ⟨false, 0, 0, 0⟩
    let letters := (List.range 26).map (0x61 + ·)
    ((letters.zip (letters.drop 1)).all fun (a, b) => decide ((element a).primary < (element b).primary)) = true ∧
    (letters.all fun c => (element c).secondary == 0x20 && (element c).tertiary == 2) = true ∧
    ((List.range 26).all fun i => [0x41, 0xFF41, 0xFF21, 0x24D0].all fun start =>
      let (small, other) := (element (0x61 + i), element (start + i))
      other.primary == small.primary && other.secondary == small.secondary && decide (small.tertiary < other.tertiary)) = true := by
  decide +kernel

/-- spec 061 FR5: a weight that does not fit into one element goes on in a second one (§9.2): a radical has those of its ideograph, with a third weight of its own. -/
theorem weights_in_two_elements :
    (ofDatabase reference).elements [0x2F08] = [⟨false, 0xFB40, 0x20, 4⟩, ⟨false, 0xCEBA, 0, 0⟩] ∧
    (ofDatabase reference).elements [0x4EBA] = [⟨false, 0xFB40, 0x20, 2⟩, ⟨false, 0xCEBA, 0, 0⟩] := by
  decide +kernel

/-- spec 061 FR5: a table says which version it is of (UTS10-C4). In each version it stays the same, and between two of them a character can change its weights: one of Jurchen is
no character in the earlier one, and an accent keeps its own (§6.8). -/
theorem versions_of_the_table :
    let (earlier, later) := (ofDatabase v17_0_0, ofDatabase v18_0_0)
    earlier.db.version ≠ later.db.version ∧ earlier.elements [0x18E00] ≠ later.elements [0x18E00] ∧ earlier.elements [0x301] = later.elements [0x301] := by
  decide +kernel

/-- spec 061 FR5: of the letters of Cyrillic only two have a contraction, a small one and its capital, since the tables have none for the other accents any more. -/
theorem contractions_of_cyrillic : ∀ db ∈ editions,
    ((db.contractions.toList.map (·.1)).filter fun text => text.any fun c => db.script c == .Cyrillic) = [[0x418, 0x306], [0x438, 0x306]] := by
  decide +kernel

/-- What is checked of the numbers of a table: no first weight is one of those that are there for tailorings (§10.1.4), but for the second element of derived
weights, and the third ones are those of table 17. -/
def isOfTheTables (number : Nat) : Bool :=
  Database.withNumber (Nat.mod (Nat.div number 2) 0x10000) fun primary => Database.withNumber (Nat.mod (Nat.div number 0x20000) 0x200) fun secondary =>
    Database.withNumber (Nat.mod (Nat.div number 0x4000000) 0x20) fun tertiary =>
      (Nat.blt primary 0xFC00 || Nat.ble 0xFFFD primary || Nat.beq secondary 0) && !Nat.beq tertiary 1 && !Nat.beq tertiary 7 && !Nat.beq tertiary 0x1F

set_option maxRecDepth 4000 in
/-- spec 061 FR5: every element of the default tables, whatever string has it, has weights of the two tables of the text. -/
theorem no_other_weights : ∀ db ∈ editions,
    (db.collationTable.check (fun _ number => Nat.ble 0x80000000 number || isOfTheTables number) &&
      db.collationPoolTable.check (fun _ number => isOfTheTables number)) = true :=
  Database.of_editions (by decide +kernel) (by decide +kernel)

/-- The same of the contractions, whose numbers are in a list of their own. -/
theorem no_other_weights_of_contractions : ∀ db ∈ editions,
    (db.contractions.toList.all fun (_, number) => Nat.ble 0x80000000 number || isOfTheTables number) = true := by decide +kernel

/-- spec 061 FR5: the least third weight that is not 0 is 2 (UTS10-D26). `variants_by_level` says that a small letter without a mark has it (§6.6). -/
theorem least_third_weight {db : Database} (h : db ∈ editions) : (ofDatabase db).IsMinimumAt (·.tertiary) 2 := by
  have hm : ∀ db ∈ editions, ((db.collationEntry? [0x6D]).getD []).any (·.tertiary == 2) = true := by decide +kernel
  obtain ⟨e, he, hs⟩ := List.any_eq_true.1 (hm db h)
  refine ⟨⟨e, ?_, beq_iff_eq.1 hs⟩, by decide, fun e he hn => ?_⟩
  · cases hf : db.collationEntry? [0x6D] with
    | none => rw [hf] at he; exact absurd he List.not_mem_nil
    | some elements => rw [hf] at he; exact ⟨[0x6D], elements, hf, he⟩
  · have hc := no_other_weights db h
    rw [Bool.and_eq_true] at hc
    have h1 : e.tertiary ≠ 1 := of_tables h (p := fun e => e.tertiary ≠ 1) (q := isOfTheTables) (fun number hq h1 => by
      simp only [isOfTheTables, Database.withNumber_eq, Bool.and_eq_true, Bool.not_eq_true'] at hq
      exact absurd hq.1.1.2 (by rw [show Nat.mod (Nat.div number 0x4000000) 0x20 = 1 from h1]; decide)) (by decide) hc.1 hc.2
      (no_other_weights_of_contractions db h) he
    simp only at hn ⊢
    omega

/-- spec 061 FR5: table 17, a character for each row but the two that no character has. The last row but one is for a unit whose second letter is a
capital, and U+0365 has the weight of its kind among the marks. -/
theorem tertiary_weights_of_table_17 :
    [0x6D, 0xFF4D, 0x2179, 0x1D52A, 0x24DC, 0x4D, 0xFF2D, 0x2169, 0x1D510, 0x24C2, 0x3045, 0x3046, 0x30A5, 0xFF69, 0x30A6, 0xFF73, 0x32D2, 0x207D, 0x208D,
        0xFE37, 0xFEB3, 0xFEB4, 0xFEB2, 0xFEB1, 0x2011, 0x339E, 0x33BE, 0xBC, 0x366].map
        (fun c => ((ofDatabase reference).elements [c]).map (·.tertiary) |>.getLast?.getD 0) =
      [2, 3, 4, 5, 6, 8, 9, 0xA, 0xB, 0xC, 0xD, 0xE, 0xF, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E, 4] := by
  decide +kernel

/-- spec 061 FR5: what stands in another group than its kind (§6.4): a digit in parentheses by the parenthesis, an hour by its number, an ideograph in a
circle by the ideograph, a mark of repetition among the symbols, and money by its letters. A Roman numeral that is no decimal number is behind the digits, and
not among the symbols as the text has it (`uts10-slips`). -/
theorem exceptional_groups :
    let first (c : Nat) := (primaries (String.ofList [Char.ofNat c])).head?.getD 0
    first 0x2475 = first 0x28 ∧ first 0x3359 = first 0x31 ∧ first 0x3281 = first 0x4E8C ∧ first 0x3032 < first 0x30 ∧ first 0xFDFC = first 0x631 ∧
    first 0x39 < first 0x2181 ∧ first 0x2181 < first 0x61 := by
  decide +kernel

/-- spec 061 FR5: the symbols in table 12: they count before the letter behind them only where nothing is ignored. -/
theorem symbols_by_setting :
    inOrder (collator { variables := .nonIgnorable }) .lt ["\u2602m", "\u2602n", "\u2603m", "\u2603n"] = true ∧
    inOrder (collator { strength := 4 }) .lt ["\u2602m", "\u2603m", "\u2602n", "\u2603n"] = true ∧
    inOrder (collator { variables := .blanked, isIdentical := true }) .lt ["\u2602m", "\u2603m", "\u2602n", "\u2603n"] = true := by
  decide +kernel

/-- spec 061 FR5: the rows of table 11 that `accents_behind_punctuation` lacks: a character that counts for nothing, a variable one, an accent alone, a letter. -/
theorem fourth_weights :
    weightsFrom .shifted false ((ofDatabase reference).elements "\u0000".codePoints) = [⟨0, 0, 0, 0⟩] ∧
    (weightsFrom .shifted false ((ofDatabase reference).elements " ".codePoints)).map (·.quaternary) = [0x209] ∧
    weightsFrom .shifted false ((ofDatabase reference).elements "\u0301".codePoints) = [⟨0, 0x24, 2, 0xFFFF⟩] ∧
    (weightsFrom .shifted false ((ofDatabase reference).elements "M".codePoints)).map (·.quaternary) = [0xFFFF] := by
  decide +kernel

/-! ## Tailored tables (§8) -/

/-- The default table with "mn" as a letter between "m" and "n", and "mno" as one behind "o" when that is wanted. -/
def withLetters (more : List (List Nat × Option (List CollationElement)) := []) : ElementTable :=
  let t := ofDatabase reference
  let above (c : Nat) := t.elements [c] |>.map fun e => { e with primary := e.primary + 1 }
  t.tailored (("mn".codePoints, some (above 0x6D)) :: more)

/-- spec 061 FR5: the rows of table 4: two characters that are one letter for a language, one that is two letters by the default table, and a mark that is one
vowel or another by what is before it. -/
theorem contractions_and_expansions :
    let t := ofDatabase reference
    let long := t.tailored [("\u307E\u30FC".codePoints, some (t.elements "\u307E\u3042".codePoints)),
      ("\u307F\u30FC".codePoints, some (t.elements "\u307F\u3044".codePoints))]
    inOrder { table := withLetters } .lt ["m", "mz", "mn", "n"] = true ∧ inOrder (collator) .lt ["m", "mn", "mz", "n"] = true ∧
    inOrder (collator) .lt ["mae", "m\u00E6", "maf"] = true ∧ (primaries "\u00E6").filter (· != 0) = primaries "ae" ∧
    inOrder { table := long, settings := { strength := 1 } } .eq ["\u307E\u30FC", "\u307E\u3042"] = true ∧
    inOrder { table := long, settings := { strength := 1 } } .eq ["\u307F\u30FC", "\u307F\u3044"] = true := by
  decide +kernel

/-- spec 061 FR5: the last row of table 4: a mark of length counts as the vowel before it and differs from it at the third level only. So it stands before an "a"
behind "ma", and behind one after "mi", where it is an "i". -/
theorem marks_of_length :
    let t := ofDatabase reference
    let long (syllable vowel : Nat) := ([syllable, 0x30FC], some (t.elements [syllable] ++ (t.elements [vowel]).map fun e => { e with tertiary := 2 }))
    let own (settings : Settings) : Collator := { table := t.tailored [long 0x30DE 0x30A2, long 0x30DF 0x30A4], settings }
    inOrder (own {}) .lt ["\u30DE\u30FC", "\u30DE\u30A2"] = true ∧ inOrder (own {}) .gt ["\u30DF\u30FC", "\u30DF\u30A2"] = true ∧
    inOrder (own { strength := 2 }) .eq ["\u30DE\u30FC", "\u30DE\u30A2"] = true ∧
    inOrder (own { strength := 2 }) .eq ["\u30DF\u30FC", "\u30DF\u30A4"] = true := by
  decide +kernel

/-- spec 061 FR5: the first part of S2.1 finds "mno" when "mn" is no string of the table. The second part, which passes over a mark, only finds what it can
reach by one mark at a time (§7.2, WF5). -/
theorem matches_without_a_prefix :
    let own := ⟨false, 0x3000, 0x20, 2⟩
    let find (strings : List (List Nat)) (text : List Nat) :=
      ((((ofDatabase reference).tailored (strings.map fun s => (s, some [own]))).elements text).map (·.primary)).contains 0x3000
    find ["mno".codePoints] "mno".codePoints = true ∧
    find [[0x6D, 0x306, 0x301]] [0x6D, 0x306, 0x301] = true ∧ find [[0x6D, 0x306, 0x301]] [0x6D, 0x323, 0x306, 0x301] = false ∧
    find [[0x6D, 0x306], [0x6D, 0x306, 0x301]] [0x6D, 0x323, 0x306, 0x301] = true := by
  decide +kernel

/-- spec 061 FR5: a contraction can be taken away again (§8). -/
theorem removed_contractions :
    let t := (ofDatabase reference).tailored [([0x438, 0x306], none)]
    (t.elements [0x439]).map (·.primary) = (primaries "\u0438") ++ [0] := by
  decide +kernel

/-- spec 061 FR5: U+034F keeps two marks in the order that they are written in, so the texts have two keys (§8.3), and U+00AD is in the way of a contraction as
it is. -/
theorem marks_kept_in_order :
    inOrder (collator) .lt ["m\u0301\u034F\u0323", "m\u0301\u0323"] = true ∧ inOrder (collator) .eq ["m\u0323\u0301", "m\u0301\u0323"] = true ∧
    (primaries "\u0438\u00AD\u0306").head? = (primaries "\u0438").head? := by
  decide +kernel

/-! ## Clusters, folding and marks (§9.9, §11) -/

/-- spec 061 FR5: the clusters of a text: a contraction is one, also with a mark between its parts, and what has no first weight goes with the one before it,
or is one at the beginning. A letter that stands for two is one. -/
theorem clusters_of_a_text :
    (withLetters).clusters "\u0301omn\u200D\u00E6m".codePoints = [[0x301], [0x6F], [0x6D, 0x6E, 0x200D], [0xE6], [0x6D]] ∧
    (ofDatabase reference).clusters "m\u0438\u0327\u0306n".codePoints = [[0x6D], [0x438, 0x327, 0x306], [0x6E]] := by
  decide +kernel

/-- spec 061 FR5: a letter that stands for an accent and a letter behind it begins a cluster, though its first element has no first weight. The accents behind the
others go with these. -/
theorem clusters_with_the_accent_first :
    let t := ofDatabase reference
    let own := withLetters [([0xE6], some (t.elements [0x301] ++ t.elements [0x6D]))]
    own.clusters "\u0301op\u0301mn\u0301\u00E6".codePoints = [[0x301], [0x6F], [0x70, 0x301], [0x6D, 0x6E, 0x301], [0xE6]] ∧
    (own.elements [0xE6]).map (·.primary) = 0 :: primaries "m" := by
  decide +kernel

/-- spec 061 FR5: where the weights are not what folding by case and compatibility gives (§11): a sharp s and a long one differ from what they are folded to at
the second level, U+0345 is a mark there and no letter, and an accent alone is no space with an accent. The two others that the text has differ at the first
level already, by the data of both versions (`uts10-slips`). -/
theorem exceptions_from_folding :
    let differsAtTwo (a b : String) := inOrder (collator { strength := 1 }) .eq [a, b] && !inOrder (collator { strength := 2 }) .eq [a, b]
    differsAtTwo "\u00DF" "ss" = true ∧ differsAtTwo "\u017F" "s" = true ∧ differsAtTwo "\u017Fm" "sm" = true ∧
    primaries "\u0345" = [0] ∧ primaries "\u03B9" ≠ [0] ∧ primaries "\u00B4" ≠ primaries " \u0301" ∧
    [v17_0_0, v18_0_0].all (fun db => !inOrder (collator { strength := 1 } db) .eq ["\u1D4C", "\u025C"] &&
      !inOrder (collator { strength := 1 } db) .eq ["\u2D6F", "\u2D61"]) = true := by
  decide +kernel

/-- UTS #10 §9.4: a mapping that gives weights without a byte that is 0. -/
def withoutZeros (weight : Nat) : Nat := 0x101 + weight / 255 * 256 + weight % 255

/-- spec 061 FR5: it keeps the order, and gives two such bytes for each weight below FE01, but more than two bytes from there on (`uts10-slips`). -/
theorem no_zero_bytes (weight : Nat) :
    (weight < 0xFE01 → withoutZeros weight < 0x10000 ∧ withoutZeros weight % 256 ≠ 0 ∧ withoutZeros weight / 256 ≠ 0) ∧
    (0xFE01 ≤ weight → 0x10000 ≤ withoutZeros weight) ∧ withoutZeros 0xFE01 = 0x10001 ∧ ∀ more, weight < more → withoutZeros weight < withoutZeros more := by
  have h (n : Nat) : n % 255 < 255 := Nat.mod_lt _ (by decide)
  refine ⟨fun hw => ?_, fun hw => ?_, rfl, fun more hm => ?_⟩ <;> unfold withoutZeros
  · have := h weight; omega
  · have := h weight; omega
  · have := h weight; have := h more; omega

/-- spec 061 FR5: a search in which what is not marked in the pattern matches everything, and what is marked only itself (§11.2), by three levels and by two. -/
theorem asymmetric_matches :
    let find (strength : Nat) (pattern : String) :=
      ["cote", "Cote", "COTE", "cot\u00E9", "cot\u00E8", "Cot\u00E9", "COT\u00C9"].map
        fun s => isAsymmetricMatch (collator { strength }) pattern.codePoints s.codePoints
    find 3 "cote" = [true, true, true, true, true, true, true] ∧ find 3 "Cote" = [false, true, true, false, false, true, true] ∧
    find 3 "cot\u00E9" = [false, false, false, true, false, true, true] ∧ find 3 "Cot\u00E9" = [false, false, false, false, false, true, true] ∧
    find 2 "Cote" = [true, true, true, true, true, true, true] ∧ find 2 "Cot\u00E9" = [false, false, false, true, false, true, true] ∧
    isAsymmetricMatch (collator { strength := 2 }) "\u304B\u304D".codePoints "\u30AC\u30AE".codePoints = true ∧
    isAsymmetricMatch (collator { strength := 2 }) "\u304C\u304E".codePoints "\u30AB\u30AD".codePoints = false := by
  decide +kernel

/-- spec 061 FR5: the same for the marks of kana by three levels: one without a mark finds the others, and one with it only itself. -/
theorem asymmetric_matches_of_kana :
    let find (pattern : String) :=
      ["\u304B\u304D", "\u304C\u304D", "\u304B\u304E", "\u304C\u304E"].map fun s => isAsymmetricMatch (collator) pattern.codePoints s.codePoints
    find "\u304B\u304D" = [true, true, true, true] ∧ find "\u304C\u304E" = [false, false, false, true] := by
  decide +kernel

/-- spec 061 FR5: a surrogate without its other half has weights like a code point that is not assigned (§10.1.1), and is not ignored. -/
theorem surrogates_have_weights :
    ((ofDatabase reference).elements [0xD800]).map (·.primary) = [0xFBC1, 0xD800] ∧ ((ofDatabase reference).elements [0xDFFF]).map (·.primary) = [0xFBC1, 0xDFFF] := by
  decide +kernel

end Unicode.CollationTest
