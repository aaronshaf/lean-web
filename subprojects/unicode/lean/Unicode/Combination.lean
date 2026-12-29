import Unicode.Normalization.Forms

/-!
# Characters that combine, and variation sequences (chapter 3, §3.6; §3.12.1 for Korean syllables)

The kinds of characters that the standard defines by General_Category and other properties, and the sequences that they make in a
text. Two of the principles for combining marks are normative, P1 (`baseOf?`) and P5 (`areEquivalent_exchange`). The others, P2 to
P4 and P6 to P9, are guidelines for whoever draws marks, as D106 is a word for how they are drawn. Grapheme clusters (D60, D61,
D61b) are in the segmentation of texts.
-/

namespace Unicode.Database

variable (db : Database)

/-! ## Kinds of characters (§3.6.1) -/

/-- D50, a graphic character: "A character with the General Category of Letter (L), Combining Mark (M), Number (N), Punctuation
(P), Symbol (S), or Space Separator (Zs)." Whether private-use characters are is "determined by the implementation":
`isPrivateGraphic`. "However, the default interpretation of private-use characters should be as base characters" (D51). -/
def isGraphic (c : Nat) (isPrivateGraphic : Bool := true) : Bool := match db.generalCategory c with
  | .Lu | .Ll | .Lt | .Lm | .Lo | .Mn | .Mc | .Me | .Nd | .Nl | .No | .Pc | .Pd | .Ps | .Pe | .Pi | .Pf | .Po | .Sm | .Sc | .Sk | .So
  | .Zs => true
  | .Co => isPrivateGraphic
  | _ => false

/-- D52, a combining character: "A character with the General Category of Combining Mark (M)." -/
def isCombining (c : Nat) : Bool := match db.generalCategory c with
  | .Mn | .Mc | .Me => true
  | _ => false

/-- D51, a base character: "Any graphic character except for those with the General Category of Combining Mark (M)." -/
def isBase (c : Nat) (isPrivateGraphic : Bool := true) : Bool := db.isGraphic c isPrivateGraphic && !db.isCombining c

/-- D54, an enclosing mark: "A nonspacing mark with the General Category of Enclosing Mark (Me)." -/
def isEnclosing (c : Nat) : Bool := db.generalCategory c = .Me

/-- D53, a nonspacing mark: "A combining character with the General Category of Nonspacing Mark (Mn) or Enclosing Mark (Me)." -/
def isNonspacing (c : Nat) : Bool := db.generalCategory c = .Mn || db.isEnclosing c

/-- D55, a spacing mark: "A combining character that is not a nonspacing mark." -/
def isSpacing (c : Nat) : Bool := db.isCombining c && !db.isNonspacing c

/-! ## Jamo and Korean syllable blocks (§3.12.1) -/

/-- D122, a leading consonant, "[a]bbreviated as L". -/
def isLeadingJamo (c : Nat) : Bool := db.hangulSyllableType c = .Leading_Jamo

/-- D125, a vowel, "[a]bbreviated as V". -/
def isVowelJamo (c : Nat) : Bool := db.hangulSyllableType c = .Vowel_Jamo

/-- D128, a trailing consonant, "[a]bbreviated as T". -/
def isTrailingJamo (c : Nat) : Bool := db.hangulSyllableType c = .Trailing_Jamo

/-- D132, a precomposed Hangul syllable: "A character that is either an LV_Syllable or an LVT_Syllable" (D130, D131). -/
def isSyllable (c : Nat) : Bool := db.hangulSyllableType c = .LV_Syllable || db.hangulSyllableType c = .LVT_Syllable

/-- D124, the choseong filler, "U+115F HANGUL CHOSEONG FILLER". It "stands in for a missing choseong", which is "[a] sequence of
one or more leading consonants" (D123). -/
def choseongFiller : Nat := 0x115F

/-- D127, the jungseong filler, "U+1160 HANGUL JUNGSEONG FILLER", for a missing jungseong, "[a] sequence of one or more vowels"
(D126). -/
def jungseongFiller : Nat := 0x1160

/-- How far a sequence of jamo and syllables is in a standard Korean syllable block. -/
inductive SyllablePart where
  /-- Nothing of it is there. -/
  | nothing
  /-- Its choseong (D123). -/
  | choseong
  /-- Its jungseong (D126) as well: what is there is a block. -/
  | jungseong
  /-- Its jongseong, "[a] sequence of one or more trailing consonants" (D129), as well. -/
  | jongseong
deriving Repr, DecidableEq

/-- What a character adds to a block, if it goes on: a syllable is what it is decomposed to, L and V, or L, V and T. -/
def SyllablePart.next (part : SyllablePart) (type : HangulSyllableType) : Option SyllablePart := match part, type with
  | .nothing, .Leading_Jamo | .choseong, .Leading_Jamo => some .choseong
  | .choseong, .Vowel_Jamo | .jungseong, .Vowel_Jamo | .nothing, .LV_Syllable | .choseong, .LV_Syllable => some .jungseong
  | .jungseong, .Trailing_Jamo | .jongseong, .Trailing_Jamo | .nothing, .LVT_Syllable | .choseong, .LVT_Syllable => some .jongseong
  | _, _ => none

/-- Whether what is there is a whole block. -/
def SyllablePart.isBlock : SyllablePart → Bool
  | .jungseong | .jongseong => true
  | _ => false

/-- How many characters of a text the longest block at its beginning has, when `length` are read and `found` of them were the last
one. -/
def syllableAfter (part : SyllablePart) (length found : Nat) : (text : List Nat) → Nat
  | [] => found
  | c :: rest => match part.next (db.hangulSyllableType c) with
    | none => found
    | some part => syllableAfter part (length + 1) (if part.isBlock then length + 1 else found) rest

/-- D134, a standard Korean syllable block: "A sequence of one or more L followed by a sequence of one or more V and a sequence of
zero or more T, or any other sequence that is canonically equivalent." This is how many characters the longest one at the
beginning has, or 0. -/
def syllableAtStart (text : List Nat) : Nat := db.syllableAfter .nothing 0 0 text

def isSyllableBlock (text : List Nat) : Bool := !text.isEmpty && db.syllableAtStart text = text.length

/-! ## Sequences that combine -/

/-- What a combining character sequence goes on with: "a combining character, ZERO WIDTH JOINER, or ZERO WIDTH NON-JOINER" (D56).
-/
def isCombiningPart (c : Nat) : Bool := db.isCombining c || c = 0x200D || c = 0x200C

/-- How many characters the base at the beginning of a text has: 1 for a base character, and for an extended base (D51a, "Any base
character, or any standard Korean syllable block") those of the block. -/
def baseAtStart (isExtended : Bool) (text : List Nat) : Nat := match text with
  | [] => 0
  | c :: _ => max (if db.isBase c then 1 else 0) (if isExtended then db.syllableAtStart text else 0)

/-- A combining character sequence in a text: where it begins, how many characters its base has, and how many follow that. -/
structure CombiningSequence where
  start : Nat
  base : Nat
  marks : Nat
deriving Repr, DecidableEq

/-- D57: "A combining character sequence that does not start with a base character." -/
def CombiningSequence.isDefective (s : CombiningSequence) : Bool := s.base = 0

/-- The sequences of a text from `start` on. The next one begins after one, "applied maximally", or after a base without marks.
`fuel` is as many steps as there are characters. -/
def combiningSequencesFrom (isExtended : Bool) : (fuel start : Nat) → (text : List Nat) → List CombiningSequence
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, start, text =>
    let base := db.baseAtStart isExtended text
    let marks := ((text.drop base).takeWhile db.isCombiningPart).length
    let length := max 1 (base + marks)
    let rest := combiningSequencesFrom isExtended fuel (start + length) (text.drop length)
    if marks = 0 then rest else ⟨start, base, marks⟩ :: rest

/-- D56, the combining character sequences of a text: "A maximal character sequence consisting of either a base character followed
by a sequence of one or more characters where each is a combining character, ZERO WIDTH JOINER, or ZERO WIDTH NON-JOINER; or a
sequence of one or more characters where each is" one of these. D56a, the extended ones, begin with an extended base. -/
def combiningSequences (text : List Nat) (isExtended : Bool := false) : List CombiningSequence :=
  db.combiningSequencesFrom isExtended text.length 0 text

/-- D61a: "A combining mark is said to depend on its associated base character", which is "the base character in the combining
character sequence that a combining mark is part of": its place, for the mark at a place, unless its sequence is defective. By P1,
"Combining characters follow the base character on which they depend." -/
def baseOf? (text : List Nat) (place : Nat) : Option Nat :=
  match text[place]?.any db.isCombining, (db.combiningSequences text).find? fun s => s.start ≤ place && place < s.start + s.base + s.marks with
  | true, some s => if s.isDefective then none else some s.start
  | _, _ => none

/-! ## Variation sequences (§3.6.2 of 18.0.0)

These definitions, D57a to D57h, are new in 18.0.0. The text of 17.0.0 has one sentence instead, which leaves the constraints to
another chapter: "A two-character sequence consisting of an initial graphic character followed by a variation selector, and
satisfying additional constraints, is a variation sequence."-/

/-- D57b, a variation base: a graphic character that is "not a variation selector", has "Canonical_Combining_Class=0 (does not
reorder)" and "NFD_QC=Yes (does not decompose)", and "NFC_QC=Yes (does not get consumed in recomposition during normalization)".
-/
def isVariationBase (c : Nat) (isPrivateGraphic : Bool := true) : Bool :=
  db.isGraphic c isPrivateGraphic && !db.isVariationSelector c && db.isStarter c && db.nfdQuickCheck c = .Yes &&
    db.nfcQuickCheck c = .Yes

/-- D57c, a variation sequence: "A two-character sequence consisting of a variation base followed by a variation selector" (D57a).
-/
def isVariationSequence (c selector : Nat) : Bool := db.isVariationBase c && db.isVariationSelector selector

/-- D57d, an assigned one: "A variation sequence that is explicitly listed with its intended effect on display of the variation
base." "A conformant implementation shall not interpret an unassigned variation sequence for any purpose not defined in this
standard": for what is not assigned, this has nothing. The standardized ones (D57e) and those of emoji (D57f) are here; the
ideographic ones (D57g) are registered elsewhere, and fonts have them (spec 061 FR18). -/
def assignedVariation? (c selector : Nat) : Option Variation :=
  if db.isVariationSequence c selector then db.variation? c selector else none

/-- D57h, the places of misplaced variation selectors: "A variation selector that does not immediately follow a variation base."
`last` is whether the character before is one. -/
def misplacedSelectorsAfter (last : Bool) : (place : Nat) → (text : List Nat) → List Nat
  | _, [] => []
  | place, c :: rest =>
    let after := misplacedSelectorsAfter (db.isVariationBase c) (place + 1) rest
    if db.isVariationSelector c && !last then place :: after else after

def misplacedSelectors (text : List Nat) : List Nat := db.misplacedSelectorsAfter false 0 text

/-! ## Grapheme bases (§3.6.3) -/

/-- D58, a grapheme base: "A character with the property Grapheme_Base, or any standard Korean syllable block." -/
def isGraphemeBaseSequence (text : List Nat) : Bool := match text with
  | [c] => db.isGraphemeBase c || db.isSyllableBlock text
  | _ => db.isSyllableBlock text

/-- D59, a grapheme extender: "A character with the property Grapheme_Extend." -/
abbrev isGraphemeExtender (c : Nat) : Bool := db.isGraphemeExtend c

end Unicode.Database
