import Unicode.Database

/-!
# Normalization forms

The Unicode Standard, chapter 3, §3.6 (characters that combine), §3.7 (decomposition), §3.11 (the forms) and §3.12 (Hangul), and
UAX #15. Both versions that are here have the same definitions; what differs is the data. The names are the standard's.
-/

namespace Unicode

/-- The four forms: "Unicode Normalization Forms are formally defined normalizations of Unicode strings which make it possible to
determine whether any two Unicode strings are equivalent to each other" (UAX #15 §1.2). -/
inductive Form where
  /-- D118: "The Canonical Decomposition of a coded character sequence." -/
  | nfd
  /-- D119: "The Compatibility Decomposition of a coded character sequence." -/
  | nfkd
  /-- D120: "The Canonical Composition of the Canonical Decomposition of a coded character sequence." -/
  | nfc
  /-- D121: "The Canonical Composition of the Compatibility Decomposition of a coded character sequence." -/
  | nfkc
deriving Repr, DecidableEq, Inhabited

/-- Whether a form decomposes by the compatibility mappings too. -/
def Form.isCompatible : Form → Bool
  | .nfd | .nfc => false
  | .nfkd | .nfkc => true

/-- Whether a form composes what it has decomposed. -/
def Form.isComposed : Form → Bool
  | .nfd | .nfkd => false
  | .nfc | .nfkc => true

/-- Whether a mapping of a type is applied: a canonical one always, and any other one only with the compatibility mappings. -/
def DecompositionType.isApplied (isCompatible : Bool) : DecompositionType → Bool
  | .None => false
  | .Canonical => true
  | _ => isCompatible

namespace Database

variable (db : Database)

/-! ## Decomposition (§3.7) -/

/-- D62, the decomposition mapping of a character, if it has one that is applied: "The mappings in Section 3.12, Conjoining Jamo
Behavior, are canonical mappings", and those of the Character Database are canonical mappings or compatibility mappings. -/
def mapping? (isCompatible : Bool) (c : Nat) : Option (List Nat) := match Hangul.mapping? c with
  | some text => some text
  | none => match db.decompositionMappingTable.sequence Gen.sequences c with
    | none => none
    | some text => match (db.decompositionType c).isApplied isCompatible with
      | true => some text
      | false => none

/-- D64: "A full decomposition of a character sequence results from decomposing each of the characters in the sequence until no
characters can be further decomposed." `depth` is how often a character can be decomposed again; that
`depths` is enough is a part of `IsNormalizing`, which `editions_are_normalizing` says of every version here. -/
def decomposeWith (isCompatible : Bool) : (depth : Nat) → (c : Nat) → List Nat
  | 0, c => [c]
  | depth + 1, c => match db.mapping? isCompatible c with
    | none => [c]
    | some text => text.flatMap (decomposeWith isCompatible depth)

/-- How often a character of these versions can be decomposed. -/
def depths : Nat := 3

/-- The full decomposition of a character by the canonical mappings, or by the compatibility mappings too. -/
def decompose (isCompatible : Bool) (c : Nat) : List Nat := db.decomposeWith isCompatible depths c

/-! ## Starters and the canonical ordering (§3.11.4, §3.11.5) -/

/-- D107, a starter: "Any code point (assigned or not) with combining class of zero (ccc = 0)." -/
def isStarter (c : Nat) : Bool := Nat.beq (db.canonicalCombiningClass c) 0

/-- D108: "Two adjacent characters A and B in a coded character sequence <A, B> are a Reorderable Pair if and only if
ccc(A) > ccc(B) > 0." -/
def isReorderable (a b : Nat) : Bool :=
  Nat.blt 0 (db.canonicalCombiningClass b) && Nat.blt (db.canonicalCombiningClass b) (db.canonicalCombiningClass a)

/-- A character goes before those that it is reorderable with: this puts it in front of a sequence in canonical order. -/
def insert (a : Nat) : (rest : List Nat) → List Nat
  | [] => [a]
  | b :: rest => match db.isReorderable a b with
    | true => b :: insert a rest
    | false => a :: b :: rest

/-- D109, the Canonical Ordering Algorithm: "In a decomposed character sequence D, exchange the positions of the characters in
each Reorderable Pair until the sequence contains no more Reorderable Pairs." In which order they are exchanged makes no
difference (`order_unique`); here it is from the last character to the first one. -/
def order : (text : List Nat) → List Nat
  | [] => []
  | a :: rest => db.insert a (order rest)

/-! ## Composition (§3.11.6) -/

/-- D114, the primary composite that is canonically equivalent to two characters, if there is one: "A Canonical Decomposable
Character (D69) which is not a Full Composition Exclusion." Those of Hangul are arithmetic. -/
def composite? (l c : Nat) : Option Nat := match Hangul.compose? l c with
  | some s => some s
  | none => match db.composites.find [l, c] with
    | 0 => none
    | p => some p

/-- D115: "C is blocked from A if and only if ccc(A) = 0 and there exists some character B between A and C in the coded character
sequence, i.e., <A, ... B, ... C>, and either ccc(B) = 0 or ccc(B) >= ccc(C)." `between` is what is between them. -/
def isBlocked (between : List Nat) (c : Nat) : Bool :=
  between.any fun b => db.isStarter b || Nat.ble (db.canonicalCombiningClass c) (db.canonicalCombiningClass b)

/-- D117, the Canonical Composition Algorithm, from the character after the starter `l` on: "Starting from the second character in
the coded character sequence … and proceeding sequentially to the final character". R1 is that `l` is the last starter before the
character, and `between` has what is between the two, the last one first. R2: "If there is such an L, and C is not blocked from L,
and there exists a Primary Composite P which is canonically equivalent to the sequence <L, C>, then replace L by P in the sequence
and delete C from the sequence." -/
def composeAfter (l : Nat) (between : List Nat) : (rest : List Nat) → List Nat
  | [] => l :: between.reverse
  | c :: rest => match db.isBlocked between c, db.composite? l c with
    | false, some p => composeAfter p between rest
    | _, _ => match db.isStarter c with
      | true => l :: (between.reverse ++ composeAfter c [] rest)
      | false => composeAfter l (c :: between) rest

/-- D117: before the first starter there is no L, and nothing is composed. -/
def compose : (text : List Nat) → List Nat
  | [] => []
  | c :: rest => match db.isStarter c with
    | true => db.composeAfter c [] rest
    | false => c :: compose rest

/-! ## The forms (§3.11.7) -/

/-- D65 and D68: the decomposition of a sequence, "until no characters can be further decomposed, and then reordering nonspacing
marks according to Section 3.11, Normalization Forms". -/
def decomposition (isCompatible : Bool) (text : List Nat) : List Nat := db.order (text.flatMap (db.decompose isCompatible))

/-- The normalization form of a text (D118 to D121): "A process that produces Unicode text that purports to be in a Normalization
Form shall do so in accordance with the specifications in Section 3.11" (UAX15-C1), and by UAX15-C3 it gives what
`NormalizationTest.txt` has. -/
def normalize (form : Form) (text : List Nat) : List Nat := match form.isComposed with
  | false => db.decomposition form.isCompatible text
  | true => db.compose (db.decomposition form.isCompatible text)

/-- Whether a text is in a form (UAX15-C2): "isNFx(s) is true if and only if toNFX(s) is identical to s" (UAX #15 §2). -/
def isNormalized (form : Form) (text : List Nat) : Bool := db.normalize form text == text

/-- D70: "Two character sequences are said to be canonical equivalents if their full canonical decompositions are identical", and
D67, the same of compatibility equivalents and the full compatibility decompositions. -/
def areEquivalent (isCompatible : Bool) (a b : List Nat) : Bool :=
  db.decomposition isCompatible a == db.decomposition isCompatible b

/-! ## Checks, and what is built on the forms (UAX #15) -/

/-- The property that says of a character whether it can be in a form. -/
def quickCheckOf (form : Form) (c : Nat) : QuickCheck := match form with
  | .nfd => db.nfdQuickCheck c
  | .nfkd => db.nfkdQuickCheck c
  | .nfc => db.nfcQuickCheck c
  | .nfkc => db.nfkcQuickCheck c

/-- `quickCheck`, the sample of UAX #15 §9, after a character with the combining class `last`: "The result is also either NO, YES,
or MAYBE. For NO or YES, the answer is definite." -/
def quickCheckAfter (form : Form) : (last : Nat) → (result : QuickCheck) → (text : List Nat) → QuickCheck
  | _, result, [] => result
  | last, result, c :: rest =>
    let own := db.canonicalCombiningClass c
    match Nat.blt own last && Nat.blt 0 own, db.quickCheckOf form c with
    | true, _ | _, .No => .No
    | _, .Maybe => quickCheckAfter form own .Maybe rest
    | _, .Yes => quickCheckAfter form own result rest

/-- The quick check of a text. -/
def quickCheck (form : Form) (text : List Nat) : QuickCheck := db.quickCheckAfter form 0 .Yes text

/-- A code point that no normalization to a form changes, and that keeps apart what is before it and after it: "Because characters
with the property values Quick_Check=YES and Canonical_Combining_Class=0 satisfy conditions 1–3, the optimization can also be
performed using the Quick_Check property" (UAX #15 §9.1). `normalize_append` says what that gives. -/
def isBoundary (form : Form) (c : Nat) : Bool := db.isStarter c && db.quickCheckOf form c = .Yes

/-- A text, parted before the last one of its code points with a property. Without one, all of it is the second part. -/
def splitLast (p : Nat → Bool) (text : List Nat) : List Nat × List Nat :=
  match text.reverse.dropWhile (!p ·) with
  | [] => ([], text)
  | c :: before => (before.reverse, c :: (text.reverse.takeWhile (!p ·)).reverse)

/-- Two texts that are in a form, one after the other and in that form again (UAX #15 §1.4, §9.1): "the implementation finds the
last code point L with Quick_Check=YES and Canonical_Combining_Class=0 in the first string and the first code point F with
Quick_Check=YES and Canonical_Combining_Class=0 in the second string. It then normalizes the range of code points starting from
(and including) L to the code point just before F." -/
def concatenate (form : Form) (a b : List Nat) : List Nat :=
  let (before, last) := splitLast (db.isBoundary form) a
  let isInside (c : Nat) := !db.isBoundary form c
  before ++ (db.normalize form (last ++ b.takeWhile isInside) ++ b.dropWhile isInside)

/-- `toNFKC_Casefold(X)` (chapter 3, §3.13.3, R5): "Map each character C in X to NFKC_Casefold(C) and then normalize the resulting
string to NFC." -/
def toNfkcCasefold (text : List Nat) : List Nat := db.normalize .nfc (text.flatMap db.nfkcCasefold)

/-- The Normalization Process for Stabilized Strings (UAX15-C5, UAX #15 §12.1): "The process must be aborted with an error if the
string contains any code point with the property value General_Category=Unassigned, according to the version of Unicode used for
the normalization process." -/
def stabilized? (form : Form) (text : List Nat) : Option (List Nat) :=
  if text.any fun c => db.generalCategory c = .Cn then none else some (db.normalize form text)

/-- U+034F COMBINING GRAPHEME JOINER, CGJ. -/
def graphemeJoiner : Nat := 0x34F

/-- "[T]he number of initial non-starters in S". -/
def initialMarks (s : List Nat) : Nat := (s.takeWhile (!db.isStarter ·)).length

/-- UAX15-D4, step 3.4: "If there are no starters in S, increment nonStarterCount by the number of code points in S; otherwise,
set nonStarterCount to the number of trailing non-starters in S (which may be zero)." -/
def marksAfter (count : Nat) (s : List Nat) : Nat := match s.any db.isStarter with
  | true => db.initialMarks s.reverse
  | false => count + s.length

/-- UAX15-D4, the Stream-Safe Text Process, from step 3 on, "[f]or each code point C in the input string": `count` is the
nonStarterCount. "Produce the NFKD decomposition S", and "[i]f nonStarterCount plus the number of initial non-starters in S is
greater than 30, append a CGJ to the output string and set the nonStarterCount to zero". -/
def streamSafeAfter : (count : Nat) → (text : List Nat) → List Nat
  | _, [] => []
  | count, c :: rest =>
    let s := db.normalize .nfkd [c]
    match Nat.blt 30 (count + db.initialMarks s) with
    | true => graphemeJoiner :: c :: streamSafeAfter (db.marksAfter 0 s) rest
    | false => c :: streamSafeAfter (db.marksAfter count s) rest

/-- UAX15-D4, which UAX15-C4 asks for: the process "of producing a Unicode string in Stream-Safe Text Format by processing that
string from start to finish, inserting U+034F COMBINING GRAPHEME JOINER (CGJ) within long sequences of non-starters". -/
def streamSafe (text : List Nat) : List Nat := db.streamSafeAfter 0 text

/-- The most non-starters in a row. -/
def longestMarks : (now : Nat) → (text : List Nat) → Nat
  | now, [] => now
  | now, c :: rest => match db.isStarter c with
    | true => max now (longestMarks 0 rest)
    | false => longestMarks (now + 1) rest

/-- UAX15-D3: "A Unicode string is said to be in Stream-Safe Text Format if it would not contain any sequences of non-starters
longer than 30 characters in length when normalized to NFKD." -/
def isStreamSafe (text : List Nat) : Bool := decide (db.longestMarks 0 (db.normalize .nfkd text) ≤ 30)

end Database

end Unicode
