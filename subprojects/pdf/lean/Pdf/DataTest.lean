import Pdf.Gen.Data.Fonts
import Pdf.Gen.Data.Graphics
import Pdf.Gen.Data.Interaction
import Pdf.Gen.Data.Operators
import Pdf.Gen.Data.Structure
import Pdf.Gen.Data.Syntax
import Pdf.Gen.Multimedia

/-!
# The tables of ISO 32000-2 against each other

The standard says many things in two of its tables: which operators there are, which code a character has, and what can be in what. Where
both say the same, the reader has read both right.
-/

namespace Pdf.DataTest

def operators : List Operator :=
  Gen.compatibilityOperators ++ Gen.graphicsStateOperators ++ Gen.pathConstructionOperators ++ Gen.pathPaintingOperators
    ++ Gen.clippingPathOperators ++ Gen.colorOperators ++ Gen.shadingOperators ++ Gen.xobjectOperators ++ Gen.inlineImageOperators
    ++ Gen.textStateOperators ++ Gen.textObjectOperators ++ Gen.textPositioningOperators ++ Gen.textShowingOperators ++ Gen.type3Operators
    ++ Gen.markedContentOperators

/-- Whether two lists have the same names, each once. -/
def sameNames (a b : List String) : Bool :=
  a.length == b.length && a.all b.contains && b.all a.contains && decide a.Nodup

/-- spec 070 FR3: the 73 operators of annex A are those of the 15 tables in which they are described, and those of the categories of table
50. -/
theorem operators_are_the_same_everywhere :
    let names := Gen.contentOperators.map (·.name)
    names.length = 73 ∧ sameNames names (operators.map (·.name)) ∧ sameNames names (Gen.operatorCategories.flatMap (·.operators)) := by
  decide +kernel

/-- spec 070 FR3: no two flags of an integer have a bit in common, and there are 32 bits. Those of a kind of field are beside those of
all. -/
theorem flags_have_their_own_bits :
    ∀ flags ∈ [Gen.fontFlags, Gen.outlineFlags, Gen.annotationFlags, Gen.signatureFlags, Gen.submitFormFlags, Gen.resetFormFlags,
        Gen.webCaptureFlags, Gen.standardPermissions, Gen.publicKeyPermissions, Gen.fieldFlags ++ Gen.buttonFieldFlags,
        Gen.fieldFlags ++ Gen.textFieldFlags, Gen.fieldFlags ++ Gen.choiceFieldFlags],
      let bits := flags.flatMap fun flag => List.range' flag.bits.1 (flag.bits.2 + 1 - flag.bits.1)
      bits.Nodup ∧ ∀ bit ∈ bits, 1 ≤ bit ∧ bit ≤ 32 := by decide +kernel

/-- Whether no number is there twice, nor in the set `seen` of bits. The numbers of an encoding are too many to compare each with each. -/
def isDistinct (seen : Nat) : List Nat → Bool
  | [] => true
  | code :: codes => !seen.testBit code && isDistinct (seen ||| 2 ^ code) codes

theorem isDistinct_nodup {codes : List Nat} :
    ∀ {seen}, isDistinct seen codes → codes.Nodup ∧ ∀ code ∈ codes, seen.testBit code = false := by
  induction codes with
  | nil => simp
  | cons first codes ih =>
    intro seen h
    simp only [isDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ⟨distinct, unseen⟩ := ih h.2
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not] at unseen
    refine ⟨List.nodup_cons.mpr ⟨fun isThere => (unseen first isThere).2 rfl, distinct⟩, fun code isThere => ?_⟩
    rcases List.mem_cons.mp isThere with rfl | isThere
    · exact h.1
    · exact (unseen code isThere).1

/-- The codes of each encoding: the three of annex D that have one for a font of their own, and the four of the Latin characters. -/
def encodings : List (List Nat) :=
  [Gen.expertCharacters.map (·.code), Gen.symbolCharacters.map (·.code), Gen.zapfDingbats.map (·.code),
    Gen.latinCharacters.filterMap (·.standard), Gen.latinCharacters.filterMap (·.macRoman), Gen.latinCharacters.filterMap (·.winAnsi),
    Gen.latinCharacters.filterMap (·.pdfDoc)]

/-- spec 070 FR3: in every encoding a code is of one character and is a byte. -/
theorem codes_are_of_one_character : ∀ codes ∈ encodings, codes.Nodup ∧ ∀ code ∈ codes, code < 256 := by
  have all : ∀ codes ∈ encodings, isDistinct 0 codes ∧ codes.all (· < 256) := by decide +kernel
  exact fun codes h => ⟨(isDistinct_nodup (all codes h).1).1, by simpa using (all codes h).2⟩

/-- How the first table shows a character that it does not have as such: as two letters, with straight marks, or not at all. -/
def shown : List (Nat × Option String) :=
  [(0x201c, some "\""), (0x201d, some "\""), (0xfb01, some "fi"), (0xfb02, some "fl"), (0x20, none)]

/-- spec 070 FR3: the two tables of PDFDocEncoding have the same character at each code (D.2 and D.3): the glyph of the one is what the
number of the other is in Unicode. The second one has 256 codes, and besides those of the first only controls that XML knows and what is not
defined. -/
theorem encodings_agree :
    Gen.pdfDocEncoding.map (·.code) = List.range 256
      ∧ (∀ character ∈ Gen.latinCharacters, ∀ code ∈ character.pdfDoc, ∀ other ∈ Gen.pdfDocEncoding[code]?,
        other.unicode.any fun number =>
          character.glyph == some (String.singleton (Char.ofNat number)) || shown.contains (number, character.glyph))
      ∧ ∀ other ∈ Gen.pdfDocEncoding,
        other.note.isSome || other.name == some "Undefined" || Gen.latinCharacters.any (·.pdfDoc == some other.code) := by
  decide +kernel

/-- spec 070 FR3: the size of an item is that of a number of bits, or stands in an item that there is (F.4). -/
theorem sizes_are_there :
    let tables := [("F.3", Gen.pageOffsetHeader), ("F.4", Gen.pageOffsetEntry), ("F.5", Gen.sharedObjectHeader),
      ("F.6", Gen.sharedObjectEntry), ("F.7", Gen.thumbnailHeader), ("F.8", Gen.thumbnailEntry), ("F.9", Gen.genericHints),
      ("F.10", Gen.extendedGenericHints), ("F.11", Gen.embeddedFileHeader), ("F.12", Gen.embeddedFileEntry)]
    ∀ table ∈ tables, table.2.map (·.number) = List.range' 1 table.2.length ∧ ∀ item ∈ table.2,
      (match item.size with
        | .bits _ => true
        | .item table number => (tables.lookup table).any fun items => items.any fun item =>
            item.number == number && item.size matches .bits _) = true := by decide +kernel

/-- spec 070 FR3: every relation of annex L stands in the table twice, below the element that is outside and below the one that is inside,
and both say the same of it. Only one thing that can be inside has no row: the content itself. -/
theorem relations_are_the_same_on_both_sides :
    let find (name : String) := Gen.structureRelations.find? (·.name == name)
    let children := Gen.structureRelations.flatMap (·.children)
    children.length = 712 ∧ ((children.map (·.1)).filter fun name => (find name).isNone).eraseDups.length = 1
      ∧ (∀ outer ∈ Gen.structureRelations, ∀ child ∈ outer.children,
        (find child.1).all fun inner => inner.parents.lookup outer.name == some child.2)
      ∧ ∀ inner ∈ Gen.structureRelations, ∀ parent ∈ inner.parents,
        (find parent.1).any fun outer => outer.children.lookup inner.name == some parent.2 := by decide +kernel

/-- Since which versions something is there. -/
def sinceOf (needs : List Need) : List Version := needs.filterMap fun | .since version => some version | _ => none

/-- spec 070 FR3: a version that stands beside other words in parentheses, or behind what a value means, is one: that of an action (table
201), of a kind of model (table 311) and of the entries of table F.2. -/
def versions_beside_words : Bool :=
  ((Gen.actionTypes.find? (·.name == "RichMediaExecute")).map (sinceOf ·.needs)) == some [⟨2, 0⟩]
    && (Gen.Stream3D.Subtype.values.map fun value => (value.object, value.since)) == [(.name "U3D", none), (.name "PRC", some ⟨2, 0⟩)]
    && (["C", "R", "B"].map fun name => (Gen.hintTables.find? (·.name == name)).map (sinceOf ·.needs)) ==
      [some [⟨1, 3⟩], some [⟨1, 5⟩], some [⟨1, 5⟩]]

#guard versions_beside_words

end Pdf.DataTest
