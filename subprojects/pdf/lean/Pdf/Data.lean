import Pdf.Table

/-!
# What the other tables say (ISO 32000-2)

Beside its tables of entries the standard has tables of operators, of flags, of characters with their codes, and of names and numbers that
mean something. `Pdf.Gen` has a list for each, with rows of these types: `Gen.colorOperators`, `Gen.annotationFlags`. What a row says in a
sentence is in `prose` by its number, as in `Pdf.Table`, and what a sentence says of two rows is in both.
-/

namespace Pdf

/-- A name of PDF, or a few words, that the text says something of. -/
structure Named where
  name : String
  /-- What stands in parentheses before it says more: the version that it came with. -/
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- The same for a number: of a style, of a mode, of a type. -/
structure Numbered where
  number : Nat
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- Some bits of an integer: the first and the last, counted from 1 for the lowest (12.7.4.1, 0x06f4b40e). -/
structure Flag where
  bits : Nat × Nat
  name : Option String := none
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- What stands for a character in a literal string (table 3): `\n`. -/
structure EscapeSequence where
  sequence : String
  /-- The character; nothing for `\ddd`, which has its number itself. -/
  name : Option String := none
  code : Option Nat := none
  alias : Option String := none
  prose : List Nat := []
deriving Inhabited

/-! ## Operators -/

/-- An operator of a content stream (7.8.2). -/
structure Operator extends Named where
  /-- What stands before it, for each of its forms. Where their number is open, a word ends in `…`: `c1…`, `cn`. -/
  operands : List (List String)
deriving Inhabited

/-- An operator as the summary of annex A has it. -/
structure ContentOperator extends Named where
  /-- The operators of PostScript that do the same. -/
  postScript : List String
deriving Inhabited

/-- What some operators have in common (table 50). -/
structure OperatorCategory extends Named where
  operators : List String
deriving Inhabited

/-- An operator of a function of type 4 (annex B): what it takes from the stack and what it leaves there, the top at the end. -/
structure FunctionOperator extends Named where
  operands : List String
  results : List String
deriving Inhabited

/-! ## Characters -/

/-- A character with its code. The glyph is how the text shows it, which for the characters of a font with signs is something like it. -/
structure Character where
  glyph : Option String := none
  name : String
  /-- Another name: `HT` for the horizontal tab. -/
  alias : Option String := none
  code : Nat
  prose : List Nat := []
deriving Inhabited

/-- A character of the Latin fonts with its codes in the four encodings (D.2). -/
structure LatinCharacter where
  glyph : Option String := none
  name : String
  standard : Option Nat := none
  macRoman : Option Nat := none
  winAnsi : Option Nat := none
  pdfDoc : Option Nat := none
  /-- The item of the list below the table that is about it. -/
  footnote : Option Nat := none
deriving Inhabited

/-- What a code is in PDFDocEncoding (D.3). -/
structure PdfDocCharacter where
  code : Nat
  glyph : Option String := none
  unicode : Option Nat := none
  name : Option String := none
  alias : Option String := none
  /-- `U`: no character has the code. `SR`: XML can need another way to write it. -/
  note : Option String := none
deriving Inhabited

/-- A character that a name in a content set does not have as it is (14.10.3.4). -/
structure WebCaptureEscape where
  character : String
  code : Nat
  escape : String
deriving Inhabited

/-! ## Files -/

structure Filter extends Named where
  hasParameters : Bool
deriving Inhabited

/-- A field of an entry of a cross-reference stream, for each type of entry (table 18). -/
structure StreamField extends Numbered where
  kind : Nat
deriving Inhabited

/-- How many bits an item of a hint table has: so many, or as many as an item of another table says (F.4). -/
inductive HintSize where
  | bits (count : Nat)
  | item (table : String) (number : Nat)
deriving DecidableEq, Repr, Inhabited

structure HintItem extends Numbered where
  size : HintSize
  /-- Whether all that come behind it are like it. -/
  isRepeated : Bool := false
deriving Inhabited

/-! ## Color and images -/

/-- A parameter of the graphics state (8.4.1). -/
structure Parameter extends Named where
  kinds : List Kind
deriving Inhabited

structure ColorSpaceFamily extends Named where
  family : String
deriving Inhabited

/-- What a field of an ICC profile's header can be: the names that ICC gives the values, and their four letters. -/
structure IccField where
  name : String
  values : List (String × String)
deriving Inhabited

/-- An array for each color space; none where only a sentence says which one. -/
structure Ranges extends Named where
  array : Option Object := none
deriving Inhabited

/-- What comes behind a flag in the stream of a mesh of patches (8.7.4.5.8). -/
structure PatchData where
  flag : Nat
  data : List String
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- A short form in an inline image (8.9.7). -/
structure Abbreviation where
  name : String
  short : Option String := none
  needs : List Need := []
  prose : List Nat := []
deriving Inhabited

/-- A function with a name (10.6.3), as one of type 4. -/
structure SpotFunction extends Named where
  program : List String
deriving Inhabited

/-! ## Fonts -/

structure FontType extends Named where
  kind : String
deriving Inhabited

structure CMapName extends Named where
  /-- Whose characters it is for. -/
  characters : String
deriving Inhabited

structure CharacterCollection where
  names : List String
  classes : List String
  prose : List Nat := []
deriving Inhabited

structure FontProgram extends Named where
  subtype : Option String := none
deriving Inhabited

/-! ## Interaction -/

/-- `[page /XYZ left top zoom]` (12.3.2.2). -/
structure Destination extends Named where
  parameters : List String
deriving Inhabited

structure AnnotationType extends Named where
  isMarkup : Bool
deriving Inhabited

structure AnnotationState extends Named where
  model : String
deriving Inhabited

/-- A light on a 3D model: its red, green and blue, and where it shines to, or nothing for one from all sides. -/
structure Light where
  color : List Rat
  direction : Option (List Rat) := none
deriving Repr, DecidableEq, Inhabited

/-- Lights by a name (13.6.4.5). -/
structure LightingScheme extends Named where
  lights : List Light := []
deriving Inhabited

/-- What a node of a 3D model is, in the two kinds of annotations that show one: the sentences. -/
structure Node3DSubtype extends Named where
  annotation : List Nat
  richMedia : List Nat
deriving Inhabited

/-- A parameter behind the `#` of a URL (annex O). -/
structure FragmentParameter extends Named where
  arguments : List String
deriving Inhabited

/-! ## The structure of a document -/

structure StructureType extends Named where
  category : String
deriving Inhabited

structure LayoutAttribute extends Named where
  /-- What it is for. -/
  elements : String
  isInheritable : Bool
deriving Inhabited

/-- How often an element can be in another one (table L.1, which has `1..n` too, and no relation is that). -/
inductive Occurrence where
  /-- `∅*`: only where the outer one groups others (0x256e217e). An element that has no relation to another can't be in it: `∅`
  (0xc4ef3cf3). -/
  | whereGrouping
  /-- `0..n` (0x7c1cd935) -/
  | any
  /-- `0..1` -/
  | atMostOnce
  /-- `1`; the text says `1..n` as well (0x3374e119), and no two elements are related so. -/
  | once
  /-- `‡`: the text about the element says it. -/
  | asDescribed
  /-- `[a]`: as a part of a ruby (14.8.4.7.3). -/
  | inRuby
  /-- `[b]`: as a part of a warichu. -/
  | inWarichu
deriving DecidableEq, Repr, Inhabited

/-- What an element can have in it, and what it can be in (table L.2). What is not here it cannot (annex L, 0xbf127458). -/
structure StructureRelation where
  name : String
  children : List (String × Occurrence)
  parents : List (String × Occurrence)
deriving Inhabited

end Pdf
