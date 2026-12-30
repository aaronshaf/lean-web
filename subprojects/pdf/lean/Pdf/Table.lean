import Pdf.Object

/-!
# What a dictionary may have (ISO 32000-2's tables of entries)

The standard says in some 300 tables which entries each kind of dictionary has: the key, the types of its value, and then in words whether
it has to be there, since which version, which values it can have and which one it has when it is not there. `Pdf.Gen` has all of them as
the terms of this module, made from the text when the project is built: `Gen.Catalog.PageLayout` is what the table of the catalog says of
`PageLayout`, and `Gen.Catalog` is the whole table.

What is said there in a sentence of its own is not among these terms. `Entry.prose` has the numbers of such sentences.
-/

namespace Pdf

/-- A version of PDF: 1.4 (clause 5). -/
structure Version where
  major : Nat
  minor : Nat
deriving DecidableEq, Repr, Inhabited

instance : Ord Version := ⟨compareLex (compareOn (·.major)) (compareOn (·.minor))⟩
instance : LE Version := leOfOrd

/-- The type of a value, as the second column says it (7.3 and 7.9). -/
inductive Kind where
  | boolean
  | integer
  /-- An integer or a real (7.3.3). -/
  | number
  | name
  | string
  /-- A string that people read (7.9.2.2). -/
  | textString
  | asciiString
  | byteString
  /-- A string whose bytes are the characters of PDFDocEncoding (7.9.2.3). -/
  | pdfDocString
  /-- A string with a point in time (7.9.4). -/
  | date
  | array
  | arrayOf (kind : Kind)
  | dictionary
  | stream
  /-- Four numbers (7.9.5). -/
  | rectangle
  /-- A dictionary that has names of a kind and what they stand for (7.9.6). -/
  | nameTree
  /-- The same with numbers (7.9.7). -/
  | numberTree
  /-- A dictionary or a stream (7.10). -/
  | function
  /-- A string or a dictionary (7.11). -/
  | fileSpecification
  /-- A stream with a text that people read (7.9.3). -/
  | textStream
  /-- What leads to an object somewhere else in the file. -/
  | reference
  | any
  /-- The text says that it doesn't say it. -/
  | undefined
deriving Repr, Inhabited, BEq, ReflBEq, LawfulBEq

/-- What the text asks about more than the dictionary that an entry is in. Whoever reads the file says which of it is so (`Place.isSo`):
each says below what that is a question about. -/
inductive Fact where
  /-- It is so in every case. -/
  | always
  -- The file and the document
  /-- The trailer has `Encrypt` (7.6). -/
  | documentIsEncrypted
  /-- The document keeps to the rules for its structure (14.8). -/
  | documentIsTagged
  /-- Parts of the document can be switched on and off (8.11). -/
  | documentHasOptionalContent
  /-- The file was changed after it was made, and has the sections of before too (7.5.6). -/
  | fileHasEarlierSections
  /-- Another one of its cross-reference sections, from before this one, is a stream too (7.5.8). -/
  | fileHasSeveralCrossReferenceStreams
  /-- The dictionary is one of a file with the data of a form (12.7.8). -/
  | isInFdf
  -- The place in a tree or a list
  /-- It is the top of its tree. -/
  | isRoot
  /-- It is neither the top nor an end of its tree. -/
  | isIntermediate
  /-- It is an end of its tree. -/
  | isLeaf
  /-- It is the first one of its list. -/
  | isFirst
  /-- It is the last one of its list. -/
  | isLast
  /-- Something is below it in its tree. -/
  | hasDescendants
  -- Pages and content
  /-- Pieces of an article are on the page (12.4.3). -/
  | pageHasArticleBeads
  /-- The page was made from a page that has a name and is no page of the document itself (12.7.7). -/
  | pageIsFromTemplate
  /-- The page is in one of the parts of the document (14.12). -/
  | pageIsInDocumentPart
  /-- The catalog has `PieceInfo`, the data of a program (14.5). -/
  | catalogHasPieceInfo
  /-- Some of its content is in the structure of the document (14.7.5.4): that of a page, of an object, or any at all. -/
  | contentHasStructuralItems
  /-- The object as a whole is in the structure of the document (14.7.5.4). -/
  | isStructuralItem
  /-- Some element of the structure has an `ID` (14.7.2). -/
  | elementsHaveIdentifiers
  /-- Some element of the structure is of a namespace (14.7.4). -/
  | elementsHaveNamespaces
  -- Images and streams
  /-- The image only says where to paint (8.9.6.2). -/
  | isImageMask
  /-- The image is the small one of a page (12.3.4). -/
  | isThumbnail
  /-- The image has the filter `JPXDecode` (7.4.9). -/
  | usesJpx
  /-- The filter of the parameters is `LZWDecode` (7.4.4). -/
  | isLzw
  /-- It is the filter that all streams of a file are encrypted with (7.6.6). -/
  | isStreamFilter
  /-- The file is the encrypted one inside of a document that says so (7.6.7). -/
  | isEncryptedPayload
  /-- The file belongs to the document or to a part of it by `AF` (14.13). -/
  | isAssociatedFile
  -- Color and halftones
  /-- The halftone is the one of a colorant, each of which has its own (10.6.5.6). -/
  | isColourant
  /-- The group is one whose brightness a soft mask takes (11.5.3). -/
  | isLuminosityGroup
  /-- Some of the colorants of the space are those of a process space, such as cyan (8.6.6.5). -/
  | spaceHasProcessComponents
  /-- Some of the colorants of the space are inks of their own (8.6.6.5). -/
  | spaceHasSpotColourants
  -- Fonts
  /-- The font has letters of the Latin alphabet (9.8.1). -/
  | hasLatinCharacters
  /-- The font is one of the fourteen that every viewer has (9.6.2.2). -/
  | isStandardFont
  /-- The font is for lines that go from top to bottom (9.7.4.3). -/
  | isForVerticalWriting
  /-- The font is of Type 1 (9.6.2). -/
  | isType1Font
  /-- The font is of TrueType (9.6.3). -/
  | isTrueTypeFont
  /-- The glyphs of the font are content streams (9.6.4). -/
  | isType3Font
  /-- The font program is of Type 1 (9.9). -/
  | isType1Program
  /-- The font program is of Type 1 or of TrueType (9.9). -/
  | isType1OrTrueTypeProgram
  /-- The font is a `CIDFontType2`, and its program is in the file (9.7.4.2). -/
  | isEmbeddedCidFontType2
  /-- It is the font program that `FontFile3` leads to (9.9). -/
  | isFontFile3
  -- Annotations and forms
  /-- The annotation is a remark on the page: table 171 says which types are (12.5.6.2). -/
  | isMarkup
  /-- The annotation is a place where a field of a form is shown (12.5.6.19). -/
  | isWidget
  /-- The annotation is one of those that the sentences of the entry name. -/
  | isExceptedAnnotation
  /-- The annotation is in one of the cases that the sentences of the entry list. -/
  | isExceptedAppearance
  /-- Some appearance of the annotation is a dictionary with one for each of its states (12.5.5). -/
  | appearanceHasStates
  /-- What the measure is for is an arc, and no circle (table 330). -/
  | isArc
  /-- The field is a button of any kind (12.7.5.2). -/
  | isButtonField
  /-- The field has a list to choose from (12.7.5.4). -/
  | isChoiceField
  /-- The field is a button that keeps no value (12.7.5.2.2). -/
  | isPushButton
  /-- No other field is below the field (12.7.4.1). -/
  | isTerminalField
  /-- Another field is above the field (12.7.4.1). -/
  | fieldHasParent
  /-- The field is shown in more than one place (12.7.4.1). -/
  | fieldHasSeveralWidgets
  /-- Some field of the form has an action that computes its value (12.7.3). -/
  | fieldsHaveCalculations
  -- What a document shows of itself
  /-- There is at least one item in the outline (12.3.3). -/
  | outlineHasItems
  /-- At least one item of the outline is open (12.3.3). -/
  | outlineHasOpenItems
  /-- The files of the collection are in folders (12.3.5). -/
  | collectionHasFolders
  -- Actions and media
  /-- The file that is meant hangs on an annotation (12.6.4.4). -/
  | targetIsAttachment
  /-- The file that is meant is in the name tree `EmbeddedFiles` (12.6.4.4). -/
  | targetIsEmbeddedFile
  /-- The file is one that an annotation with media plays (13.7.2.3). -/
  | isRichMediaAsset
  /-- What the media clip plays is a form XObject, and no file with sound or pictures (13.2.4.2). -/
  | dataIsFormXObject
  -- Measures, signatures, output
  /-- One unit along the x axis is not as long as one along the y axis (12.9). -/
  | scalesDiffer
  /-- The signature is that of a signature field, or the one that `UR3` leads to, which gives rights to whoever has the document
  (12.8.1). -/
  | isFieldOrUsageSignature
  /-- A list of revoked certificates was used to check the signature (12.8.4.4). -/
  | signatureHasCrl
  /-- An answer about the state of a certificate was used to check the signature (12.8.4.4). -/
  | signatureHasOcsp
  /-- The way of printing is none of those that a registry has a name for (14.11.5). -/
  | conditionIsNotStandard
  /-- The part of the document has more than one page (14.12). -/
  | rangeHasSeveralPages
  -- The structure of a document
  /-- The element is a block that has text in it (14.8.5.4). -/
  | isBlockWithText
  /-- The element is one of the blocks that the sentences of the entry name. -/
  | isSomeBlock
  /-- The element is an inline one right inside of another one (14.8.5.4). -/
  | isDirectlyNestedInline
  /-- The element is a picture, a table, or a cell of one (14.8.5.4). -/
  | isIllustrationTableOrCell
  /-- The element is a picture, a table, or a cell of one, be that a head or not (14.8.5.4). -/
  | isIllustrationTableHeaderOrCell
  /-- The element is a `Figure`, a `Form` or a `Formula` that has `Placement` (14.8.5.4). -/
  | isPlacedIllustration
  /-- The element is a cell of a table (14.8.5.4). -/
  | isTableCell
  /-- The artifact belongs to the pages as such, like their numbers, or is the background of a whole one (14.8.2.2.2). -/
  | isPageArtifact
deriving DecidableEq, Repr, Inhabited

/-- When something is so. -/
inductive Condition where
  | has (key : String)
  | lacks (key : String)
  | hasAny (keys : List String)
  | hasAll (keys : List String)
  | lacksAll (keys : List String)
  /-- The value of the key is one of these. -/
  | is (key : String) (values : List Object)
  | above (key : String) (number : Int)
  | hasKind (key : String) (kind : Kind)
  /-- The value of the key is an array with something of this kind in it. -/
  | hasItem (key : String) (kind : Kind)
  /-- The file is of this version or a later one. -/
  | from (version : Version)
  | versions (first last : Version)
  | fact (fact : Fact)
  | not (condition : Condition)
  | and (a b : Condition)
  | or (a b : Condition)
deriving Inhabited

/-- What stands in parentheses at the beginning of the third column. -/
inductive Need where
  | required
  | optional
  | requiredIf (condition : Condition)
  | optionalIf (condition : Condition)
  | absentIf (condition : Condition)
  /-- Otherwise it means nothing. -/
  | onlyIf (condition : Condition)
  /-- A sentence of the entry says when it has to be there. -/
  | mayBeRequired (condition : Condition)
  | recommended
  | recommendedIf (condition : Condition)
  | discouragedIf (condition : Condition)
  | since (version : Version)
  | sinceIf (version : Version) (condition : Condition)
  /-- Since this version nobody is to write it any more (3, 0xa0df8dd8). Files from before have it, and what it says there is read. -/
  | deprecated (version : Version)
  | kindDeprecated (kind : Kind) (version : Version)
  | lowerCaseDeprecated (version : Version)
  /-- Its dictionary has this key more since a version. -/
  | amended (key : String) (version : Version)
  /-- Its value is an object of its own, and a reference to that stands here. -/
  | indirect
  | direct
  | prefersIndirect
  /-- Where it is not there, the one of the dictionary above holds. -/
  | inheritable
  | notInheritable
  | inheritableIf (fact : Fact)
  /-- A sentence of the entry says it. -/
  | seeText
deriving Inhabited

/-- A value that an entry can have. -/
structure Value where
  object : Object
  /-- The version that it came with, where that is another one than the entry's. -/
  since : Option Version := none
  deprecated : Option Version := none
deriving Inhabited

/-- What the elements of an array are. -/
structure Items where
  kind : Option Kind := none
  count : Option Nat := none
  /-- There are so many, or twice that, and so on. -/
  multipleOf : Nat := 1
  isNonEmpty : Bool := false
  /-- The least and the greatest number that one can be. -/
  range : Option (Rat × Rat) := none
  /-- Each stands as a reference. -/
  areIndirect : Bool := false
deriving Inhabited

/-- What holds when an entry is not there. -/
inductive Default where
  | value (object : Object)
  /-- The value of another entry of the same dictionary. -/
  | entry (key : String)
  /-- An array of an object and the value of another entry: `[0 Size]` in table 17. -/
  | pair (first : Object) (key : String)
  /-- What a viewer decides. -/
  | viewers
  /-- There is none, and nothing is done for it. -/
  | none
deriving Inhabited

/-- What the keys of a dictionary are that has no fixed ones. -/
inductive Every where
  /-- All that no other row has. -/
  | others
  /-- Those that every stream has (table 5). -/
  | streamEntries
  /-- The names that developers have registered (7.12). -/
  | developerPrefixes
  | colourants
  /-- The names of programs (14.5). -/
  | productNames
  | versions
deriving DecidableEq, Repr, Inhabited

/-- Which keys a row of a table is about. -/
inductive Key where
  | name (key : String)
  | either (key other : String)
  | every (kind : Every)
deriving DecidableEq, Repr, Inhabited

/-- The keys that a row names. -/
def Key.names : Key → List String
  | .name key => [key]
  | .either key other => [key, other]
  | .every _ => []

/-- Where the text says more. -/
inductive Reference where
  | table (number : String)
  | clause (number : String)
deriving DecidableEq, Repr, Inhabited

/-- What a table says of one key. -/
structure Entry where
  key : Key
  kinds : List Kind
  needs : List Need := []
  /-- The values that the text gives a meaning. -/
  values : List Value := []
  /-- Whether it says that there are no others. -/
  isClosed : Bool := false
  items : Option Items := none
  default : Option Default := none
  /-- The tables and clauses that the text of the entry names, in its order. -/
  refers : List Reference := []
  /-- The sentences that none of these terms says whole, each by its number: the first 32 bits of the hash of its words. -/
  prose : List Nat := []
deriving Inhabited

/-- A table of entries. -/
structure Table where
  number : String
  clause : String
  entries : List Entry
  /-- The sentences below the table, by their numbers. -/
  prose : List Nat := []
deriving Inhabited

end Pdf
