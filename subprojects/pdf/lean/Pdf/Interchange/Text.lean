import Pdf.Interchange.Tables

/-!
# The text of a document (ISO 32000-2, 14.8.2 and 14.9)

What a document says, in the order in which it says it: by the elements of its tree and not by where the letters stand. The content of a
page is all that its streams paint, whether somebody can see it or not (14.8.2.4, 0x21330eb3).

Told to whoever writes files: 14.8.2.2.1: 0x9511402d, 0x2ffe39f8; 14.8.2.2.2, 0xdc553a74; 14.8.2.3, 0xc06a79f5; 14.8.2.5.1: 0x9985cd25,
0x8a7f48ee; 14.8.2.5.3, 0x96796dff; 14.8.2.6.1: 0x23950b73, 0x505a4b66, 0x41807bfd; 14.8.2.6.2: 0x5a69ee99, 0xf4b4c6f7; 14.9.2.2:
0xcf417eaf, 0xf63bd2f6; 14.9.2.4: 0x9eea12dd, 0xc5ef8fb8, 0x010a6bb4; 14.9.3, 0x5319a5ad; table 355, 0x3dcd185a.
-/

namespace Pdf

/-! ## Texts in several languages (14.9.2.4) -/

/-- The text for a language (0xd07902ba, 0x916ca104, 0xd8331004): the one with exactly its tag, then the first whose tag goes on behind it
with a hyphen, and then the one without a tag. Large and small letters are the same (14.9.2.2, 0xe3c617cd). -/
def textFor (all : List (String × String)) (language : String) : Option String :=
  let small := all.map fun (tag, text) => (tag.toLower, text)
  let wanted := language.toLower
  (small.lookup wanted) <|> ((small.find? fun (tag, _) => tag.startsWith (wanted ++ "-")).map (·.2)) <|> small.lookup ""

/-- spec 070 FR25: of texts in several languages the one is taken whose language begins with the one asked for, and else the one that says
none. -/
def languages_as_printed : Bool :=
  let all := [("en-US", "a"), ("de", "b"), ("", "c")]
  textFor all "EN" == some "a" && textFor all "de" == some "b" && textFor all "de-CH" == some "c" && textFor (all.dropLast) "en-GB" == none

#guard languages_as_printed

def Place.languageTexts (place : Place) (object : Object) : List (String × String) := match place.follow object with
  | .array items =>
    let rec go : List Object → List (String × String)
      | tag :: text :: rest => match textOf? (some (place.follow tag)), textOf? (some (place.follow text)) with
        | some tag, some text => (tag, text) :: go rest
        | _, _ => go rest
      | _ => []
    go items
  | _ => []

namespace Structure

/-! ## What the content of a page says -/

/-- A run of text with all that is said of it. -/
structure Run where
  text : String
  /-- A tag of BCP 47 (14.9.2.1: 0x2bda76fa, 0x941ba784), empty for one that nobody knows. -/
  language : String := ""
  /-- Between this and the text before it a word ends: for a description and for a word that stands for a short one (14.9.3, 0xaa41ede8;
  14.9.5, 0x63286501), and not for text that takes the place of what is painted (14.9.4: 0x747d195c, 0xa1b9ae61). -/
  isApart : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Something in the stream of a page, a form or a glyph that a tree can ask for. -/
inductive Content where
  | text (glyphs : List ShownText)
  | sequence (tag : String) (properties : Dictionary) (contents : List Content)
  | xobject (identifier : Option (Nat × Nat)) (entries : Dictionary) (contents : List Content)

/-- What marks are together in the stream, without how they look. -/
def contentsOf : (fuel : Nat) → List Mark → List Content
  | 0, _ | _, [] => []
  | fuel + 1, mark :: rest =>
    let own := match mark with
      | .object .. => []
      | .group _ _ _ marks _ => contentsOf fuel marks
      | .part (.text _ _ glyphs) _ _ => [.text glyphs]
      | .part (.content tag properties) _ marks => [.sequence tag ((properties.map (·.2)).getD []) (contentsOf fuel marks)]
      | .part (.xobject identifier entries) _ marks => [.xobject identifier entries (contentsOf fuel marks)]
      | .part (.point ..) _ _ => []
    own ++ contentsOf fuel rest

/-- The characters of a string whose letters stand in the opposite order (14.8.2.5.3: 0x54dae2c1, 0x3d47cada): each string by itself. -/
def said (isReversed : Bool) (glyphs : List ShownText) : String :=
  let all := glyphs.map fun one => one.text.getD "\uFFFD"
  String.join (if isReversed then all.reverse else all)

/-- What some properties say instead of the content they are at (14.9.3 to 14.9.5; table 355), in this order: the text itself, what it is,
and the whole word for a short one. The language of a text that says its own is that one (14.9.4, 0x35d1fdf3; 14.9.5, 0x34bcbaa3). -/
def instead? (place : Place) (entries : Dictionary) (language : String) : Option (List Run) :=
  let find (key : String) (isApart : Bool) : Option (List Run) := match (place.find? entries key).map place.follow with
    | some (.string bytes) => some ((written (characters bytes) none []).mapIdx fun i part =>
      { text := part.text, isApart := isApart && i = 0
        language := match part.language with
          | some (language, some country) => s!"{language}-{country}"
          | some (language, none) => language
          | none => language })
    | _ => none
  find "ActualText" false <|> find "Alt" true <|> find "E" true

/-- The language of some properties, or that of what they are in. Table 29, 0x0754c1a7. -/
def languageOf (place : Place) (entries : Dictionary) (around : String) : String :=
  ((place.find? entries "Lang").bind fun object => textOf? (some (place.follow object))).getD around

/-- The text of content in the order of its stream (14.8.2.5.1, 0x44089262; 14.8.2.6.2: 0x39ee6c96, 0xaf6b7705), without what is no content
(14.8.2.2) and without what a tree has by itself, which `isOwned` knows by its number. `Span` can say a language and other text (14.9.2.3,
0x6bd67b86), and nothing else does. -/
def runsOf (place : Place) (isOwned : Nat → Bool) (keepsArtifacts : Bool) : (fuel : Nat) → (language : String) → (isReversed : Bool)
    → List Content → List Run
  | 0, _, _, _ | _, _, _, [] => []
  | fuel + 1, language, isReversed, content :: rest =>
    let own := match content with
      | .text glyphs => [{ text := said isReversed glyphs, language }]
      | .xobject _ _ contents => runsOf place isOwned keepsArtifacts fuel language isReversed contents
      | .sequence tag properties contents =>
        let number := match (place.find? properties "MCID").map place.follow with | some (.integer n) => some n.toNat | _ => none
        if (tag == "Artifact" && !keepsArtifacts) || number.any isOwned then []
        else
          let isSpan := tag == "Span" || tag == "Artifact"
          let language := if isSpan then languageOf place properties language else language
          match if isSpan then instead? place properties language else none with
          | some runs => runs
          | none => runsOf place isOwned keepsArtifacts fuel language (isReversed || tag == "ReversedChars") contents
    own ++ runsOf place isOwned keepsArtifacts fuel language isReversed rest

/-- The sequence with a number, in the stream of the page or of a form in it. A form has numbers of its own, so the search does not go into
one unless it is the one that is meant. -/
def sequence? (place : Place) (stream : Option (Nat × Nat)) (number : Nat) : (fuel : Nat) → (current : Option (Nat × Nat)) → List Content
    → Option (String × Dictionary × List Content)
  | 0, _, _ | _, _, [] => none
  | fuel + 1, current, content :: rest =>
    let own := match content with
      | .text _ => none
      | .xobject identifier _ contents => if stream.isSome then sequence? place stream number fuel identifier contents else none
      | .sequence tag properties contents =>
        if current = stream && (place.find? properties "MCID").map place.follow == some (.integer number) then
          some (tag, properties, contents) else sequence? place stream number fuel current contents
    own <|> sequence? place stream number fuel current rest

/-! ## What the tree says -/

/-- What a tree is read with: the content of each page, and how the content of an annotation is read. -/
structure Pages where
  content : Nat × Nat → List Content
  /-- What the appearance of an annotation says, such as the text of a field. -/
  annotation : Nat × Nat → List Content := fun _ => []

/-- The text of an element with all that is in it (14.8.2.5.1, 0x9168f5be): what it says itself instead of its content, or its kids in their
order. The language is the one that is said nearest (14.9.2.3: 0x28558143, 0xe0e09b98). What is in an element for what is no content is left
out (table 375, 0xa3b7f0fa). -/
def Tree.runs (tree : Tree) (pages : Pages) (keepsArtifacts : Bool := false) : (fuel : Nat) → (language : String) → Element → List Run
  | 0, _, _ => []
  | fuel + 1, language, element =>
    let place := tree.place
    let language := languageOf place element.entries language
    if (tree.role element).1 == "Artifact" && !keepsArtifacts then []
    else match instead? place element.entries language with
      | some runs => runs
      | none => element.kids.flatMap fun
        | .inl kid => tree.runs pages keepsArtifacts fuel language kid
        | .inr (.sequence page stream number) =>
          match page.bind fun page => sequence? place stream number 1000 none (pages.content page) with
          | some (tag, properties, contents) =>
            runsOf place (fun other => other != number) keepsArtifacts 1000 language (tag == "ReversedChars")
            [.sequence (if tag == "Artifact" || tag == "AF" then "Span" else tag) properties contents]
          | none => []
        | .inr (.object page identifier) =>
          let entries := (place.objects[identifier]?.map Object.entries).getD []
          -- 14.9.3, 0xa983abea; 14.9.2.3, 0x6bd67b86
          match page.map pages.content with
          | some contents => match contents.findSome? fun
            | .xobject own _ inner => if own = some identifier then some inner else none
            | _ => none with
            | some inner => runsOf place (fun _ => false) keepsArtifacts 1000 language false inner
            | none => match textOf? ((place.find? entries "Contents").map place.follow) with
              | some text => [{ text, language, isApart := true }]
              | none => runsOf place (fun _ => false) keepsArtifacts 1000 language false (pages.annotation identifier)
          | none => []

/-- What a field is called for a user (14.9.3: 0x8ad964ee): by its other name, if it has one. -/
def fieldLabel (place : Place) (field : Dictionary) (name : String) : String :=
  (textOf? ((place.find? field "TU").map place.follow)).getD name

/-- One text of several runs. A soft hyphen only says that a word can be cut there (14.8.2.3), so a hyphen at the end of a line that is one
is not in it. -/
def joined (runs : List Run) : String :=
  let all := runs.foldl (init := "") fun text run =>
    let isBreak := run.isApart && !text.isEmpty && !(text.toList.getLast?.any Char.isWhitespace)
        && !(run.text.toList.head?.any Char.isWhitespace)
    text ++ (if isBreak then " " else "") ++ run.text
  String.ofList (all.toList.filter (· != '\u00AD'))

/-- All words of a document in the order of its tree (14.8.2.6.2), by white space. Where a word ends in a script without spaces is for the
languages. -/
def words (text : String) : List String := (text.split Char.isWhitespace).toStringList.filter (· != "")

/-- What is said of how to speak something (14.9.6, 0x4d7eff84; tables 354 and 355): the alphabet and the sounds, which an element inside
can say again, and the lexicons, where the first one with a word counts (0x5544837d, 0x7a133d0d). -/
structure Pronunciation where
  /-- `ipa`, `x-sampa`, `zh-Latn-pinyin`, `zh-Latn-wadegile` or another one. -/
  alphabet : String
  phoneme : Option String
  lexicons : List FileSpecification

def Tree.pronunciation (tree : Tree) (above : List Element) (element : Element) : Pronunciation :=
  let place := tree.place
  let get (one : Element) := Gen.StructureElement.get place one.entries
  { alphabet := ((element :: above).findSome? fun one => (place.find? one.entries "PhoneticAlphabet").map fun object =>
    nameIn (some (place.follow object))).getD "ipa"
    phoneme := textOf? (get element Gen.StructureElement.Phoneme)
    lexicons := match (place.find? tree.root "PronunciationLexicon").map place.follow with
      | some (.array items) => items.filterMap place.fileSpecification?
      | _ => [] }

/-- The elements that an element points to, such as its footnote (table 355, 0x520f9eb9). -/
def Tree.references (tree : Tree) (element : Element) : List (Nat × Nat) :=
  match (tree.place.find? element.entries "Ref").map tree.place.follow with
  | some (.array items) => items.filterMap tree.place.identifier?
  | _ => []

/-- The annotations and forms of a page in the order of the tree (12.5.1, 0xc2082384 of table 31), for whoever goes from one to the next. -/
def Tree.objectsInOrder (tree : Tree) : List (Nat × Nat) := tree.all.flatMap fun (element, _) => element.kids.filterMap fun
  | .inr (.object _ identifier) => some identifier
  | _ => none

end Structure

/-- The content of each page of a document, for its text. Colors say nothing here, so a device is not asked for. -/
def File.contents (file : File) (reading : Page.Reading) : Except Stop (List ((Nat × Nat) × List Structure.Content)) := do
  let pages ← match file.pages with | .ok pages => pure pages | .error fault => throw (.wrong fault)
  pages.filterMapM fun page => do
    let some box := page.mediaBox? file | return none
    let (_, _, marks) ← page.marks file reading {} box
    return some (page.identifier, Structure.contentsOf (reading.limits.depth * 1000) marks)

/-- The text of a document: by its tree where it has one, and otherwise by the streams of its pages. -/
def File.text (file : File) (reading : Page.Reading) : Except Stop (List Structure.Run) := do
  let all ← file.contents reading
  let language := (textOf? (Gen.Catalog.get file.place file.catalog Gen.Catalog.Lang)).getD ""
  match file.structure? reading.limits with
  | some tree =>
    return tree.elements.flatMap (tree.runs { content := fun page => (all.lookup page).getD [] } false (reading.limits.depth * 10) language)
  | none =>
    return all.flatMap fun (_, contents) => Structure.runsOf file.place (fun _ => false) false (reading.limits.depth
        * 1000) language false contents

end Pdf
