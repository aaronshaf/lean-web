import Fonts.Woff.Xml
import Fonts.Bytes

/-!
# The metadata of a WOFF file

What somebody can be told about a font (WOFF 1.0 §7; WOFF 2.0 §6 is the same): the elements that there are, which attributes and children each has, and which of several texts
in different languages is shown. Metadata that is not as it should be counts as not there, and no metadata changes how a font looks.
-/

namespace Fonts.Woff

/-- The names of the types of media for these files: `font/woff` took the place of `application/font-woff` (WOFF 1.0, Appendix B and its errata; WOFF 2.0, Appendix A). -/
def mediaTypes : List (String × Nat) := [("font/woff", 1), ("application/font-woff", 1), ("font/woff2", 2)]

/-- What `format()` calls these files in a rule for a font (WOFF 2.0, Appendix A, "@font-face Format"; for the first, CSS Fonts 4 §4.3.2). -/
def faceFormats : List (String × Nat) := [("woff", 1), ("woff2", 2)]

namespace Metadata

open Xml

/-- How many children of a name an element can have. -/
inductive Count where
  | any | atMostOne | atLeastOne
deriving DecidableEq, Repr

def Count.allows : Count → Nat → Bool
  | .any, _ => true
  | .atMostOne, n => n ≤ 1
  | .atLeastOne, n => n ≥ 1

/-- An element of the metadata: the attributes that it has to have, those that it can have, its children with their number, and whether there are characters between them. -/
structure Rule where
  name : String
  required : List String := []
  optional : List String := []
  children : List (String × Count) := []
  hasText : Bool := false
deriving Repr

/-- The direction and the tokens that most elements can have. -/
private def look : List String := ["dir", "class"]
/-- The two ways to write the language of a text: in the namespace of XML, and without it in older files. -/
private def language : List String := ["xml:lang", "lang"]

/-- The elements with a table each (§7). -/
def schema : List Rule := [
  { name := "metadata", required := ["version"], children := [("uniqueid", .atMostOne), ("vendor", .atMostOne), ("credits", .atMostOne), ("description", .atMostOne),
      ("license", .atMostOne), ("copyright", .atMostOne), ("trademark", .atMostOne), ("licensee", .atMostOne), ("extension", .any)] },
  { name := "uniqueid", required := ["id"] },
  { name := "vendor", required := ["name"], optional := "url" :: look },
  { name := "credits", children := [("credit", .atLeastOne)] },
  { name := "credit", required := ["name"], optional := ["url", "role"] ++ look },
  { name := "description", optional := ["url"], children := [("text", .atLeastOne)] },
  { name := "license", optional := ["url", "id"], children := [("text", .any)] },
  { name := "copyright", children := [("text", .atLeastOne)] },
  { name := "trademark", children := [("text", .atLeastOne)] },
  { name := "licensee", required := ["name"], optional := look },
  { name := "extension", optional := ["id"], children := [("name", .any), ("item", .atLeastOne)] },
  { name := "item", optional := ["id"], children := [("name", .atLeastOne), ("value", .atLeastOne)] },
  { name := "name", optional := language ++ look, hasText := true },
  { name := "value", optional := language ++ look, hasText := true },
  { name := "text", optional := language ++ look, children := [("div", .any), ("span", .any)], hasText := true },
  { name := "div", optional := look, children := [("div", .any), ("span", .any)], hasText := true },
  { name := "span", optional := look, children := [("span", .any)], hasText := true }]

/-- An element that is not as its rule says, or that there is none for, makes all of the metadata invalid (§7); but an item without a name or a value is only left out, as the text says
of it (`shown`). There is one version of the format, 1.0. An attribute that its element doesn't have is one too many, in whatever namespace, and the declaration of a prefix is none: `xmlns` with an
address would make other elements of these. The fuel is how deep elements can be. -/
def check : (fuel : Nat) → Node → Bool
  | 0, _ => false
  | _, .text _ => true
  | fuel + 1, .element name attributes children => (schema.find? (·.name = name)).any fun r =>
    let isDeclaration (a v : String) : Bool := a.startsWith "xmlns:" || (a = "xmlns" && v.isEmpty)
    let names := (attributes.filter fun (a, v) => !isDeclaration a v).map (·.1)
    let count (n : String) : Nat := (children.filter fun
      | .element own _ _ => own = n
      | .text _ => false).length
    r.required.all names.contains && names.all (fun a => r.required.contains a || r.optional.contains a) &&
      (name = "item" || r.children.all fun (n, c) => c.allows (count n)) &&
      ((attributes.find? (·.1 = "dir")).all fun (_, v) => v = "ltr" || v = "rtl") && (name ≠ "metadata" || (attributes.lookup "version") = some "1.0") &&
      children.attach.all fun ⟨c, _⟩ => match c with
        | .text t => r.hasText || t.all isSpace
        | .element n _ _ => (r.children.any (·.1 = n)) && check fuel c

/-- The metadata of some bytes: in UTF-8, well-formed, and by the schema. -/
def read (data : ByteArray) : Option Node := do
  let node ← document? (← String.fromUTF8? data)
  let .element "metadata" _ _ := node | none
  if check 10000 node then some node else none

/-! ## What is shown -/

/-- The language of a text: `xml:lang`, or `lang` in an older file (§7). -/
def languageOf : Node → Option String
  | .element _ attributes _ => ((attributes.find? (·.1 = "xml:lang")).orElse fun _ => attributes.find? (·.1 = "lang")).map (·.2)
  | .text _ => none

/-- What is looked for in the place of a language that somebody wants, one after the other, by the lookup of BCP 47 (RFC 4647 §3.4): the tag itself, and then without its last part each
time. A part of one character goes together with the one behind it. "*" says nothing, and is skipped. All of it is in small letters, since tags are the same in both. -/
def ranges (wanted : String) : List String :=
  let parts := (wanted.toLower.splitOn "-").reverse
  if parts.getLast? = some "*" then [] else go parts.length parts
where go : Nat → List String → List String
  | 0, _ | _, [] => []
  | fuel + 1, all => "-".intercalate all.reverse :: go fuel (all.tail.dropWhile (·.length = 1))

/-- Which of some texts is shown (`conform-langselect`): one in the language that somebody prefers, or else in one of those that they accept, in their order; then the first without a language, and
last the first of all, which is what the maker of the font wants to be shown then. Each language is looked up by BCP 47, so for `en-US` a text in `en` is found, and for `en` none in `en-US`. -/
def choose (preferred : List String) (all : List Node) : Option Node :=
  let named (range : String) : Option Node := all.find? fun n => (languageOf n).any (·.toLower = range)
  (preferred.findSome? fun wanted => (ranges wanted).findSome? named).orElse fun _ =>
    (all.find? fun n => (languageOf n).isNone).orElse fun _ => all.head?

/-- The elements with a name in an element. -/
def childrenOf (name : String) : Node → List Node
  | .element _ _ children => children.filter fun
    | .element own _ _ => own = name
    | .text _ => false
  | .text _ => []

/-- The characters of an element without its marks. -/
def textOf : (fuel : Nat) → Node → String
  | 0, _ => ""
  | _, .text t => t
  | fuel + 1, .element _ _ children => String.join (children.map (textOf fuel))

/-- What an extension says, for somebody who prefers some languages (§7, "extension element"): its name, if it has one, and each of its items with its name and its value. An item without one of the two is
left out. -/
def shown (preferred : List String) (extension : Node) : Option String × List (String × String) :=
  let one (n : Node) (name : String) : Option String := (choose preferred (childrenOf name n)).map (textOf 10000)
  (one extension "name", (childrenOf "item" extension).filterMap fun item => do return (← one item "name", ← one item "value"))

/-- What somebody is told about a font under the name of an element (§7): what the metadata has, in a text or in the attribute `name` or `id`, and what the table `name` of the font has only
where the element isn't there. -/
def told (preferred : List String) (metadata? : Option Node) (element : String) (ofNames : Option String) : Option String :=
  match metadata?.bind fun m => (childrenOf element m).head? with
  | none => ofNames
  | some e => ((choose preferred (childrenOf "text" e)).map (textOf 10000)).orElse fun _ => match e with
    | .element _ attributes _ => (attributes.lookup "name").orElse fun _ => attributes.lookup "id"
    | .text _ => none

end Metadata

end Fonts.Woff
