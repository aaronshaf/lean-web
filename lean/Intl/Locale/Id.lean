import Intl.Syntax.Accepts
import Intl.Text

/-!
# Locale identifiers

A Unicode locale identifier taken apart into its fields, and put together again in canonical syntax (UTS #35 Part 1,
`#Unicode_locale_identifier`; Annex C, definitions 1 and 5). What a subtag can be is asked of the grammar of the text.
-/

namespace Intl.Locale

open Ecma (Name)
open Syntax (Grammar)

/-- A languageId as fields with their values, where `und` is no value (Annex C, definition 1). -/
structure LanguageId where
  language : Option String := none
  script : Option String := none
  region : Option String := none
  /-- In alphabetical order. -/
  variants : List String := []
deriving DecidableEq, Repr, Inhabited

/-- An extension: its singleton and what stands behind it. -/
inductive Extension where
  /-- `-u-`: the attributes, and each key with its value, whose subtags are joined with `-`; `""` where there is none. -/
  | unicode (attributes : List String) (fields : List (String × String))
  /-- `-t-`: the language, and each key with its value. -/
  | transformed (language : Option LanguageId) (fields : List (String × String))
  | other (singleton : String) (subtags : List String)
deriving DecidableEq, Repr

/-- A locale identifier. -/
structure Id where
  language : LanguageId
  extensions : List Extension := []
  /-- What is behind `-x-`; nothing where there is no private use. -/
  privateUse : List String := []
deriving DecidableEq, Repr, Inhabited

/-! ## Taking one apart -/

/-- Is a subtag what a production of the grammar says? -/
def isA (g : Grammar) (n : Name) (subtag : String) : Bool := g.matchesText n subtag

/-- The field that comes next, if the next subtag can be one. -/
def field (g : Grammar) (n : Name) : List String → Option String × List String
  | s :: rest => if isA g n s then (some s, rest) else (none, s :: rest)
  | [] => (none, [])

/-- The subtags of a languageId at the beginning of a list, in the case of the list, and those behind it. `none` when it does not begin with a
language, and then not with a script either. -/
def takeLanguage (g : Grammar) (subtags : List String) : Option (LanguageId × List String) :=
  let (language, rest) := field g n%"unicode_language_subtag" subtags
  let (script, rest) := field g n%"unicode_script_subtag" rest
  if language.isNone && script.isNone then none
  else
    let (region, rest) := field g n%"unicode_region_subtag" rest
    let variants := rest.takeWhile (isA g n%"unicode_variant_subtag")
    some ({ language := language.filter (· != "und"), script, region, variants := variants.mergeSort }, rest.drop variants.length)

/-- A languageId and what stands behind it at the beginning of an identifier. `root` stands there alone and says that no language is given, as `und` does. -/
def takeLanguageId (g : Grammar) : List String → Option (LanguageId × List String)
  | "root" :: rest => some ({}, rest)
  | subtags => takeLanguage g subtags

/-- A languageId and nothing else; `none` for a text that is not one, such as `i-mingo`. -/
def LanguageId.read (g : Grammar) (s : String) : Option LanguageId :=
  match takeLanguageId g (s.splitOn "-") with
  | some (id, []) => some id
  | _ => none

/-- Keys with their values: a key is followed by the subtags of its value, up to the next key. -/
def takeFields (isKey : String → Bool) : List String → List (String × String)
  | [] => []
  | s :: rest =>
    if isKey s then
      let value := rest.takeWhile fun s => !isKey s
      (s, "-".intercalate value) :: takeFields isKey (rest.drop value.length)
    else takeFields isKey rest
termination_by subtags => subtags.length

/-- An extension from its singleton and the subtags behind it. -/
def Extension.read (g : Grammar) (singleton : String) (subtags : List String) : Extension :=
  if singleton == "u" then
    let attributes := subtags.takeWhile (isA g n%"uattribute")
    .unicode attributes (takeFields (isA g n%"ukey") (subtags.drop attributes.length))
  else if singleton == "t" then
    match takeLanguage g subtags with
    | some (language, rest) => .transformed (some language) (takeFields (isA g n%"tkey") rest)
    | none => .transformed none (takeFields (isA g n%"tkey") subtags)
  else .other singleton subtags

/-- The extensions and the private use in a list of subtags that begins with a singleton. -/
def takeExtensions (g : Grammar) : List String → List Extension × List String
  | [] => ([], [])
  | "x" :: rest => ([], rest)
  | singleton :: rest =>
    let own := rest.takeWhile fun s => s.length != 1
    let (extensions, privateUse) := takeExtensions g (rest.drop own.length)
    (.read g singleton own :: extensions, privateUse)
termination_by subtags => subtags.length

/-- A text that is a Unicode locale identifier (`unicode_locale_id`), taken apart. Its case does not matter; `none` when it does not begin with a
languageId. -/
def Id.read (g : Grammar) (s : String) : Option Id :=
  match takeLanguageId g ((replaceAll s.toLower "_" "-").splitOn "-") with
  | none => none
  | some (language, rest) =>
    let (extensions, privateUse) := takeExtensions g rest
    some { language, extensions, privateUse }

/-- Whether a tag has the syntax that the text keeps for older data alone (`#BCP_47_Conformance`): `_` between its subtags, `root` for no language, or a script at its beginning. ECMA-402 takes no such tag
(§6.2.1). -/
def usesOldSyntax (g : Grammar) (s : String) : Bool := s.toList.contains '_' || !isA g n%"unicode_language_subtag" ((s.splitOn "-").headD "")

/-! ## Canonical syntax (Annex C, definition 5) -/

/-- Puts keys into alphabetical order. Two values of one key keep their order: ECMA-402 lets a tag have both, and takes the first. -/
def sortFields (fields : List (String × String)) : List (String × String) := fields.mergeSort fun a b => a.1 ≤ b.1

def Extension.singleton : Extension → String
  | .unicode .. => "u"
  | .transformed .. => "t"
  | .other s _ => s

/-- An extension with its parts in their order, and without a value `true` of `-u-`. -/
def Extension.canonicalSyntax : Extension → Extension
  | .unicode attributes fields =>
    .unicode attributes.mergeSort ((sortFields fields).map fun (key, value) => (key, if value == "true" then "" else value))
  | .transformed language fields => .transformed language (sortFields fields)
  | .other singleton subtags => .other singleton subtags

/-- An identifier with everything in its order. Its fields have no case of their own: `Id.toString` writes them in theirs. -/
def Id.canonicalSyntax (id : Id) : Id :=
  { id with extensions := (id.extensions.map (·.canonicalSyntax)).mergeSort fun a b => a.singleton ≤ b.singleton }

/-- A script in title case. -/
def titleCase (s : String) : String := s.toLower.capitalize

/-- The subtags of a languageId, as they are written at the beginning of an identifier. -/
def LanguageId.subtags (id : LanguageId) : List String :=
  id.language.getD "und" :: (id.script.map titleCase).toList ++ (id.region.map (·.toUpper)).toList ++ id.variants

def LanguageId.toString (id : LanguageId) : String := "-".intercalate id.subtags

/-- The subtags of keys with their values. -/
def fieldSubtags (fields : List (String × String)) : List String :=
  fields.flatMap fun (key, value) => if value == "" then [key] else [key, value]

def Extension.subtags : Extension → List String
  | .unicode attributes fields => "u" :: attributes ++ fieldSubtags fields
  -- The case of a script or a region is only another one at the beginning of an identifier.
  | .transformed language fields => "t" :: (language.map fun l => l.subtags.map (·.toLower)).getD [] ++ fieldSubtags fields
  | .other singleton subtags => singleton :: subtags

def Id.toString (id : Id) : String :=
  "-".intercalate (id.language.subtags ++ id.extensions.flatMap (·.subtags) ++ if id.privateUse.isEmpty then [] else "x" :: id.privateUse)

instance : ToString LanguageId := ⟨LanguageId.toString⟩
instance : ToString Id := ⟨Id.toString⟩

end Intl.Locale
