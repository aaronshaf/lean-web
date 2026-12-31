import Intl.Locale.Id
import Intl.Syntax.Texts

/-!
# Tests of locale identifiers

The examples of the two extensions of language tags that have a meaning here, `-u-` (RFC 6067) and `-t-` (RFC 6497), read with the grammar of UTS #35.
-/

namespace Intl.Locale

/-- An identifier in canonical syntax. -/
def written (s : String) : Option String := (Id.read Syntax.latest.core s).map fun id => id.canonicalSyntax.toString

/-- The first extension of an identifier. -/
def firstExtension (s : String) : Option Extension := (Id.read Syntax.latest.core s).bind (·.extensions.head?)

/-- Whether the grammar has a text, which is what ECMA-402 asks of a tag (§6.2.1). -/
def isTag (s : String) : Bool := Syntax.latest.core.matchesText n%"unicode_locale_id" s

/-- spec 017 FR7 (RFC 6067 §2.1): attributes stand before the first key, a key has two characters, and what follows it is its value; a key can stand alone. -/
def unicodeExtension : Bool :=
  firstExtension "de-DE-u-attr-co-phonebk" == some (.unicode ["attr"] [("co", "phonebk")]) &&
  firstExtension "de-u-co" == some (.unicode [] [("co", "")]) &&
  firstExtension "en-u-foo-bar-vt-0061-0062-ca-buddhist" == some (.unicode ["foo", "bar"] [("vt", "0061-0062"), ("ca", "buddhist")]) &&
  isTag "de-DE-u-attr-co-phonebk"

/-- spec 017 FR7 (RFC 6067 §2.1.1): small letters, attributes and keys in their order, and the subtags of a value as they are. -/
def canonicalUnicodeExtension : Bool :=
  written "de-DE-u-FOO-Bar-kn-CO-phonebk" == some "de-DE-u-bar-foo-co-phonebk-kn" && written "en-u-vt-0062-0061" == some "en-u-vt-0062-0061"

/-- spec 017 FR7 (RFC 6497 §2.1, §2.2): behind `t` the source, or fields alone, each a letter and a digit with a value. A single character begins another extension. -/
def transformedExtension : Bool :=
  let language (language : String) (script region : Option String := none) (variants : List String := []) : LanguageId :=
    { language := some language, script, region, variants }
  firstExtension "ja-t-it" == some (.transformed (some (language "it")) []) &&
  firstExtension "ja-Kana-t-it-Latn-IT-foo12" == some (.transformed (some (language "it" (some "latn") (some "it") ["foo12"])) []) &&
  firstExtension "und-Cyrl-t-und-latn-m0-ungegn-2007" == some (.transformed (some { language := none, script := some "latn", region := none, variants := [] }) [("m0", "ungegn-2007")]) &&
  firstExtension "de-t-m0-xxx-v21a-2007" == some (.transformed none [("m0", "xxx-v21a-2007")]) &&
  ["ja-t-i-ami", "ja-t", "ja-t-m0"].all (!isTag ·) && isTag "ja-t-it-m0-xxx-v21a"

/-- spec 017 FR7 (RFC 6497 §2.3): small letters, fields by their names, and the subtags of a field as they are. -/
def canonicalTransformedExtension : Bool :=
  written "ja-T-IT-X0-FOO-M0-UNGEGN-2007" == some "ja-t-it-m0-ungegn-2007-x0-foo"

#guard unicodeExtension
#guard canonicalUnicodeExtension
#guard transformedExtension
#guard canonicalTransformedExtension

end Intl.Locale
