import Ecma.Machine.Prim.Text
import Unicode.Idna.Processing

/-!
# The domains of URLs

The URL Standard runs Unicode's ToASCII and ToUnicode (UTS #46 §4.2, §4.3) on every domain (URL §3.3, domain parser ToASCII and domain to Unicode). The sub-project `unicode` has them; here are their
arguments and results as the steps of the standard write them: a String is a list of code units, and an error is ~failure~, for no step asks which one.
-/

namespace Web.Domains

open Unicode (reference)
open Unicode.Idna (Flags)

/-- The code units of a text. -/
def unitsOf (text : List Nat) : List Nat := text.flatMap Ecma.Utf16.unitsOfCodePoint

/-- ToASCII of a String, or `none` for a failure. -/
def toAscii (flags : Flags) (domain : List Nat) : Option (List Nat) :=
  match Unicode.Idna.toAscii reference flags (Ecma.Machine.Prim.codePointsOf domain) with
  | .ok d => some (unitsOf d)
  | .error _ => none

/-- ToUnicode of a String, or `none` where an error was recorded. -/
def toUnicode (flags : Flags) (domain : List Nat) : Option (List Nat) :=
  match Unicode.Idna.toUnicode reference flags (Ecma.Machine.Prim.codePointsOf domain) with
  | { domain, errors := [] } => some (unitsOf domain)
  | _ => none

end Web.Domains
