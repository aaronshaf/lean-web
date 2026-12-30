import EcmaParse.Es2026.AnnexB.Parser
import EcmaParse.Es2026.Test

/-!
# Patterns with Annex B

The kernel runs the parser on each pattern.
-/

namespace EcmaParse.Es2026.AnnexB.PatternTest
open Ecma Ecma.Notation

/-- The kernel checks each pattern in a theorem of its own, and forgets it after that. -/
local macro "each_pattern" : tactic => `(tactic| (repeat' apply And.intro) <;> decide +kernel)

/-- The alternatives of the nonterminals `nts` that the nodes of a pattern match, in the order of the text; `none`
when the parser refuses it, and `some [0]` when it does not say. -/
def matched (mask : Nat) (nts : List Name) (src : Utf16) : Option (List Name) :=
  match edition.parse n%"Pattern" mask false src.units with
  | .ok n => some (Es2026.Test.collect (fun n => if nts.any (Nat.beq n.nonterminal) then [n.alt] else []) n)
  | .error (.syntaxError _) => none
  | .error _ => some [0]

/-- spec 015 FR1, FR9: “each alternative is considered only if previous production alternatives do not match” (§B.1.2).
`\b` is an assertion and never the letter, so nothing repeats it; a quantifier belongs to what is before it; braces
are text where they cannot repeat anything, but not when they look like a quantifier; an escape is the longest one
that there is; and `\c` without a letter is a `\`. -/
theorem pattern_order_cases :
    matched 0 [n%"Term"] u%"\\b" = some [n%"Term.5"] ∧
    matched 0 [n%"Term"] u%"\\b*" = none ∧
    matched 0 [n%"Term"] u%"(?=a)*" = some [n%"Term.4", n%"Term.7"] ∧
    matched 0 [n%"Term"] u%"(?<=a)*" = none ∧
    matched 0 [n%"Term"] u%"a{1}" = some [n%"Term.6"] ∧
    matched 0 [n%"ExtendedAtom"] u%"a{,1}" = some (List.replicate 5 n%"ExtendedAtom.9") ∧
    matched 0 [n%"ExtendedAtom"] u%"{1}" = some [n%"ExtendedAtom.8"] ∧
    matched 0 [n%"CharacterEscape"] u%"\\x4\\x41\\n\\0\\8" = some [n%"CharacterEscape.7", n%"CharacterEscape.4",
      n%"CharacterEscape.1", n%"CharacterEscape.3", n%"CharacterEscape.7"] ∧
    matched 0 [n%"ExtendedAtom"] u%"\\c\\cA" =
      some [n%"ExtendedAtom.3", n%"ExtendedAtom.9", n%"ExtendedAtom.2"] ∧
    matched 0 [n%"ClassAtomNoDash"] u%"[\\c_\\c]" =
      some [n%"ClassAtomNoDash.2", n%"ClassAtomNoDash.3", n%"ClassAtomNoDash.1"] := by
  each_pattern

/-- spec 015 FR9: `\2` refers to a group only if the pattern has as many, wherever they are, and is an octal escape
otherwise (§B.1.2). A `(` in a class, after a `\` or before `?:` begins none. -/
theorem pattern_group_cases :
    matched 0 [n%"AtomEscape"] u%"\\1(a)" = some [n%"AtomEscape.2"] ∧
    matched 0 [n%"AtomEscape"] u%"\\2(a)" = some [n%"AtomEscape.4"] ∧
    matched 0 [n%"AtomEscape"] u%"\\1[(](?:a)\\(" = some [n%"AtomEscape.4", n%"AtomEscape.4"] ∧
    matched 4 [n%"AtomEscape"] u%"(?<a>b)\\1\\k<a>" = some [n%"AtomEscape.2", n%"AtomEscape.5"] ∧
    matched 0 [n%"AtomEscape"] u%"\\k<a>" = some [n%"AtomEscape.4"] ∧
    matched 0 [n%"AtomEscape"] u%"\\1(" = none := by
  each_pattern

/-- The alternatives of a nonterminal that are there with [UnicodeMode]: their symbols, with the parameters that each nonterminal in them gets, but for [NamedCaptureGroups]. -/
def withUnicodeMode (P : Notation.Program) (nt : Name) : List (List (List Nat ⊕ (Name × List Name))) :=
  let args (as : List Arg) : List Name :=
    as.filterMap fun a => match a.mode with | .unset => none | _ => if Nat.beq a.param n%"NamedCaptureGroups" then none else some a.param
  match P.productions.find? nt with
  | some p => (p.alternatives.filter fun a => a.guards.all fun (isSet, x) => isSet || !Nat.beq x n%"UnicodeMode").map fun a =>
      a.symbols.filterMap fun s => match s.body with
        | .terminal text => some (.inl text)
        | .nonterminal x as => some (.inr (x, args as))
        | _ => none
  | none => []

/-- spec 010 FR12 (§B.1.2): "none of these extensions change the syntax of Unicode patterns recognized when parsing with the [UnicodeMode] parameter present on the goal symbol": with this
parameter each of the 23 nonterminals that have it, and no other is reached from a |Pattern| that the annex changes, has the same alternatives as in §22.2.1. What the annex adds to them there
is [NamedCaptureGroups], which only |IdentityEscape| asks for, and only without [UnicodeMode]. One more alternative of |ClassAtomNoDash| would be there by a slip
(docs/spec-issues/backslash-c-in-a-class.md). -/
theorem unicode_patterns_are_the_same :
    let names := (Ecma.Gen.Es2026.AnnexB.program.productions.toList.filter fun (_, p) => p.params.contains n%"UnicodeMode").map (·.1)
    names.length = 23 ∧ names.all (fun nt =>
      let main := withUnicodeMode Ecma.Gen.Es2026.program nt
      let annex := withUnicodeMode Ecma.Gen.Es2026.AnnexB.program nt
      annex.all main.contains && main.all annex.contains) = true ∧
    (withUnicodeMode Ecma.Gen.Es2026.AnnexB.program n%"IdentityEscape").length = 2 := by decide +kernel

/-- spec 015 FR9: a pattern with the parameter [UnicodeMode] is what it is without the annex, but its alternatives
have the numbers of the annex's productions, by which its rules go: |Atom| |Quantifier| is |Term|'s third alternative
in the main grammar. Without the parameter every code unit is a code point: “UTF-16 decoding is not applied”
(§22.2.3.3). -/
theorem pattern_mode_cases :
    matched 5 [n%"Term"] u%"a*" = some [n%"Term.2"] ∧
    Es2026.Test.matched 5 [n%"Term"] u%"a*" = some [n%"Term.3"] ∧
    matched 5 [n%"Term"] u%"]" = none ∧
    matched 5 [n%"Atom"] u%"😀" = some [n%"Atom.1"] ∧
    matched 0 [n%"ExtendedAtom"] u%"😀" = some [n%"ExtendedAtom.9", n%"ExtendedAtom.9"] := by
  each_pattern

end EcmaParse.Es2026.AnnexB.PatternTest
