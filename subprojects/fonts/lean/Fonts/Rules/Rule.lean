import Fonts.Sfnt

/-!
# What a font has to be

Readers take every font that has a meaning. The texts ask more of the ones who make fonts. Each such rule is here a question to a font, with the
sentence that asks it, so that a font can be told which ones it breaks.
-/

namespace Fonts.Rules

/-- Whether a rule is one that a font must hold or one that it should. -/
inductive Strength where
  | must | should
deriving DecidableEq, Repr, Inhabited

/-- One rule: the sentence of the specification, and whether a font holds it. `none` says that it is not about this font. -/
structure Rule where
  /-- The text or its page, the section, and the number of the sentence there. -/
  source : String
  strength : Strength := .must
  holds? : Font → Read (Option Bool)

/-- A rule about a table, or a part of one, that a font can be without. -/
def Rule.about {α : Type} (part : Font → Read (Option α)) (source : String) (holds : Font → α → Read Bool) (strength : Strength := .must) : Rule where
  source
  strength
  holds? f := do (← part f).mapM (holds f)

/-- What a font says of a rule: that it holds it, that it breaks it, that it has nothing to do with it, or why that cannot be read. -/
inductive Verdict where
  | holds | broken | none
  | unreadable (why : Fault)
deriving DecidableEq, Repr, Inhabited

def Rule.verdict (r : Rule) (f : Font) : Verdict := match r.holds? f with
  | .ok (some true) => .holds
  | .ok (some false) => .broken
  | .ok none => .none
  | .error why => .unreadable why

/-- Whether no two of some values are the same. -/
def isDistinct {α : Type} [BEq α] : List α → Bool
  | a :: rest => !rest.contains a && isDistinct rest
  | [] => true

end Fonts.Rules
