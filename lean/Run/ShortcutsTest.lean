import EcmaEngine.ComparisonCorrect
import EcmaEngine.ShortcutCorrect
import Run.Later

/-!
# What runs has the steps that comparisons and shortcuts stand for

`gives_compared` and `answers_are_the_steps` speak of programs that have some algorithms as ES2026 has them, and lowering goes by the names of these
algorithms alone. Annex B or a later text can amend one, and a host brings algorithms of its own. So here each program is looked at that the runner makes, as it is
linked and lowered: a text that changes one of these algorithms does not build until something is proved of the new one.
-/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open EcmaEngine.ComparisonCorrect (HasThem)
open EcmaEngine.ShortcutCorrect (HasNames HasShortcuts operations alternatives rulesAt)
open EcmaEngine.ShortcutCorrect.Dates (HasDates)

/-- What the proofs speak of: the definitions of the algorithms, and the rules of the operations. -/
def partsOf (P : Machine.Program) : List (Option Machine.Def) × List (List (Option (Option (List Machine.Rule) × Option Machine.Rule))) :=
  ((comparing ++ naming ++ tailing).map P.def?, operations.map fun op => alternatives.map (rulesAt P op))

/-- The definitions of the algorithms about dates. -/
def datesOf (P : Machine.Program) : List (Option Machine.Def) := dating.map P.def?

/-- The same of what linking and lowering give, whatever the parser, with the test host that a program has. -/
def linkedParts (es : Notation.Program) (parser : ParserOps) (host := Host.Test.program) :=
  (Test262.withHost es parser host).toOption.map fun P => (partsOf P, datesOf P)

/-- The dates of a program are those of the texts after ES2026, or it has none. -/
def datesFit (later : Bool) (dates : List (Option Machine.Def)) : Prop := if later then dates = datesOf Later else dates.head? = some none

theorem of_parts {P : Machine.Program} {later : Bool} (h : partsOf P = partsOf Es2026) (hd : datesFit later (datesOf P)) : HasThem P ∧ HasShortcuts P := by
  have steps := List.map_inj_left.1 (show (comparing ++ naming ++ tailing).map P.def? = (comparing ++ naming ++ tailing).map Es2026.def? from congrArg Prod.fst h)
  have rules := List.map_inj_left.1 (show operations.map (fun op => alternatives.map (rulesAt P op)) =
    operations.map (fun op => alternatives.map (rulesAt Es2026 op)) from congrArg Prod.snd h)
  refine ⟨fun a ha => steps a (List.mem_append_left _ (List.mem_append_left _ ha)), ⟨fun a ha => ?_, fun op ho alt ha => List.map_inj_left.1 (rules op ho) alt ha⟩, fun a ha => ?_, fun there => ?_⟩
  · rw [ShortcutCorrect.def?_plain, steps a (List.mem_append_left _ (List.mem_append_right _ ha))]
  · rw [ShortcutCorrect.def?_plain, steps a (List.mem_append_right _ ha)]
  · cases later with
    | true => exact fun a ha => by rw [ShortcutCorrect.def?_plain, List.map_inj_left.1 (show dating.map P.def? = dating.map Later.def? from hd) a ha]
    | false => exact absurd (Option.some.inj (show some (P.def? n%"CalendarDateUntil") = some none from hd)) there

set_option maxRecDepth 100000

open Test262 (inZones)
open Intl.Zones (withZones)

/-- A program is the one of its text, or what an implementation with more time zones than UTC leaves of it. -/
theorem in_zones (es : Notation.Program) (zones : TimeZones) : inZones zones es = es ∨ inZones zones es = withZones es := by
  cases zones <;> simp [inZones]

/-- What is true of the parts of both is true of a program with any time zones. -/
theorem in_all_zones {es host : Notation.Program} {parser : ParserOps} {true_ : Option (_ × _) → Prop} (alone : true_ (linkedParts es parser host))
    (more : true_ (linkedParts (withZones es) parser host)) (zones : TimeZones) : true_ (linkedParts (inZones zones es) parser host) := by
  rcases in_zones es zones with h | h <;> rw [h] <;> assumption

theorem published (parser : ParserOps) : (linkedParts Ecma.Gen.Es2026.program parser).map (fun p => (p.1, p.2.head?)) = some (partsOf Es2026, some none) := rfl

theorem published_with_zones (parser : ParserOps) :
    (linkedParts (withZones Ecma.Gen.Es2026.program) parser).map (fun p => (p.1, p.2.head?)) = some (partsOf Es2026, some none) := rfl

theorem withAnnexB (parser : ParserOps) : (linkedParts Ecma.Gen.Es2026.AnnexB.program parser).map (fun p => (p.1, p.2.head?)) = some (partsOf Es2026, some none) := rfl

theorem withAnnexB_with_zones (parser : ParserOps) :
    (linkedParts (withZones Ecma.Gen.Es2026.AnnexB.program) parser).map (fun p => (p.1, p.2.head?)) = some (partsOf Es2026, some none) := rfl

theorem withLaterTexts (parser : ParserOps) :
    linkedParts Ecma.Gen.Es2026.AnnexB.Next.Later.program parser Host.Test.programWithText = some (partsOf Es2026, datesOf Later) := rfl

theorem withLaterTexts_with_zones (parser : ParserOps) :
    linkedParts (withZones Ecma.Gen.Es2026.AnnexB.Next.Later.program) parser Host.Test.programWithText = some (partsOf Es2026, datesOf Later) := rfl

theorem of_linked {es : Notation.Program} {parser : ParserOps} {P : Machine.Program} (h : (linkedParts es parser).map (fun p => (p.1, p.2.head?)) = some (partsOf Es2026, some none))
    (hp : Test262.withHost es parser = .ok P) : HasThem P ∧ HasShortcuts P := by
  unfold linkedParts at h
  rw [hp] at h
  have h := Option.some.inj h
  exact of_parts (later := false) (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- spec 011 FR4, spec 002 FR3: whatever profile runs, with the texts after ES2026 and without them, the program has the steps of the texts for the comparisons
that are expressions and for what a shortcut has in one step. So `gives_compared` and `answers_are_the_steps` hold of everything that runs. -/
theorem what_runs_has_the_steps (x : Profile) (P : Machine.Program) (h : Later.program? x = .ok P ∨ Test262.program? x = .ok P) :
    HasThem P ∧ HasShortcuts P := by
  have old : Test262.program? x = .ok P → HasThem P ∧ HasShortcuts P := by
    intro h
    unfold Test262.program? at h
    split at h
    · exact of_linked (in_all_zones (true_ := fun parts => parts.map (fun p => (p.1, p.2.head?)) = _) (withAnnexB _) (withAnnexB_with_zones _) _) h
    · exact of_linked (in_all_zones (true_ := fun parts => parts.map (fun p => (p.1, p.2.head?)) = _) (published _) (published_with_zones _) _) h
  rcases h with h | h
  · unfold Later.program? at h
    split at h
    · have parts := in_all_zones (true_ := fun parts => parts = _) (withLaterTexts EcmaParse.Es2026.AnnexB.Next.Later.edition.ops) (withLaterTexts_with_zones _) x.timeZones
      unfold linkedParts at parts
      rw [h] at parts
      have parts := Option.some.inj parts
      exact of_parts (later := true) (congrArg Prod.fst parts) (congrArg Prod.snd parts)
    · exact old h
  · exact old h

/-- How many instructions a definition has. -/
def lengthOf : Machine.Def → Nat
  | .proc q => q.code.size
  | .host => 0

/-- An algorithm with one more assertion at its start, as a later text could have it. -/
def amend (a : Notation.Alg) : Notation.Alg :=
  match a.body with
  | .steps ds => { a with body := .steps (.assert 0 (.not (.is (.lit .null) (.lit .undefined))) :: ds) }
  | _ => a

/-- ES2026 with that in CodePointsToString (§11.1.2). -/
def amended : Notation.Program :=
  let algs := Ecma.Gen.Es2026.program.algs.modify amend n%"CodePointsToString"
  { Ecma.Gen.Es2026.program with algs }

theorem amended_length : (Test262.withHost amended KernelTest.parser).toOption.map (fun P => (P.def? n%"CodePointsToString").map lengthOf) = some (some 8) ∧
    (Es2026.def? n%"CodePointsToString").map lengthOf = some 7 := ⟨rfl, rfl⟩

/-- spec 011 FR4, spec 005 FR13: when a text amends one of these algorithms, the program doesn't have the steps that the proof speaks of. So
`what_runs_has_the_steps` is false for it, and the build says so. -/
theorem an_amendment_is_noticed (P : Machine.Program) (h : Test262.withHost amended KernelTest.parser = .ok P) : ¬HasNames P.plain := by
  intro has
  have steps := has.steps n%"CodePointsToString" (by decide)
  have long := amended_length.1
  rw [h] at long
  rw [ShortcutCorrect.def?_plain] at steps
  have same : ∀ d : Option Machine.Def, (d.map Machine.Def.plain).map lengthOf = d.map lengthOf := by
    intro d; cases d with
    | none => rfl
    | some d => cases d <;> rfl
  have := congrArg (Option.map lengthOf) steps
  rw [same, same, amended_length.2] at this
  rw [show (P.def? n%"CodePointsToString").map lengthOf = some 8 from Option.some.inj long] at this
  cases this

end Run.ShortcutsTest
