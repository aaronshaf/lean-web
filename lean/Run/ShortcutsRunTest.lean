import Run.ShortcutsAnnexBTest
import Run.ShortcutsEs2026Test
import Run.ShortcutsIntlTest
import Run.ShortcutsLaterTest

/-!
# Whatever runs has the steps that comparisons and shortcuts stand for

For every profile, from what is proved of each text that one can run (`ShortcutsTest`). -/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open EcmaEngine.ComparisonCorrect (HasThem)
open EcmaEngine.ShortcutCorrect (HasShortcuts)

set_option maxRecDepth 100000

theorem of_linked {es : Notation.Program} {parser : ParserOps} {P : Machine.Program} (h : (linkedParts es parser).map (fun p => (p.1, p.2.1, p.2.2.head?)) = some (partsOf Es2026, Es2026.def? n%"NewDeclarativeEnvironment", some none))
    (hp : Test262.withHost es parser = .ok P) : HasThem P ∧ HasShortcuts P := by
  unfold linkedParts at h
  rw [hp] at h
  have h := Option.some.inj h
  exact of_parts (later := false) (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- spec 011 FR4, spec 002 FR3: whatever profile runs, with the texts after ES2026 and ECMA-402 and without them, the program has the steps of the texts for the comparisons
that are expressions and for what a shortcut has in one step. So `gives_compared` and `answers_are_the_steps` hold of everything that runs. -/
theorem what_runs_has_the_steps (x : Profile) (P : Machine.Program) (h : Later.program? x = .ok P ∨ Test262.program? x = .ok P ∨ Later.programWithIntl? x = .ok P) :
    HasThem P ∧ HasShortcuts P := by
  have old : Test262.program? x = .ok P → HasThem P ∧ HasShortcuts P := by
    intro h
    unfold Test262.program? at h
    split at h
    · exact of_linked (in_all_zones (true_ := fun parts => parts.map (fun p => (p.1, p.2.1, p.2.2.head?)) = _) (withAnnexB _) (withAnnexB_with_zones _) _) h
    · exact of_linked (in_all_zones (true_ := fun parts => parts.map (fun p => (p.1, p.2.1, p.2.2.head?)) = _) (published _) (published_with_zones _) _) h
  rcases h with h | h | h
  · unfold Later.program? at h
    split at h
    · have parts := in_all_zones (true_ := fun parts => parts = _) (withLaterTexts EcmaParse.Es2026.AnnexB.Next.Later.edition.ops) (withLaterTexts_with_zones _) x.timeZones
      unfold linkedParts at parts
      rw [h] at parts
      have parts := Option.some.inj parts
      exact of_parts (later := true) (congrArg Prod.fst parts) (congrArg Prod.snd parts)
    · exact old h
  · exact old h
  · have parts := in_all_zones (true_ := fun parts => parts = _) (withIntl EcmaParse.Es2026.AnnexB.Next.Later.edition.ops) (withIntl_with_zones _) x.timeZones
    unfold linkedParts at parts
    unfold Later.programWithIntl? at h
    rw [h] at parts
    have parts := Option.some.inj parts
    exact of_parts (later := true) (congrArg Prod.fst parts) (congrArg Prod.snd parts)


end Run.ShortcutsTest
