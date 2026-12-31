import Run.Later

/-!
# Which profiles run the texts that came after ES2026, and what these leave to a host
-/

namespace Run.LaterTest
open Ecma EcmaEngine

/-- Whether a property has this key. -/
def isOf (key : Notation.PropKey) : Notation.PropertyDef → Bool
  | .data k .. | .accessor k .. => k == key
  | .only _ _ p => isOf key p

/-- Whether the global object of a program has a property. -/
def has (key : Notation.PropKey) (P : Except String Machine.Program) : Option Bool :=
  P.toOption.map fun P => P.globals.any (isOf key)

/-- spec 010 FR10, spec 012 FR9: the runner has what came after ES2026 in every profile but `strict-spec`, and `Run.Test262.program?`, which is
made without these texts, has it in none. -/
theorem later_texts_by_profile :
    (Profile.all.filter fun x => has (.string u%"Temporal") (Later.program? x.2) != some true).map (·.1) = ["strict-spec"] ∧
      Profile.all.all (fun x => has (.string u%"Temporal") (Test262.program? x.2) == some false &&
        has (.string u%"Array") (Test262.program? x.2) == some true) = true := by
  decide +kernel

/-- spec 017 FR5, FR9, spec 012 FR8: there is an object `Intl` with the locale data, which `lean-web-run` is given with `--locales`, and not without them. Each operation that the implementation answers in the
place of steps is one of the program. -/
theorem intl_comes_with_the_locale_data :
    has (.string u%"Intl") (Later.programWithIntl? .test262) = some true ∧ has (.string u%"Temporal") (Later.programWithIntl? .test262) = some true ∧
      Profile.all.all (fun x => has (.string u%"Intl") (Later.program? x.2) == some false) = true ∧
      (Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program.algs.find? n%"AvailableNamedTimeZoneIdentifiers").isSome = true := by
  decide +kernel

/-- The operations of a program that have steps for what a host does by default. -/
def withDefaults (p : Notation.Program) : List Name :=
  p.algs.toList.filterMap fun (id, alg) => match alg.body with
    | .hostDefault _ => some id
    | _ => none

/-- spec 014 FR1, spec 011 FR4: two later texts bring a default of their own, and here, too, the default steps of an operation run exactly where the
environment has no hook for it. `Host.TypesTest` says the same of the programs without these texts. -/
theorem defaults_leave_the_hooks_to_the_host :
    let ours := withDefaults Ecma.Gen.Es2026.AnnexB.Next.Later.program
    let before := withDefaults Ecma.Gen.Es2026.AnnexB.program
    ours.all (fun id => Lower.answered.any (id.beq ·) == Host.Hooks.names.any (id.beq ·)) = true ∧
      ours.filter (fun id => !before.any (id.beq ·)) = [n%"HostEnsureCanCompileStrings", n%"HostSystemUTCEpochNanoseconds", n%"HostGetModuleSourceModuleRecord"] := by
  decide +kernel

end Run.LaterTest
