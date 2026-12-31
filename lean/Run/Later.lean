import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import Run.Test262

/-!
# `lean-web-run`

The program `lean-web-run` answers as `Run.Test262` says, and has the texts that came after ES2026, such as Temporal. They have a module of
their own here, since what is made of them is in no release (spec 003 FR14, spec 007 FR12): nothing else of the library imports it.
-/

namespace Run.Later
open Ecma EcmaEngine

/-- What a profile runs: as `Run.Test262.program?`, but that every profile with Annex B has the texts that came after ES2026, too: all of
these that are here are what every engine ships and test262 asks for (spec 010 FR10). -/
def program? (p : Profile) : Except String Machine.Program :=
  match p.annexB with
  | true => Test262.withHost (Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.Next.Later.program) EcmaParse.Es2026.AnnexB.Next.Later.edition.ops Host.Test.programOfLaterTexts
  | false => Test262.program? p

end Run.Later

def main (args : List String) : IO UInt32 := Run.Test262.answerAll Run.Later.program? args
