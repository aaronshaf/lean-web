import Ecma.Gen.Es2026.Program
import Ecma.Meta.Literal
import EcmaEngine.Model

/-!
# The part of ES2026 that creates a realm, as a literal

The definitions that InitializeHostDefinedRealm (§9.3.1) uses, lowered, and the proof that they are the ones of the whole
standard. `EcmaEngine.KernelTest` runs them. They are apart because the kernel checks a module with what it holds in memory
(spec 003 FR4).
-/

namespace EcmaEngine.KernelTest

open Ecma Machine

/-- Creating a realm parses nothing. -/
def parser : ParserOps where
  parse goal _ _ _ := .error (.unsupported goal)

/-- ES2026, for the machine. -/
def es2026 : Machine.Program := lower Ecma.Gen.Es2026.program parser

/-- A host with an ordinary global object and nothing of its own on it. -/
def host : HostOps (model .v8) where
  State := Unit
  Choice := Unit
  op := fun alg _ _ σ s =>
    match Nat.beq alg n%"HostRequiresGlobalObject" || Nat.beq alg n%"HostRequiresGlobalThis" with
    | true => .value (.bool false) σ s
    | false => match Nat.beq alg n%"HostDefineGlobalProperties" with
      | true => .value (.enum n%"unused") σ s
      | false => .stop (.unsupported alg)

/-- The algorithms that create the realm. -/
def used : List AlgId :=
  match start es2026 host n%"InitializeHostDefinedRealm" [] () with
  | .ok c => Meta.calledBy es2026 10000 c 0 []
  | .error _ => []

literal_program Es2026 := lower Ecma.Gen.Es2026.program parser for used

end EcmaEngine.KernelTest
