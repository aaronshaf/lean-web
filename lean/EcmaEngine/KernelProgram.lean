import Ecma.Gen.Es2026.Program
import Ecma.Meta.Literal
import EcmaEngine.Model

/-!
# Parts of ES2026 as literals

The definitions that InitializeHostDefinedRealm (§9.3.1) uses, and those that compare two values (§7.2), lowered, and the proof that they are the
ones of the whole standard. `EcmaEngine.KernelTest` and `EcmaEngine.ComparisonCorrect` run them. They are apart because the kernel checks a module with what it holds in memory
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

/-- The operations of §7.2 that compare two values, and those of the types that they call (`EcmaEngine.ComparisonCorrect`). -/
def comparing : List AlgId := [n%"SameType", n%"SameValue", n%"SameValueZero", n%"IsStrictlyEqual", n%"SameValueNonNumber", n%"Number::sameValue",
  n%"Number::sameValueZero", n%"Number::equal", n%"BigInt::equal"]

/-- What finds the name that an identifier is (§13.1.2), with what that calls (`EcmaEngine.NameCorrect`). -/
def naming : List AlgId := [n%"StringValue@Identifier.1", n%"StringValue@IdentifierName.1", n%"IdentifierCodePoints@IdentifierName.1",
  n%"IdentifierCodePoints@IdentifierName.2", n%"IdentifierCodePoint@IdentifierStart.1", n%"IdentifierCodePoint@IdentifierPart.1",
  n%"IdentifierCodePoint@UnicodeEscapeSequence.1", n%"IdentifierCodePoint@UnicodeEscapeSequence.2", n%"CodePointsToString", n%"UTF16EncodeCodePoint",
  n%"MV@HexDigits.2", n%"MV@Hex4Digits.1"] ++ (List.range' 1 22).flatMap fun i =>
    match (Ecma.Gen.Es2026.program.sdos.find? n%"MV").bind fun o => o.rules.find? ((n%"HexDigit.") * (if i < 10 then 256 else 65536) +
      (if i < 10 then 48 + i else (48 + i / 10) * 256 + 48 + i % 10)) with
    | some cases => cases.map (·.alg.id)
    | none => []

/-- What asks whether a call is in tail position (§15.10.1), but for HasCallInTailPosition, whose rules are read (`EcmaEngine.TailCorrect`). -/
def tailing : List AlgId := [n%"IsInTailPosition", n%"IsStrict"]

/-- What finds a variable, reads it and writes it (`EcmaEngine.VariableCorrect`). -/
def referring : List AlgId := [n%"Evaluation@IdentifierReference.1", n%"ResolveBinding", n%"GetIdentifierReference", n%"GetValue", n%"PutValue", n%"IsUnresolvableReference", n%"IsPropertyReference",
  n%"Declarative Environment Record.HasBinding", n%"Declarative Environment Record.GetBindingValue", n%"Declarative Environment Record.SetMutableBinding"]

literal_program Es2026 := lower Ecma.Gen.Es2026.program parser for
  (comparing ++ naming ++ tailing ++ referring ++ used.filter fun a => !(comparing ++ naming ++ tailing ++ referring).contains a)

end EcmaEngine.KernelTest
