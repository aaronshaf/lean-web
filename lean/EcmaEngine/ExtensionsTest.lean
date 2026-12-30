import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Table
import Ecma.Utf16
import EcmaEngine.Everywhere

/-!
# Extensions that are forbidden (§17.1)

"An implementation must not extend this specification in the following ways." Most of these ways are about the grammar and the early error rules, so the kernel looks at
those of ES2026 without Annex B and with it, and at each place where a step or a rule asks for one of the annex's extensions. Beside each check stands an extension that it would
refuse.
-/

namespace EcmaEngine.ExtensionsTest

open Ecma Ecma.Notation Everywhere

def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-! ## The grammars -/

/-- The alternatives of a nonterminal. -/
def alternatives (P : Notation.Program) (nt : Name) : List Alternative :=
  match P.productions.find? nt with
  | some p => p.alternatives
  | none => []

/-- Whether an alternative is there when a parameter is set. -/
def isThereWith (parameter : Name) (a : Alternative) : Bool := a.guards.all fun (isSet, p) => isSet || !Nat.beq p parameter

/-- spec 010 FR12 (§17.1): "The RegExp pattern grammars in" §22.2.1 and §B.1.2 "must not be extended to recognize any of the source characters A-Z or a-z as
|IdentityEscape[+UnicodeMode]| when the [UnicodeMode] grammar parameter is present": then it is a |SyntaxCharacter| or `/`, and no |SyntaxCharacter| is a letter. -/
theorem identity_escapes : programs.all (fun P =>
    ((alternatives P n%"IdentityEscape").filter (isThereWith n%"UnicodeMode")).all (fun a => match a.symbols with
      | [.nonterminal n%"SyntaxCharacter" []] | [.terminal [0x2F]] => true
      | _ => false) &&
    (alternatives P n%"SyntaxCharacter").all fun a => match a.symbols with
      | [.terminal [c]] => !(0x41 ≤ c && c ≤ 0x5A || 0x61 ≤ c && c ≤ 0x7A)
      | _ => false) = true := by decide +kernel

/-- A symbol of an alternative: a terminal, a nonterminal, `[lookahead ∉ N]`, or something else. -/
inductive Said where
  | text (units : List Nat)
  | nt (x : Name)
  | notBefore (x : Name)
  | other
deriving BEq

/-- The symbols of an alternative, in order. -/
def said (a : Alternative) : List Said := a.symbols.map fun s => match s.body with
  | .terminal text => .text text
  | .nonterminal x _ => .nt x
  | .lookaheadNonterminal false x => .notBefore x
  | _ => .other

/-- spec 010 FR12 (§17.1): "|TemplateEscapeSequence| must not be extended to include |LegacyOctalEscapeSequence| or |NonOctalDecimalEscapeSequence|", nor is |ImportCall| to be
extended: it has the two forms of §13.3.10. A `\0` in a template has no digit behind it, which would be the start of the first two. -/
theorem templates_and_import_calls : programs.all (fun P =>
    (alternatives P n%"TemplateEscapeSequence").map said ==
      [[.nt n%"CharacterEscapeSequence"], [.text u%"0".units, .notBefore n%"DecimalDigit"], [.nt n%"HexEscapeSequence"], [.nt n%"UnicodeEscapeSequence"]] &&
    (alternatives P n%"CharacterEscapeSequence").map said == [[.nt n%"SingleEscapeCharacter"], [.nt n%"NonEscapeCharacter"]] &&
    (alternatives P n%"ImportCall").map said ==
      [[.text u%"import".units, .text u%"(".units, .nt n%"AssignmentExpression", .text u%",".units, .text u%")".units],
        [.text u%"import".units, .text u%"(".units, .nt n%"AssignmentExpression", .text u%",".units, .nt n%"AssignmentExpression", .text u%",".units,
          .text u%")".units]]) = true := by decide +kernel

/-! ### What follows a |BindingIdentifier| -/

/-- The productions of the syntactic grammar. -/
def syntactic (P : Notation.Program) : List Production := (P.productions.toList.map (·.2)).filter fun p => match p.kind with
  | .syntactic => true
  | _ => false

/-- Whether a symbol can stand for nothing: one that is optional, a restriction, or a nonterminal that has an alternative without symbols. -/
def canBeEmpty (P : Notation.Program) (s : Symbol) : Bool := match s with
  | .opt _ => true
  | s => !s.hasChild || match s.nonterminal? with
    | some x => (alternatives P x).any fun a => !a.symbols.any (·.hasChild)
    | none => false

/-- Whether a symbol is one of these nonterminals. -/
def isOneOf (xs : List Name) (s : Symbol) : Bool := match s.nonterminal? with
  | some x => xs.contains x
  | none => false

/-- Whether symbols can end with one of these nonterminals: the last one, or the one before it when that can stand for nothing. They are given the last one first. -/
def endWith (P : Notation.Program) (xs : List Name) : List Symbol → Bool
  | [] => false
  | s :: ss => isOneOf xs s || canBeEmpty P s && endWith P xs ss

/-- The nonterminals whose instances can end with an instance of one of `xs`, to a depth of `fuel`. -/
def ending (P : Notation.Program) : (fuel : Nat) → (xs : List Name) → List Name
  | 0, xs => xs
  | fuel + 1, xs => ending P fuel (xs ++ ((syntactic P).filter fun p => !xs.contains p.nt && p.alternatives.any (endWith P xs ·.symbols.reverse)).map (·.nt))

/-- Whether the first token of symbols can be a `:`, where none of the nonterminals begins with one. -/
def beginsWithColon (P : Notation.Program) : List Symbol → Bool
  | [] => false
  | s :: ss => (match s.body with | .terminal [0x3A] => true | _ => false) || canBeEmpty P s && beginsWithColon P ss

/-- Whether a `:` can come right after an instance of one of these nonterminals. -/
def hasColonAfter (P : Notation.Program) (xs : List Name) : List Symbol → Bool
  | [] => false
  | s :: ss => isOneOf xs s && beginsWithColon P ss || hasColonAfter P xs ss

/-- Whether an alternative of the syntactic grammar lets a `:` follow a |BindingIdentifier|, by the nonterminals that end with one, or whether one begins with a `:` or there are more such
nonterminals than those. -/
def letsColonFollow (P : Notation.Program) : Bool :=
  let xs := ending P 9 [n%"BindingIdentifier"]
  (ending P 1 xs).length != xs.length || (syntactic P).any fun p => p.alternatives.any fun a => beginsWithColon P a.symbols || hasColonAfter P xs a.symbols

/-- ES2026 with one more alternative of a nonterminal. -/
def withAlternative (P : Notation.Program) (nt : Name) (symbols : List Symbol) : Notation.Program :=
  { P with productions := .ofEntries (P.productions.toList.map fun (x, p) =>
      (x, if Nat.beq x nt then { p with alternatives := p.alternatives ++ [{ id := nt * 256 ^ 4 + n%".new", guards := [], symbols }] } else p)) }

/-- spec 010 FR12 (§17.1): "The Syntactic Grammar must not be extended in any manner that allows the token `:` to immediately follow source text that is matched by the
|BindingIdentifier| nonterminal symbol." The type of a variable, `let a: b`, would be such an extension, and that of a parameter. -/
theorem no_colon_after_a_binding : programs.all (!letsColonFollow ·) = true ∧
    [(n%"LexicalBinding", [Symbol.nonterminal n%"BindingIdentifier" [], .terminal [0x3A], .nonterminal n%"BindingIdentifier" []]),
      (n%"FormalParameter", [.nonterminal n%"BindingElement" [], .opt (.nonterminal n%"Initializer" []), .terminal [0x3A]]),
      (n%"Initializer", [.terminal [0x3A], .nonterminal n%"AssignmentExpression" []])].all
        (fun (nt, ss) => letsColonFollow (withAlternative Ecma.Gen.Es2026.program nt ss)) = true := by decide +kernel

/-! ## Own properties of functions and of arguments objects -/

/-- The operations that a property is defined with, by a key. -/
def defining : List Name := [n%"DefinePropertyOrThrow", n%"CreateDataProperty", n%"CreateDataPropertyOrThrow", n%"CreateNonEnumerableDataPropertyOrThrow",
  n%"OrdinaryDefineOwnProperty", n%"DefineField", n%"DefineMethodProperty", n%"SetFunctionName", n%"Set"]

/-- The String keys that an algorithm defines properties with, as they stand in its steps. -/
def keys : Look (List Nat) := { expr := fun
  | .call f args => if defining.contains f then args.filterMap fun | .lit (.string s) => some s.units | _ => none else []
  | .internalMethod _ n%"DefineOwnProperty" (.lit (.string s) :: _) => [s.units]
  | _ => [] }

/-- The algorithms with a key among those that they define. -/
def definers (P : Notation.Program) (key : Utf16) : List Name := ((algs P).filter fun a => (found keys a).contains key.units).map (·.id)

/-- spec 010 FR12 (§17.1): "ECMAScript function objects defined using syntactic constructors in strict mode code must not be created with own properties named *"caller"* or
*"arguments"*", nor other functions, and "Neither mapped nor unmapped arguments objects may be created with an own property named *"caller"*": two operations define properties with
these names. AddRestrictedFunctionProperties does it for %Function.prototype%, which a realm calls once, and MakeConstructor with the profile `test262` (DIFFERENCES.md,
`own-caller-of-a-function`), for a function of which SaysItsCaller is *true*: one that is not strict and has [[Construct]], so no arrow function, method, generator or async
function. MakeConstructor comes to a class with the code that is strict (§11.2.2). No built-in object but %Function.prototype% has such a property, and that one with the profiles of
the engines. A method such as `Object.defineProperty` defines what a program asks for. -/
theorem no_caller : programs.all (fun P =>
    [u%"caller", u%"arguments"].all (fun key => definers P key == [n%"MakeConstructor", n%"AddRestrictedFunctionProperties"]) &&
    (((algs P).filter fun a => (found { expr := fun | .call n%"AddRestrictedFunctionProperties" _ => [()] | _ => [] } a).length != 0).map (·.id) ==
      [n%"CreateIntrinsics"]) &&
    (match (P.algs.find? n%"MakeConstructor").map Alg.body with
      | some (.steps ss) => (ss.filter fun s => (found keys { id := 0, clause := 0, body := .steps [s] }).any fun k => k == u%"caller".units || k == u%"arguments".units).map
          (fun | .if_ _ (.and [.pred .has [.lit (.enum x)], .is (.call n%"SaysItsCaller" [.var n%"F"]) (.lit (.bool true))]) _ [] => some x | _ => none) ==
            [some n%"own-caller-of-a-function"]
      | _ => false) &&
    (match (P.algs.find? n%"SaysItsCaller").map Alg.body with
      | some (.steps [.if_ _ (.and [.isA (.var n%"func") (.kind .ecmaScriptFunction), .hasInternalMethod (.var n%"func") n%"Construct",
          .is (.field (.var n%"func") n%"Strict") (.lit (.bool false))]) [.return_ _ (.lit (.bool true))] [], .return_ _ (.lit (.bool false))]) => true
      | _ => false) &&
    P.intrinsics.toList.all fun (x, i) => i.properties.all fun
      | .data (.string s) .. | .accessor (.string s) .. => s != u%"caller" && s != u%"arguments"
      | .only correction true _ => Nat.beq x n%"Function.prototype" && Nat.beq correction n%"caller-on-the-prototype"
      | .only .. => false
      | _ => true) = true ∧
    -- The keys that these steps have are seen.
    programs.all (fun P => definers P u%"callee" == [n%"ArgumentsObjectOf", n%"CreateMappedArgumentsObject", n%"CreateUnmappedArgumentsObject"]) = true := by decide +kernel

/-! ## Strict mode code -/

/-- `IsStrict(this production) is *true*`. -/
def isStrict : Cond := .is (.call n%"IsStrict" [.thisNode]) (.lit (.bool true))

/-- Whether the rules of an alternative refuse it in strict mode code. -/
def isRefusedInStrictCode (P : Notation.Program) (alt : Name) : Bool := ((P.earlyErrors.find? alt).getD []).any fun c =>
  c.rules.any fun r => match r with
    | .syntaxErrorIf (.is (.call n%"IsStrict" [.thisNode]) (.lit (.bool true))) => true
    | _ => false

/-- spec 010 FR12 (§17.1): "When processing strict mode code, an implementation must not relax the early error rules of" §12.9.3.1, which refuse `010` and `08`, and the
extensions of §B.3.3, a function as the clause of an `if`, and §B.3.5, an initializer in the head of a `for`-`in`, "must not be supported". -/
theorem refused_in_strict_code :
    programs.all (fun P => [n%"NumericLiteral.5", n%"DecimalIntegerLiteral.4"].all (isRefusedInStrictCode P)) = true ∧
    [n%"IfStatement.3", n%"IfStatement.4", n%"IfStatement.5", n%"IfStatement.6", n%"ForInOfStatement.10"].all
      (isRefusedInStrictCode Ecma.Gen.Es2026.AnnexB.program) = true := by decide +kernel

/-- Whether a condition says that code is not strict: "_strict_ is *false*", "IsStrict(…) is *false*". -/
def saysNotStrict : Cond → Bool
  | .is (.var n%"strict") (.lit (.bool false)) | .is (.call n%"IsStrict" _) (.lit (.bool false)) => true
  | _ => false

mutual
/-- The extensions that a condition asks the host for, "the host is a web browser or otherwise supports …", where nothing says that the code is not strict. -/
def asked (c : Cond) : List Name := match c with
  | .pred .hostSupports [.lit (.enum x)] => [x]
  | .and cs => if cs.any saysNotStrict then [] else askedIn cs
  | .or cs => askedIn cs
  | .not c => asked c
  | .implies c d => asked c ++ asked d
  | _ => []
def askedIn : List Cond → List Name
  | [] => []
  | c :: cs => asked c ++ askedIn cs
end

/-- Whether steps do nothing in strict mode code: they find out whether it is, with "Let _strict_ be ScriptIsStrict of _script_", and everything else is under "If
_strict_ is *false*". -/
def onlyIfNotStrict : List Step → Bool
  | [.let_ _ n%"strict" _, .if_ _ (.is (.var n%"strict") (.lit (.bool false))) _ []] => true
  | _ => false

mutual
/-- The same for steps. Those under "If _strict_ is *false*", and those under the "Else" of "If _strict_ is *true*", are for code that is not strict. -/
def askedBy : List Step → List Name
  | [] => []
  | s :: ss => ofStep s ++ askedBy ss
def ofStep : Step → List Name
  | .if_ _ c yes no => match c with
    | .is (.var n%"strict") (.lit (.bool false)) => askedBy no
    | .is (.var n%"strict") (.lit (.bool true)) => askedBy yes
    | c => (if onlyIfNotStrict yes && no.isEmpty then [] else asked c) ++ askedBy yes ++ askedBy no
  | .while_ _ c body | .until_ _ c body => asked c ++ askedBy body
  | .repeat_ _ body | .forEach _ _ _ body => askedBy body
  | _ => []
end

/-- Every extension that a rule asks for. -/
def askedByRule : EarlyRule → List Name
  | .syntaxErrorIf c => asked c
  | .when c r => asked c ++ askedByRule r
  | _ => []

/-- The two extensions for scripts that are not strict (§B.3.1, §B.3.2). -/
def notForStrictCode : List Name := [n%"sec-labelled-function-declarations", n%"sec-block-level-function-declarations-web-legacy-compatibility-semantics"]

/-- spec 010 FR12 (§17.1): "When processing strict mode code, the extensions defined in" §B.3.1 and §B.3.2 "must not be supported": each step and each rule that asks for one
of them does so where the code is not strict. Two steps of BlockDeclarationInstantiation don't say so: they create the binding of a name only once, and set it when it is there already, and in
strict mode code no name of a block is declared twice, by the first early error rule of §14.2.1. -/
theorem not_in_strict_code : programs.all (fun P =>
    (P.earlyErrors.toList.all fun (_, cs) => cs.all fun c => c.rules.all fun r => (askedByRule r).all fun x => !notForStrictCode.contains x) &&
    (algs P).all fun a => ((askedBy (stepsOf a)).filter fun x => notForStrictCode.contains x).length ==
      if Nat.beq a.id n%"BlockDeclarationInstantiation" then 2 else 0) = true := by decide +kernel

/-- That "the host is a web browser or otherwise supports" §B.3.1, and that _strict_ is *false*. -/
def supports : Cond := .pred .hostSupports [.lit (.enum n%"sec-labelled-function-declarations")]
def notStrict : Cond := .is (.var n%"strict") (.lit (.bool false))

/-- spec 010 FR12, spec 005 FR13: an extension is found when the code can be strict, and it isn't where the code is not. -/
theorem extensions_are_found :
    askedBy [.if_ 1 supports [] [], .if_ 2 notStrict [.if_ 3 supports [] []] [.if_ 4 supports [] []], .if_ 5 (.and [notStrict, supports]) [] [],
      .if_ 6 supports [.let_ 7 n%"strict" .thisNode, .if_ 8 notStrict [] []] [],
      .if_ 9 supports [.let_ 10 n%"strict" .thisNode, .if_ 11 notStrict [] [.return_ 12 .thisNode]] []] =
        [n%"sec-labelled-function-declarations", n%"sec-labelled-function-declarations", n%"sec-labelled-function-declarations"] ∧
    askedByRule (.syntaxErrorIf (.not supports)) = [n%"sec-labelled-function-declarations"] ∧
    askedByRule (.syntaxErrorIf (.and [notStrict, supports])) = [] := by decide +kernel

end EcmaEngine.ExtensionsTest
