import EcmaParse.Meta.CompileGrammar
import Web.Idl.Fragment

/-!
# IDL that is read when a module is built

`idl_fragment x := "…"` defines `x`, the definitions that `Web.Idl.definitions` reads of a text, written out as data: so a program that runs has them, and reads nothing. The grammar is that of the Web IDL Standard,
and a text that is no IDL fragment by it is an error of the build, with the place where it stops to be one.

That the data is what `definitions` gives is what compiled code said when the module was built, and no theorem says it: the kernel takes some hundred times as long. `BindingsTest.lean` has it for the fragments of one text.
-/

namespace Web.Meta

open Lean Elab Command Web.Idl

deriving instance ToExpr for Web.Idl.Value
deriving instance ToExpr for Ty, Argument, Extended, Form
deriving instance ToExpr for MemberKind
deriving instance ToExpr for Member
deriving instance ToExpr for DictionaryMember
deriving instance ToExpr for Holder
deriving instance ToExpr for Part
deriving instance ToExpr for DictionaryPart
deriving instance ToExpr for Definition

/-- The scalar values of a string. -/
def textOf (s : String) : Text := s.toList.map Char.toNat

/-- What `definitions` reads, or why it is no fragment. -/
def fragmentOf (s : String) : Except String (List Definition) := match definitions (textOf s) with
  | .ok all => .ok all
  | .error why => .error s!"no IDL fragment: {repr why}"

/-- `idl_fragment x := "…" "…"` defines `x : List Definition`, what the text declares. Each string is one or more definitions, a blank line between them, as each block of a page is by itself. -/
syntax (name := idlFragment) (docComment)? "idl_fragment " ident " := " str+ : command

@[command_elab idlFragment]
def elabIdlFragment : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[2].getId
  let parts := stx[4].getArgs.filterMap (·.isStrLit?)
  if parts.size != stx[4].getArgs.size then throwUnsupportedSyntax
  match fragmentOf ("\n\n".intercalate parts.toList) with
  | .error why => throwErrorAt stx[4] why
  | .ok all =>
    EcmaParse.Meta.addData name (toTypeExpr (List Definition)) (toExpr all)
    if let some doc := stx[0].getOptional? then
      liftTermElabM <| Lean.addDocString name mkNullNode ⟨doc⟩

end Web.Meta
