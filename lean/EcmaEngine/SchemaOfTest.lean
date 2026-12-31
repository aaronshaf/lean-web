import EcmaEngine.Everywhere

/-!
# The Records that an algorithm makes

Whether each has the fields of its schema's table. What holds of ES2026 is in `SchemaTest`, and of the proposals in `ProposalsTest`: this module has no theorem, so that nobody waits for one. -/

namespace EcmaEngine.SchemaTest

open Ecma Ecma.Notation Everywhere

/-- A schema with those that it is a subclass of, the closest first; `fuel` bounds how many. -/
def above (P : Notation.Program) : (fuel : Nat) → Name → List Name
  | 0, _ => []
  | fuel + 1, k => k :: match (P.schemas.find? k).bind (·.parent) with
    | some p => above P fuel p
    | none => []

/-! ## The fields of a new Record -/

/-- The fields that the tables list for the Records of a schema, its own and those of the ones above it. -/
def fieldsOf (P : Notation.Program) (k : Name) : List Member := (above P 4 k).flatMap fun k => (P.members.find? k).getD []

/-- "{ [[Field1]]: 42, … }", a Record with a schema that a table is about: whether its fields are those of the table. A field that is only there for some
values of [[Kind]] is there for these (§6.2.10). -/
def hasItsFields (P : Notation.Program) : Expr → List Bool
  | .record k fs vs => match fieldsOf P k with
    | [] => []
    | ms =>
      let kind := (fs.zip vs).find? fun p => Nat.beq p.1 n%"Kind"
      let isThere (m : Member) : Bool := m.only.isEmpty || match kind with
        | some (_, .lit (.enum x)) => m.only.contains x
        | _ => false
      [fs.all (fun f => ms.any fun m => Nat.beq m.name f && isThere m) && ms.all fun m => !isThere m || fs.contains m.name]
  | _ => []

/-- Whether all Records in an algorithm have theirs. -/
def makesWhole (P : Notation.Program) (a : Alg) : Bool := (found { expr := hasItsFields P } a).all (·)

/-- The schemas whose Records are made without fields, which the next steps of the same algorithm set, one after the other: those of environments and
of realms. -/
def madeEmpty : List (Name × List Name) := [
  (n%"NewDeclarativeEnvironment", [n%"Declarative Environment Record"]), (n%"NewObjectEnvironment", [n%"Object Environment Record"]),
  (n%"NewFunctionEnvironment", [n%"Function Environment Record"]), (n%"NewGlobalEnvironment", [n%"Global Environment Record"]),
  (n%"NewModuleEnvironment", [n%"Module Environment Record"])]

/-- The names of the schemas of the empty Records that an algorithm makes. -/
def emptyOnes (a : Alg) : List Name := found { expr := fun
  | .prim .newRecord (.lit (.enum k) :: _) => [k]
  | _ => [] } a

/-- The fields that it sets. -/
def fieldsSet (a : Alg) : List Name := found { step := fun
  | .set _ (.field _ f) _ => [f]
  | _ => [] } a

/-- The schemas that a program has below another one, with those between them. -/
def below (P : Notation.Program) (top : Name) : List Name :=
  (P.schemas.toList.map (·.1)).filter fun k => !Nat.beq k top && (above P 4 k).contains top

end EcmaEngine.SchemaTest
