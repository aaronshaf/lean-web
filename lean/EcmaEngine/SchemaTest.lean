import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Table
import EcmaEngine.Everywhere

/-!
# Records and their schemas

A table says which fields the Records of a schema have (§6.2.2), and Environment Records and Module Records have methods: those of an abstract class,
for which each of its concrete subclasses has steps (§9.1.1, §16.2.1.5). The kernel looks at every step of ES2026 that makes a Record, and at the
tables of schemas and methods.
-/

namespace EcmaEngine.SchemaTest

open Ecma Ecma.Notation Everywhere

/-- ES2026 without Annex B, and with it. -/
def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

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

/-- ES2026's Records are whole. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, makesWhole Ecma.Gen.Es2026.program a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- So are those of ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, makesWhole Ecma.Gen.Es2026.AnnexB.program a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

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

/-- spec 010 FR12 (§6.2.2): every step that makes a Record of a schema gives it all fields that its table lists and no other one: "Iterator Records have the
fields listed in" Table 13 (§7.4.1), and so for 35 more. Property Descriptors have any of their fields (§6.2.6), and no table that says otherwise. -/
theorem records_have_their_fields : (∀ a ∈ algs Ecma.Gen.Es2026.program, makesWhole Ecma.Gen.Es2026.program a = true) ∧
    ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, makesWhole Ecma.Gen.Es2026.AnnexB.program a = true := ⟨es2026, annexB⟩

/-- spec 010 FR12 (§9.1, §9.1.1): "Every Environment Record has an [[OuterEnv]] field": the five operations that make Environment Records set it, and
all fields that their tables list but [[ThisValue]], which BindThisValue sets (§9.1.1.3.1). -/
theorem environments_have_their_fields : programs.all (fun P => madeEmpty.all fun (id, ks) =>
    match P.algs.find? id with
    | some a => emptyOnes a == ks && (fieldsSet a).contains n%"OuterEnv" &&
        ks.all fun k => (fieldsOf P k).all fun m => (fieldsSet a).contains m.name || Nat.beq m.name n%"ThisValue"
    | none => false) = true := by decide +kernel

/-! ## The classes of Records, and their methods -/

/-- The schemas that a program has below another one, with those between them. -/
def below (P : Notation.Program) (top : Name) : List Name :=
  (P.schemas.toList.map (·.1)).filter fun k => !Nat.beq k top && (above P 4 k).contains top

/-- The methods that an abstract class asks of its subclasses. -/
def asked (P : Notation.Program) (k : Name) : List Name := (P.abstractMethods.find? k).getD []

/-- Whether a schema has steps of its own for a method. -/
def defines (P : Notation.Program) (k m : Name) : Bool := (P.schemas.find? k).any fun s => s.methods.any fun p => Nat.beq p.1 m

/-- spec 010 FR12 (§9.1.1): "Environment Record is an abstract class with three concrete subclasses: Declarative Environment Record, Object Environment
Record, and Global Environment Record. Function Environment Records and Module Environment Records are subclasses of Declarative Environment
Record." (§16.2.1.5): "Module Record is an abstract class"; Cyclic Module Record is one of its subclasses and has Source Text Module Record as its
own, and Synthetic Module Record is the other. -/
theorem classes : programs.all (fun P =>
    let is (k : Name) (above : List Name) := (EcmaEngine.SchemaTest.above P 4 k).drop 1 == above
    let declarative := [n%"Declarative Environment Record", n%"Environment Record"]
    is n%"Declarative Environment Record" [n%"Environment Record"] && is n%"Object Environment Record" [n%"Environment Record"] &&
      is n%"Global Environment Record" [n%"Environment Record"] && is n%"Function Environment Record" declarative &&
      is n%"Module Environment Record" declarative && (below P n%"Environment Record").length == 5 &&
      is n%"Cyclic Module Record" [n%"Module Record"] && is n%"Synthetic Module Record" [n%"Module Record"] &&
      is n%"Source Text Module Record" [n%"Cyclic Module Record", n%"Module Record"] && (below P n%"Module Record").length == 3) = true := by
  decide +kernel

/-- What the text says that nothing calls, and gives no steps for. -/
def never : List (Name × Name) := [(n%"Declarative Environment Record", n%"GetThisBinding"), (n%"Object Environment Record", n%"CreateImmutableBinding"),
  (n%"Object Environment Record", n%"GetThisBinding"), (n%"Module Environment Record", n%"DeleteBinding")]

/-- Whether a schema or one above it has steps for a method. A Module Environment Record has those of a Declarative Environment Record for DeleteBinding
here, which nothing reaches. -/
def has (P : Notation.Program) (k m : Name) : Bool := (above P 4 k).any fun k => defines P k m

/-- spec 010 FR12 (§9.1.1, §9.1.1.1.9, §9.1.1.2.3, §9.1.1.2.9, §9.1.1.5.2): "These abstract methods have distinct concrete algorithms for each of the
concrete subclasses": every concrete class of Environment Records has steps for every method of the table but those of which the text says that
they are "never used within this specification". (§16.2.1.5, §16.2.1.6, §16.2.1.8.4): "All Module definition subclasses must provide concrete
implementations of these abstract methods", and a Source Text Module Record those of a Cyclic Module Record as well. -/
theorem methods_have_steps : programs.all (fun P =>
    (below P n%"Environment Record").all (fun k => (asked P n%"Environment Record").all fun m => has P k m || never.contains (k, m)) &&
    [n%"Source Text Module Record", n%"Synthetic Module Record"].all (fun k => (asked P n%"Module Record").all (has P k)) &&
    (asked P n%"Cyclic Module Record").all (has P n%"Source Text Module Record") &&
    (asked P n%"Environment Record").length == 11 && (asked P n%"Module Record").length == 5 && (asked P n%"Cyclic Module Record").length == 2) = true := by
  decide +kernel

/-- spec 010 FR12 (§9.1.1.3, §9.1.1.5): "Function Environment Records support all of the Declarative Environment Record methods … and share the same specifications
for all of those methods except for HasThisBinding, GetThisBinding, and HasSuperBinding"; Module Environment Records "except for GetBindingValue,
DeleteBinding, HasThisBinding, and GetThisBinding", where DeleteBinding is never used. -/
theorem shared_methods : programs.all (fun P =>
    let own (k : Name) (ms : List Name) := (asked P n%"Environment Record").all fun m => defines P k m == ms.contains m
    own n%"Function Environment Record" [n%"HasThisBinding", n%"GetThisBinding", n%"HasSuperBinding"] &&
      own n%"Module Environment Record" [n%"GetBindingValue", n%"HasThisBinding", n%"GetThisBinding"]) = true := by decide +kernel

/-! ## Wrong data -/

/-- A program with a class and its subclass, whose Records have a [[Kind]], a [[Value]] when it is ~field~ and a [[Get]] when it is ~accessor~. -/
def hats : Notation.Program := {
  schemas := .ofEntries [(n%"Hat", { id := n%"Hat", methods := [(n%"Tip", n%"Hat.Tip")] }), (n%"Top Hat", { id := n%"Top Hat", parent := some n%"Hat" })]
  abstractMethods := .ofEntries [(n%"Hat", [n%"Tip", n%"Fold"])]
  members := .ofEntries [(n%"Hat", [{ name := n%"Kind" }]),
    (n%"Top Hat", [{ name := n%"Value", only := [n%"field"] }, { name := n%"Get", only := [n%"accessor"] }])] }

/-- spec 010 FR12, spec 005 FR13 (§6.2.2, §9.1.1): `makesWhole` refuses a Record without a field that its table lists, with one that no table lists, and with a field that is
there for another [[Kind]] only; it finds a Record in a closure's steps too; and `has` finds a method of a class above, and no method that has no steps. -/
theorem other_records_are_refused :
    let make (fs : List Name) (kind : Name) : Expr := .record n%"Top Hat" fs (fs.map fun f => .lit (if Nat.beq f n%"Kind" then .enum kind else .undefined))
    let isWhole (e : Expr) : Bool := makesWhole hats { id := n%"A", clause := n%"test", body := .steps [.return_ 1 e] }
    isWhole (make [n%"Kind", n%"Value"] n%"field") = true ∧ isWhole (make [n%"Kind", n%"Get"] n%"accessor") = true ∧
      isWhole (make [n%"Kind"] n%"field") = false ∧ isWhole (make [n%"Value"] n%"field") = false ∧
      isWhole (make [n%"Kind", n%"Value"] n%"accessor") = false ∧ isWhole (make [n%"Kind", n%"Value", n%"Get"] n%"field") = false ∧
      isWhole (make [n%"Kind", n%"Value", n%"Size"] n%"field") = false ∧
      isWhole (.closure false [] [] [.return_ 1 (make [n%"Kind"] n%"field")]) = false ∧
      has hats n%"Top Hat" n%"Tip" = true ∧ has hats n%"Top Hat" n%"Fold" = false := by decide +kernel

end EcmaEngine.SchemaTest
