import Crypto.Asn1.Grammar

/-!
# The productions of X.682

Written by `asn1-gen` from the text, each by its name (see X.682). Not a file to change.
-/

namespace Crypto.Asn1.Gen.X682

/-- See X.682, 8.1. -/
def GeneralConstraint : Production :=
  ⟨"GeneralConstraint", [
    [.name "UserDefinedConstraint"],
    [.name "TableConstraint"],
    [.name "ContentsConstraint"]]⟩

/-- See X.682, 9.1. -/
def UserDefinedConstraint : Production :=
  ⟨"UserDefinedConstraint", [
    [.word "CONSTRAINED", .word "BY", .sign "{", .many (.name "UserDefinedConstraintParameter") (.sign ","), .sign "}"]]⟩

/-- See X.682, 9.3. -/
def UserDefinedConstraintParameter : Production :=
  ⟨"UserDefinedConstraintParameter", [
    [.name "Governor", .sign ":", .name "Value"],
    [.name "Governor", .sign ":", .name "Object"],
    [.name "DefinedObjectSet"],
    [.name "Type"],
    [.name "DefinedObjectClass"]]⟩

/-- See X.682, 10.3. -/
def TableConstraint : Production :=
  ⟨"TableConstraint", [
    [.name "SimpleTableConstraint"],
    [.name "ComponentRelationConstraint"]]⟩

/-- See X.682, 10.3. -/
def SimpleTableConstraint : Production :=
  ⟨"SimpleTableConstraint", [
    [.name "ObjectSet"]]⟩

/-- See X.682, 10.7. -/
def ComponentRelationConstraint : Production :=
  ⟨"ComponentRelationConstraint", [
    [.sign "{", .name "DefinedObjectSet", .sign "}", .sign "{", .some (.name "AtNotation") (.sign ","), .sign "}"]]⟩

/-- See X.682, 10.7. -/
def AtNotation : Production :=
  ⟨"AtNotation", [
    [.sign "@", .name "ComponentIdList"],
    [.sign "@", .sign ".", .name "Level", .name "ComponentIdList"]]⟩

/-- See X.682, 10.7. -/
def Level : Production :=
  ⟨"Level", [
    [.sign ".", .name "Level"],
    [.name "empty"]]⟩

/-- See X.682, 10.7. -/
def ComponentIdList : Production :=
  ⟨"ComponentIdList", [
    [.some (.name "identifier") (.sign ".")]]⟩

/-- See X.682, 11.1. -/
def ContentsConstraint : Production :=
  ⟨"ContentsConstraint", [
    [.word "CONTAINING", .name "Type"],
    [.word "ENCODED", .word "BY", .name "Value"],
    [.word "CONTAINING", .name "Type", .word "ENCODED", .word "BY", .name "Value"]]⟩

/-- All of them, in their order. -/
def productions : List Production := [
  GeneralConstraint,
  UserDefinedConstraint,
  UserDefinedConstraintParameter,
  TableConstraint,
  SimpleTableConstraint,
  ComponentRelationConstraint,
  AtNotation,
  Level,
  ComponentIdList,
  ContentsConstraint]

end Crypto.Asn1.Gen.X682
