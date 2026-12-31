import Crypto.Asn1.Grammar

/-!
# The productions of X.683

Written by `asn1-gen` from the text, each by its name (see X.683). Not a file to change.
-/

namespace Crypto.Asn1.Gen.X683

/-- See X.683, 8.1. -/
def ParameterizedAssignment : Production :=
  ⟨"ParameterizedAssignment", [
    [.name "ParameterizedTypeAssignment"],
    [.name "ParameterizedValueAssignment"],
    [.name "ParameterizedValueSetTypeAssignment"],
    [.name "ParameterizedObjectClassAssignment"],
    [.name "ParameterizedObjectAssignment"],
    [.name "ParameterizedObjectSetAssignment"]]⟩

/-- See X.683, 8.2. -/
def ParameterizedTypeAssignment : Production :=
  ⟨"ParameterizedTypeAssignment", [
    [.name "typereference", .name "ParameterList", .sign "::=", .name "Type"]]⟩

/-- See X.683, 8.2. -/
def ParameterizedValueAssignment : Production :=
  ⟨"ParameterizedValueAssignment", [
    [.name "valuereference", .name "ParameterList", .name "Type", .sign "::=", .name "Value"]]⟩

/-- See X.683, 8.2. -/
def ParameterizedValueSetTypeAssignment : Production :=
  ⟨"ParameterizedValueSetTypeAssignment", [
    [.name "typereference", .name "ParameterList", .name "Type", .sign "::=", .name "ValueSet"]]⟩

/-- See X.683, 8.2. -/
def ParameterizedObjectClassAssignment : Production :=
  ⟨"ParameterizedObjectClassAssignment", [
    [.name "objectclassreference", .name "ParameterList", .sign "::=", .name "ObjectClass"]]⟩

/-- See X.683, 8.2. -/
def ParameterizedObjectAssignment : Production :=
  ⟨"ParameterizedObjectAssignment", [
    [.name "objectreference", .name "ParameterList", .name "DefinedObjectClass", .sign "::=", .name "Object"]]⟩

/-- See X.683, 8.2. -/
def ParameterizedObjectSetAssignment : Production :=
  ⟨"ParameterizedObjectSetAssignment", [
    [.name "objectsetreference", .name "ParameterList", .name "DefinedObjectClass", .sign "::=", .name "ObjectSet"]]⟩

/-- See X.683, 8.3. -/
def ParameterList : Production :=
  ⟨"ParameterList", [
    [.sign "{", .some (.name "Parameter") (.sign ","), .sign "}"]]⟩

/-- See X.683, 8.3. -/
def Parameter : Production :=
  ⟨"Parameter", [
    [.name "ParamGovernor", .sign ":", .name "DummyReference"],
    [.name "DummyReference"]]⟩

/-- See X.683, 8.3. -/
def ParamGovernor : Production :=
  ⟨"ParamGovernor", [
    [.name "Governor"],
    [.name "DummyGovernor"]]⟩

/-- See X.683, 8.3. -/
def Governor : Production :=
  ⟨"Governor", [
    [.name "Type"],
    [.name "DefinedObjectClass"]]⟩

/-- See X.683, 8.3. -/
def DummyGovernor : Production :=
  ⟨"DummyGovernor", [
    [.name "DummyReference"]]⟩

/-- See X.683, 8.3. -/
def DummyReference : Production :=
  ⟨"DummyReference", [
    [.name "Reference"]]⟩

/-- See X.683, 9.1. -/
def ParameterizedReference : Production :=
  ⟨"ParameterizedReference", [
    [.name "Reference"],
    [.name "Reference", .sign "{", .sign "}"]]⟩

/-- See X.683, 9.2. -/
def ParameterizedType : Production :=
  ⟨"ParameterizedType", [
    [.name "SimpleDefinedType", .name "ActualParameterList"]]⟩

/-- See X.683, 9.2. -/
def SimpleDefinedType : Production :=
  ⟨"SimpleDefinedType", [
    [.name "ExternalTypeReference"],
    [.name "typereference"]]⟩

/-- See X.683, 9.2. -/
def ParameterizedValue : Production :=
  ⟨"ParameterizedValue", [
    [.name "SimpleDefinedValue", .name "ActualParameterList"]]⟩

/-- See X.683, 9.2. -/
def SimpleDefinedValue : Production :=
  ⟨"SimpleDefinedValue", [
    [.name "ExternalValueReference"],
    [.name "valuereference"]]⟩

/-- See X.683, 9.2. -/
def ParameterizedValueSetType : Production :=
  ⟨"ParameterizedValueSetType", [
    [.name "SimpleDefinedType", .name "ActualParameterList"]]⟩

/-- See X.683, 9.2. -/
def ParameterizedObjectClass : Production :=
  ⟨"ParameterizedObjectClass", [
    [.name "DefinedObjectClass", .name "ActualParameterList"]]⟩

/-- See X.683, 9.2. -/
def ParameterizedObjectSet : Production :=
  ⟨"ParameterizedObjectSet", [
    [.name "DefinedObjectSet", .name "ActualParameterList"]]⟩

/-- See X.683, 9.2. -/
def ParameterizedObject : Production :=
  ⟨"ParameterizedObject", [
    [.name "DefinedObject", .name "ActualParameterList"]]⟩

/-- See X.683, 9.5. -/
def ActualParameterList : Production :=
  ⟨"ActualParameterList", [
    [.sign "{", .some (.name "ActualParameter") (.sign ","), .sign "}"]]⟩

/-- See X.683, 9.5. -/
def ActualParameter : Production :=
  ⟨"ActualParameter", [
    [.name "Type"],
    [.name "Value"],
    [.name "ValueSet"],
    [.name "DefinedObjectClass"],
    [.name "Object"],
    [.name "ObjectSet"]]⟩

/-- All of them, in their order. -/
def productions : List Production := [
  ParameterizedAssignment,
  ParameterizedTypeAssignment,
  ParameterizedValueAssignment,
  ParameterizedValueSetTypeAssignment,
  ParameterizedObjectClassAssignment,
  ParameterizedObjectAssignment,
  ParameterizedObjectSetAssignment,
  ParameterList,
  Parameter,
  ParamGovernor,
  Governor,
  DummyGovernor,
  DummyReference,
  ParameterizedReference,
  ParameterizedType,
  SimpleDefinedType,
  ParameterizedValue,
  SimpleDefinedValue,
  ParameterizedValueSetType,
  ParameterizedObjectClass,
  ParameterizedObjectSet,
  ParameterizedObject,
  ActualParameterList,
  ActualParameter]

end Crypto.Asn1.Gen.X683
