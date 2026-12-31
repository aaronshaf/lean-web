import Crypto.Asn1.Grammar

/-!
# The productions of X.681

Written by `asn1-gen` from the text, each by its name (see X.681). Not a file to change.
-/

namespace Crypto.Asn1.Gen.X681

/-- See X.681, 8.1. -/
def DefinedObjectClass : Production :=
  ⟨"DefinedObjectClass", [
    [.name "ExternalObjectClassReference"],
    [.name "objectclassreference"],
    [.name "UsefulObjectClassReference"]]⟩

/-- See X.681, 8.1. -/
def DefinedObject : Production :=
  ⟨"DefinedObject", [
    [.name "ExternalObjectReference"],
    [.name "objectreference"]]⟩

/-- See X.681, 8.1. -/
def DefinedObjectSet : Production :=
  ⟨"DefinedObjectSet", [
    [.name "ExternalObjectSetReference"],
    [.name "objectsetreference"]]⟩

/-- See X.681, 8.3. -/
def ExternalObjectClassReference : Production :=
  ⟨"ExternalObjectClassReference", [
    [.name "modulereference", .sign ".", .name "objectclassreference"]]⟩

/-- See X.681, 8.3. -/
def ExternalObjectReference : Production :=
  ⟨"ExternalObjectReference", [
    [.name "modulereference", .sign ".", .name "objectreference"]]⟩

/-- See X.681, 8.3. -/
def ExternalObjectSetReference : Production :=
  ⟨"ExternalObjectSetReference", [
    [.name "modulereference", .sign ".", .name "objectsetreference"]]⟩

/-- See X.681, 8.4. -/
def UsefulObjectClassReference : Production :=
  ⟨"UsefulObjectClassReference", [
    [.word "TYPE-IDENTIFIER"],
    [.word "ABSTRACT-SYNTAX"]]⟩

/-- See X.681, 9.1. -/
def ObjectClassAssignment : Production :=
  ⟨"ObjectClassAssignment", [
    [.name "objectclassreference", .sign "::=", .name "ObjectClass"]]⟩

/-- See X.681, 9.2. -/
def ObjectClass : Production :=
  ⟨"ObjectClass", [
    [.name "DefinedObjectClass"],
    [.name "ObjectClassDefn"],
    [.name "ParameterizedObjectClass"]]⟩

/-- See X.681, 9.3. -/
def ObjectClassDefn : Production :=
  ⟨"ObjectClassDefn", [
    [.word "CLASS", .sign "{", .some (.name "FieldSpec") (.sign ","), .sign "}", .optional (.name "WithSyntaxSpec")]]⟩

/-- See X.681, 9.3. -/
def WithSyntaxSpec : Production :=
  ⟨"WithSyntaxSpec", [
    [.word "WITH", .word "SYNTAX", .name "SyntaxList"]]⟩

/-- See X.681, 9.4. -/
def FieldSpec : Production :=
  ⟨"FieldSpec", [
    [.name "TypeFieldSpec"],
    [.name "FixedTypeValueFieldSpec"],
    [.name "VariableTypeValueFieldSpec"],
    [.name "FixedTypeValueSetFieldSpec"],
    [.name "VariableTypeValueSetFieldSpec"],
    [.name "ObjectFieldSpec"],
    [.name "ObjectSetFieldSpec"]]⟩

/-- See X.681, 9.5. -/
def TypeFieldSpec : Production :=
  ⟨"TypeFieldSpec", [
    [.name "typefieldreference", .optional (.name "TypeOptionalitySpec")]]⟩

/-- See X.681, 9.5. -/
def TypeOptionalitySpec : Production :=
  ⟨"TypeOptionalitySpec", [
    [.word "OPTIONAL"],
    [.word "DEFAULT", .name "Type"]]⟩

/-- See X.681, 9.6. -/
def FixedTypeValueFieldSpec : Production :=
  ⟨"FixedTypeValueFieldSpec", [
    [.name "valuefieldreference", .name "Type", .optional (.word "UNIQUE"), .optional (.name "ValueOptionalitySpec")]]⟩

/-- See X.681, 9.6. -/
def ValueOptionalitySpec : Production :=
  ⟨"ValueOptionalitySpec", [
    [.word "OPTIONAL"],
    [.word "DEFAULT", .name "Value"]]⟩

/-- See X.681, 9.8. -/
def VariableTypeValueFieldSpec : Production :=
  ⟨"VariableTypeValueFieldSpec", [
    [.name "valuefieldreference", .name "FieldName", .optional (.name "ValueOptionalitySpec")]]⟩

/-- See X.681, 9.9. -/
def FixedTypeValueSetFieldSpec : Production :=
  ⟨"FixedTypeValueSetFieldSpec", [
    [.name "valuesetfieldreference", .name "Type", .optional (.name "ValueSetOptionalitySpec")]]⟩

/-- See X.681, 9.9. -/
def ValueSetOptionalitySpec : Production :=
  ⟨"ValueSetOptionalitySpec", [
    [.word "OPTIONAL"],
    [.word "DEFAULT", .name "ValueSet"]]⟩

/-- See X.681, 9.10. -/
def VariableTypeValueSetFieldSpec : Production :=
  ⟨"VariableTypeValueSetFieldSpec", [
    [.name "valuesetfieldreference", .name "FieldName", .optional (.name "ValueSetOptionalitySpec")]]⟩

/-- See X.681, 9.11. -/
def ObjectFieldSpec : Production :=
  ⟨"ObjectFieldSpec", [
    [.name "objectfieldreference", .name "DefinedObjectClass", .optional (.name "ObjectOptionalitySpec")]]⟩

/-- See X.681, 9.11. -/
def ObjectOptionalitySpec : Production :=
  ⟨"ObjectOptionalitySpec", [
    [.word "OPTIONAL"],
    [.word "DEFAULT", .name "Object"]]⟩

/-- See X.681, 9.12. -/
def ObjectSetFieldSpec : Production :=
  ⟨"ObjectSetFieldSpec", [
    [.name "objectsetfieldreference", .name "DefinedObjectClass", .optional (.name "ObjectSetOptionalitySpec")]]⟩

/-- See X.681, 9.12. -/
def ObjectSetOptionalitySpec : Production :=
  ⟨"ObjectSetOptionalitySpec", [
    [.word "OPTIONAL"],
    [.word "DEFAULT", .name "ObjectSet"]]⟩

/-- See X.681, 9.13. -/
def PrimitiveFieldName : Production :=
  ⟨"PrimitiveFieldName", [
    [.name "typefieldreference"],
    [.name "valuefieldreference"],
    [.name "valuesetfieldreference"],
    [.name "objectfieldreference"],
    [.name "objectsetfieldreference"]]⟩

/-- See X.681, 9.14. -/
def FieldName : Production :=
  ⟨"FieldName", [
    [.some (.name "PrimitiveFieldName") (.sign ".")]]⟩

/-- See X.681, 10.5. -/
def SyntaxList : Production :=
  ⟨"SyntaxList", [
    [.sign "{", .some (.name "TokenOrGroupSpec") (.name "empty"), .sign "}"]]⟩

/-- See X.681, 10.5. -/
def TokenOrGroupSpec : Production :=
  ⟨"TokenOrGroupSpec", [
    [.name "RequiredToken"],
    [.name "OptionalGroup"]]⟩

/-- See X.681, 10.5. -/
def OptionalGroup : Production :=
  ⟨"OptionalGroup", [
    [.sign "[", .some (.name "TokenOrGroupSpec") (.name "empty"), .sign "]"]]⟩

/-- See X.681, 10.5. -/
def RequiredToken : Production :=
  ⟨"RequiredToken", [
    [.name "Literal"],
    [.name "PrimitiveFieldName"]]⟩

/-- See X.681, 10.7. -/
def Literal : Production :=
  ⟨"Literal", [
    [.name "word"],
    [.sign ","]]⟩

/-- See X.681, 11.1. -/
def ObjectAssignment : Production :=
  ⟨"ObjectAssignment", [
    [.name "objectreference", .name "DefinedObjectClass", .sign "::=", .name "Object"]]⟩

/-- See X.681, 11.3. -/
def Object : Production :=
  ⟨"Object", [
    [.name "DefinedObject"],
    [.name "ObjectDefn"],
    [.name "ObjectFromObject"],
    [.name "ParameterizedObject"]]⟩

/-- See X.681, 11.4. -/
def ObjectDefn : Production :=
  ⟨"ObjectDefn", [
    [.name "DefaultSyntax"],
    [.name "DefinedSyntax"]]⟩

/-- See X.681, 11.5. -/
def DefaultSyntax : Production :=
  ⟨"DefaultSyntax", [
    [.sign "{", .many (.name "FieldSetting") (.sign ","), .sign "}"]]⟩

/-- See X.681, 11.5. -/
def FieldSetting : Production :=
  ⟨"FieldSetting", [
    [.name "PrimitiveFieldName", .name "Setting"]]⟩

/-- See X.681, 11.6. -/
def DefinedSyntax : Production :=
  ⟨"DefinedSyntax", [
    [.sign "{", .many (.name "DefinedSyntaxToken") (.name "empty"), .sign "}"]]⟩

/-- See X.681, 11.6. -/
def DefinedSyntaxToken : Production :=
  ⟨"DefinedSyntaxToken", [
    [.name "Literal"],
    [.name "Setting"]]⟩

/-- See X.681, 11.7. -/
def Setting : Production :=
  ⟨"Setting", [
    [.name "Type"],
    [.name "Value"],
    [.name "ValueSet"],
    [.name "Object"],
    [.name "ObjectSet"]]⟩

/-- See X.681, 12.1. -/
def ObjectSetAssignment : Production :=
  ⟨"ObjectSetAssignment", [
    [.name "objectsetreference", .name "DefinedObjectClass", .sign "::=", .name "ObjectSet"]]⟩

/-- See X.681, 12.3. -/
def ObjectSet : Production :=
  ⟨"ObjectSet", [
    [.sign "{", .name "ObjectSetSpec", .sign "}"]]⟩

/-- See X.681, 12.3. -/
def ObjectSetSpec : Production :=
  ⟨"ObjectSetSpec", [
    [.name "RootElementSetSpec"],
    [.name "RootElementSetSpec", .sign ",", .sign "..."],
    [.sign "..."],
    [.sign "...", .sign ",", .name "AdditionalElementSetSpec"],
    [.name "RootElementSetSpec", .sign ",", .sign "...", .sign ",", .name "AdditionalElementSetSpec"]]⟩

/-- See X.681, 12.10. -/
def ObjectSetElements : Production :=
  ⟨"ObjectSetElements", [
    [.name "Object"],
    [.name "DefinedObjectSet"],
    [.name "ObjectSetFromObjects"],
    [.name "ParameterizedObjectSet"]]⟩

/-- See X.681, 14.1. -/
def ObjectClassFieldType : Production :=
  ⟨"ObjectClassFieldType", [
    [.name "DefinedObjectClass", .sign ".", .name "FieldName"]]⟩

/-- See X.681, 14.6. -/
def ObjectClassFieldValue : Production :=
  ⟨"ObjectClassFieldValue", [
    [.name "OpenTypeFieldVal"],
    [.name "FixedTypeFieldVal"]]⟩

/-- See X.681, 14.6. -/
def OpenTypeFieldVal : Production :=
  ⟨"OpenTypeFieldVal", [
    [.name "Type", .sign ":", .name "Value"]]⟩

/-- See X.681, 14.6. -/
def FixedTypeFieldVal : Production :=
  ⟨"FixedTypeFieldVal", [
    [.name "BuiltinValue"],
    [.name "ReferencedValue"]]⟩

/-- See X.681, 14.6. -/
def XMLObjectClassFieldValue : Production :=
  ⟨"XMLObjectClassFieldValue", [
    [.name "XMLOpenTypeFieldVal"],
    [.name "XMLFixedTypeFieldVal"]]⟩

/-- See X.681, 14.6. -/
def XMLOpenTypeFieldVal : Production :=
  ⟨"XMLOpenTypeFieldVal", [
    [.name "XMLTypedValue"],
    [.name "xmlhstring"]]⟩

/-- See X.681, 14.6. -/
def XMLFixedTypeFieldVal : Production :=
  ⟨"XMLFixedTypeFieldVal", [
    [.name "XMLBuiltinValue"]]⟩

/-- See X.681, 15.1. -/
def InformationFromObjects : Production :=
  ⟨"InformationFromObjects", [
    [.name "ValueFromObject"],
    [.name "ValueSetFromObjects"],
    [.name "TypeFromObject"],
    [.name "ObjectFromObject"],
    [.name "ObjectSetFromObjects"]]⟩

/-- See X.681, 15.1. -/
def ValueFromObject : Production :=
  ⟨"ValueFromObject", [
    [.name "ReferencedObjects", .sign ".", .name "FieldName"]]⟩

/-- See X.681, 15.1. -/
def ValueSetFromObjects : Production :=
  ⟨"ValueSetFromObjects", [
    [.name "ReferencedObjects", .sign ".", .name "FieldName"]]⟩

/-- See X.681, 15.1. -/
def TypeFromObject : Production :=
  ⟨"TypeFromObject", [
    [.name "ReferencedObjects", .sign ".", .name "FieldName"]]⟩

/-- See X.681, 15.1. -/
def ObjectFromObject : Production :=
  ⟨"ObjectFromObject", [
    [.name "ReferencedObjects", .sign ".", .name "FieldName"]]⟩

/-- See X.681, 15.1. -/
def ObjectSetFromObjects : Production :=
  ⟨"ObjectSetFromObjects", [
    [.name "ReferencedObjects", .sign ".", .name "FieldName"]]⟩

/-- See X.681, 15.1. -/
def ReferencedObjects : Production :=
  ⟨"ReferencedObjects", [
    [.name "DefinedObject"],
    [.name "ParameterizedObject"],
    [.name "DefinedObjectSet"],
    [.name "ParameterizedObjectSet"]]⟩

/-- See X.681, C.2. -/
def InstanceOfType : Production :=
  ⟨"InstanceOfType", [
    [.word "INSTANCE", .word "OF", .name "DefinedObjectClass"]]⟩

/-- See X.681, C.8. -/
def InstanceOfValue : Production :=
  ⟨"InstanceOfValue", [
    [.name "Value"]]⟩

/-- See X.681, C.8. -/
def XMLInstanceOfValue : Production :=
  ⟨"XMLInstanceOfValue", [
    [.name "XMLValue"]]⟩

/-- All of them, in their order. -/
def productions : List Production := [
  DefinedObjectClass,
  DefinedObject,
  DefinedObjectSet,
  ExternalObjectClassReference,
  ExternalObjectReference,
  ExternalObjectSetReference,
  UsefulObjectClassReference,
  ObjectClassAssignment,
  ObjectClass,
  ObjectClassDefn,
  WithSyntaxSpec,
  FieldSpec,
  TypeFieldSpec,
  TypeOptionalitySpec,
  FixedTypeValueFieldSpec,
  ValueOptionalitySpec,
  VariableTypeValueFieldSpec,
  FixedTypeValueSetFieldSpec,
  ValueSetOptionalitySpec,
  VariableTypeValueSetFieldSpec,
  ObjectFieldSpec,
  ObjectOptionalitySpec,
  ObjectSetFieldSpec,
  ObjectSetOptionalitySpec,
  PrimitiveFieldName,
  FieldName,
  SyntaxList,
  TokenOrGroupSpec,
  OptionalGroup,
  RequiredToken,
  Literal,
  ObjectAssignment,
  Object,
  ObjectDefn,
  DefaultSyntax,
  FieldSetting,
  DefinedSyntax,
  DefinedSyntaxToken,
  Setting,
  ObjectSetAssignment,
  ObjectSet,
  ObjectSetSpec,
  ObjectSetElements,
  ObjectClassFieldType,
  ObjectClassFieldValue,
  OpenTypeFieldVal,
  FixedTypeFieldVal,
  XMLObjectClassFieldValue,
  XMLOpenTypeFieldVal,
  XMLFixedTypeFieldVal,
  InformationFromObjects,
  ValueFromObject,
  ValueSetFromObjects,
  TypeFromObject,
  ObjectFromObject,
  ObjectSetFromObjects,
  ReferencedObjects,
  InstanceOfType,
  InstanceOfValue,
  XMLInstanceOfValue]

end Crypto.Asn1.Gen.X681
