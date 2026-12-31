import Crypto.Asn1.Grammar

/-!
# The productions of X.680

Written by `asn1-gen` from the text, each by its name (see X.680). Not a file to change.
-/

namespace Crypto.Asn1.Gen.X680

/-- See X.680, 13.1. -/
def ModuleDefinition : Production :=
  ⟨"ModuleDefinition", [
    [.name "ModuleIdentifier", .word "DEFINITIONS", .name "EncodingReferenceDefault", .name "TagDefault", .name "ExtensionDefault", .sign "::=", .word "BEGIN", .name "ModuleBody", .name "EncodingControlSections", .word "END"]]⟩

/-- See X.680, 13.1. -/
def ModuleIdentifier : Production :=
  ⟨"ModuleIdentifier", [
    [.name "modulereference", .name "DefinitiveIdentification"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveIdentification : Production :=
  ⟨"DefinitiveIdentification", [
    [.name "DefinitiveOID"],
    [.name "DefinitiveOIDandIRI"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveOID : Production :=
  ⟨"DefinitiveOID", [
    [.sign "{", .name "DefinitiveObjIdComponentList", .sign "}"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveOIDandIRI : Production :=
  ⟨"DefinitiveOIDandIRI", [
    [.name "DefinitiveOID", .name "IRIValue"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveObjIdComponentList : Production :=
  ⟨"DefinitiveObjIdComponentList", [
    [.name "DefinitiveObjIdComponent"],
    [.name "DefinitiveObjIdComponent", .name "DefinitiveObjIdComponentList"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveObjIdComponent : Production :=
  ⟨"DefinitiveObjIdComponent", [
    [.name "NameForm"],
    [.name "DefinitiveNumberForm"],
    [.name "DefinitiveNameAndNumberForm"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveNumberForm : Production :=
  ⟨"DefinitiveNumberForm", [
    [.name "number"]]⟩

/-- See X.680, 13.1. -/
def DefinitiveNameAndNumberForm : Production :=
  ⟨"DefinitiveNameAndNumberForm", [
    [.name "identifier", .sign "(", .name "DefinitiveNumberForm", .sign ")"]]⟩

/-- See X.680, 13.1. -/
def EncodingReferenceDefault : Production :=
  ⟨"EncodingReferenceDefault", [
    [.name "encodingreference", .word "INSTRUCTIONS"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def TagDefault : Production :=
  ⟨"TagDefault", [
    [.word "EXPLICIT", .word "TAGS"],
    [.word "IMPLICIT", .word "TAGS"],
    [.word "AUTOMATIC", .word "TAGS"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def ExtensionDefault : Production :=
  ⟨"ExtensionDefault", [
    [.word "EXTENSIBILITY", .word "IMPLIED"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def ModuleBody : Production :=
  ⟨"ModuleBody", [
    [.name "Exports", .name "Imports", .name "AssignmentList"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def Exports : Production :=
  ⟨"Exports", [
    [.word "EXPORTS", .name "SymbolsExported", .sign ";"],
    [.word "EXPORTS", .word "ALL", .sign ";"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def SymbolsExported : Production :=
  ⟨"SymbolsExported", [
    [.name "SymbolList"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def Imports : Production :=
  ⟨"Imports", [
    [.word "IMPORTS", .name "SymbolsImported", .sign ";"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def SymbolsImported : Production :=
  ⟨"SymbolsImported", [
    [.name "SymbolsFromModuleList"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def SymbolsFromModuleList : Production :=
  ⟨"SymbolsFromModuleList", [
    [.name "SymbolsFromModule"],
    [.name "SymbolsFromModuleList", .name "SymbolsFromModule"]]⟩

/-- See X.680, 13.1. -/
def SymbolsFromModule : Production :=
  ⟨"SymbolsFromModule", [
    [.name "SymbolList", .word "FROM", .name "GlobalModuleReference", .name "SelectionOption"]]⟩

/-- See X.680, 13.1. -/
def SelectionOption : Production :=
  ⟨"SelectionOption", [
    [.name "empty"],
    [.word "WITH", .sign "SUCCESSORS"],
    [.word "WITH", .sign "DESCENDANTS"]]⟩

/-- See X.680, 13.1. -/
def GlobalModuleReference : Production :=
  ⟨"GlobalModuleReference", [
    [.name "modulereference", .name "AssignedIdentifier"]]⟩

/-- See X.680, 13.1. -/
def AssignedIdentifier : Production :=
  ⟨"AssignedIdentifier", [
    [.name "ObjectIdentifierValue"],
    [.name "DefinedValue"],
    [.name "empty"]]⟩

/-- See X.680, 13.1. -/
def SymbolList : Production :=
  ⟨"SymbolList", [
    [.name "Symbol"],
    [.name "SymbolList", .sign ",", .name "Symbol"]]⟩

/-- See X.680, 13.1. -/
def Symbol : Production :=
  ⟨"Symbol", [
    [.name "Reference"],
    [.name "ParameterizedReference"]]⟩

/-- See X.680, 13.1. -/
def Reference : Production :=
  ⟨"Reference", [
    [.name "typereference"],
    [.name "valuereference"],
    [.name "objectclassreference"],
    [.name "objectreference"],
    [.name "objectsetreference"]]⟩

/-- See X.680, 13.1. -/
def AssignmentList : Production :=
  ⟨"AssignmentList", [
    [.name "Assignment"],
    [.name "AssignmentList", .name "Assignment"]]⟩

/-- See X.680, 13.1. -/
def Assignment : Production :=
  ⟨"Assignment", [
    [.name "TypeAssignment"],
    [.name "ValueAssignment"],
    [.name "XMLValueAssignment"],
    [.name "ValueSetTypeAssignment"],
    [.name "ObjectClassAssignment"],
    [.name "ObjectAssignment"],
    [.name "ObjectSetAssignment"],
    [.name "ParameterizedAssignment"]]⟩

/-- See X.680, 14.1. -/
def DefinedType : Production :=
  ⟨"DefinedType", [
    [.name "ExternalTypeReference"],
    [.name "typereference"],
    [.name "ParameterizedType"],
    [.name "ParameterizedValueSetType"]]⟩

/-- See X.680, 14.1. -/
def DefinedValue : Production :=
  ⟨"DefinedValue", [
    [.name "ExternalValueReference"],
    [.name "valuereference"],
    [.name "ParameterizedValue"]]⟩

/-- See X.680, 14.2. -/
def NonParameterizedTypeName : Production :=
  ⟨"NonParameterizedTypeName", [
    [.name "ExternalTypeReference"],
    [.name "typereference"],
    [.name "xmlasn1typename"]]⟩

/-- See X.680, 14.6. -/
def ExternalTypeReference : Production :=
  ⟨"ExternalTypeReference", [
    [.name "modulereference", .sign ".", .name "typereference"]]⟩

/-- See X.680, 14.6. -/
def ExternalValueReference : Production :=
  ⟨"ExternalValueReference", [
    [.name "modulereference", .sign ".", .name "valuereference"]]⟩

/-- See X.680, 15.3. -/
def AbsoluteReference : Production :=
  ⟨"AbsoluteReference", [
    [.sign "@", .name "ModuleIdentifier", .sign ".", .name "ItemSpec"]]⟩

/-- See X.680, 15.3. -/
def ItemSpec : Production :=
  ⟨"ItemSpec", [
    [.name "typereference"],
    [.name "ItemId", .sign ".", .name "ComponentId"]]⟩

/-- See X.680, 15.3. -/
def ItemId : Production :=
  ⟨"ItemId", [
    [.name "ItemSpec"]]⟩

/-- See X.680, 15.3. -/
def ComponentId : Production :=
  ⟨"ComponentId", [
    [.name "identifier"],
    [.name "number"],
    [.sign "*"]]⟩

/-- See X.680, 16.1. -/
def TypeAssignment : Production :=
  ⟨"TypeAssignment", [
    [.name "typereference", .sign "::=", .name "Type"]]⟩

/-- See X.680, 16.2. -/
def ValueAssignment : Production :=
  ⟨"ValueAssignment", [
    [.name "valuereference", .name "Type", .sign "::=", .name "Value"]]⟩

/-- See X.680, 16.2. -/
def XMLValueAssignment : Production :=
  ⟨"XMLValueAssignment", [
    [.name "valuereference", .sign "::=", .name "XMLTypedValue"]]⟩

/-- See X.680, 16.2. -/
def XMLTypedValue : Production :=
  ⟨"XMLTypedValue", [
    [.sign "<", .near, .name "NonParameterizedTypeName", .sign ">", .name "XMLValue", .sign "</", .near, .name "NonParameterizedTypeName", .sign ">"],
    [.sign "<", .near, .name "NonParameterizedTypeName", .sign "/>"]]⟩

/-- See X.680, 16.6. -/
def ValueSetTypeAssignment : Production :=
  ⟨"ValueSetTypeAssignment", [
    [.name "typereference", .name "Type", .sign "::=", .name "ValueSet"]]⟩

/-- See X.680, 16.7. -/
def ValueSet : Production :=
  ⟨"ValueSet", [
    [.sign "{", .name "ElementSetSpecs", .sign "}"]]⟩

/-- See X.680, 17.1. -/
def «Type» : Production :=
  ⟨"Type", [
    [.name "BuiltinType"],
    [.name "ReferencedType"],
    [.name "ConstrainedType"]]⟩

/-- See X.680, 17.2. -/
def BuiltinType : Production :=
  ⟨"BuiltinType", [
    [.name "BitStringType"],
    [.name "BooleanType"],
    [.name "CharacterStringType"],
    [.name "ChoiceType"],
    [.name "DateType"],
    [.name "DateTimeType"],
    [.name "DurationType"],
    [.name "EmbeddedPDVType"],
    [.name "EnumeratedType"],
    [.name "ExternalType"],
    [.name "InstanceOfType"],
    [.name "IntegerType"],
    [.name "IRIType"],
    [.name "NullType"],
    [.name "ObjectClassFieldType"],
    [.name "ObjectIdentifierType"],
    [.name "OctetStringType"],
    [.name "RealType"],
    [.name "RelativeIRIType"],
    [.name "RelativeOIDType"],
    [.name "SequenceType"],
    [.name "SequenceOfType"],
    [.name "SetType"],
    [.name "SetOfType"],
    [.name "PrefixedType"],
    [.name "TimeType"],
    [.name "TimeOfDayType"]]⟩

/-- See X.680, 17.3. -/
def ReferencedType : Production :=
  ⟨"ReferencedType", [
    [.name "DefinedType"],
    [.name "UsefulType"],
    [.name "SelectionType"],
    [.name "TypeFromObject"],
    [.name "ValueSetFromObjects"]]⟩

/-- See X.680, 17.5. -/
def NamedType : Production :=
  ⟨"NamedType", [
    [.name "identifier", .name "Type"]]⟩

/-- See X.680, 17.7. -/
def Value : Production :=
  ⟨"Value", [
    [.name "BuiltinValue"],
    [.name "ReferencedValue"],
    [.name "ObjectClassFieldValue"]]⟩

/-- See X.680, 17.7. -/
def XMLValue : Production :=
  ⟨"XMLValue", [
    [.name "XMLBuiltinValue"],
    [.name "XMLObjectClassFieldValue"]]⟩

/-- See X.680, 17.9. -/
def BuiltinValue : Production :=
  ⟨"BuiltinValue", [
    [.name "BitStringValue"],
    [.name "BooleanValue"],
    [.name "CharacterStringValue"],
    [.name "ChoiceValue"],
    [.name "EmbeddedPDVValue"],
    [.name "EnumeratedValue"],
    [.name "ExternalValue"],
    [.name "InstanceOfValue"],
    [.name "IntegerValue"],
    [.name "IRIValue"],
    [.name "NullValue"],
    [.name "ObjectIdentifierValue"],
    [.name "OctetStringValue"],
    [.name "RealValue"],
    [.name "RelativeIRIValue"],
    [.name "RelativeOIDValue"],
    [.name "SequenceValue"],
    [.name "SequenceOfValue"],
    [.name "SetValue"],
    [.name "SetOfValue"],
    [.name "PrefixedValue"],
    [.name "TimeValue"]]⟩

/-- See X.680, 17.10. -/
def XMLBuiltinValue : Production :=
  ⟨"XMLBuiltinValue", [
    [.name "XMLBitStringValue"],
    [.name "XMLBooleanValue"],
    [.name "XMLCharacterStringValue"],
    [.name "XMLChoiceValue"],
    [.name "XMLEmbeddedPDVValue"],
    [.name "XMLEnumeratedValue"],
    [.name "XMLExternalValue"],
    [.name "XMLInstanceOfValue"],
    [.name "XMLIntegerValue"],
    [.name "XMLIRIValue"],
    [.name "XMLNullValue"],
    [.name "XMLObjectIdentifierValue"],
    [.name "XMLOctetStringValue"],
    [.name "XMLRealValue"],
    [.name "XMLRelativeIRIValue"],
    [.name "XMLRelativeOIDValue"],
    [.name "XMLSequenceValue"],
    [.name "XMLSequenceOfValue"],
    [.name "XMLSetValue"],
    [.name "XMLSetOfValue"],
    [.name "XMLPrefixedValue"],
    [.name "XMLTimeValue"]]⟩

/-- See X.680, 17.11. -/
def ReferencedValue : Production :=
  ⟨"ReferencedValue", [
    [.name "DefinedValue"],
    [.name "ValueFromObject"]]⟩

/-- See X.680, 17.13. -/
def NamedValue : Production :=
  ⟨"NamedValue", [
    [.name "identifier", .name "Value"]]⟩

/-- See X.680, 17.13. -/
def XMLNamedValue : Production :=
  ⟨"XMLNamedValue", [
    [.sign "<", .near, .name "identifier", .sign ">", .name "XMLValue", .sign "</", .near, .name "identifier", .sign ">"]]⟩

/-- See X.680, 18.1. -/
def BooleanType : Production :=
  ⟨"BooleanType", [
    [.word "BOOLEAN"]]⟩

/-- See X.680, 18.3. -/
def BooleanValue : Production :=
  ⟨"BooleanValue", [
    [.word "TRUE"],
    [.word "FALSE"]]⟩

/-- See X.680, 18.3. -/
def XMLBooleanValue : Production :=
  ⟨"XMLBooleanValue", [
    [.name "EmptyElementBoolean"],
    [.name "TextBoolean"]]⟩

/-- See X.680, 18.3. -/
def EmptyElementBoolean : Production :=
  ⟨"EmptyElementBoolean", [
    [.sign "<", .near, .sign "true", .sign "/>"],
    [.sign "<", .near, .sign "false", .sign "/>"]]⟩

/-- See X.680, 18.3. -/
def TextBoolean : Production :=
  ⟨"TextBoolean", [
    [.name "extended-true"],
    [.name "extended-false"]]⟩

/-- See X.680, 19.1. -/
def IntegerType : Production :=
  ⟨"IntegerType", [
    [.word "INTEGER"],
    [.word "INTEGER", .sign "{", .name "NamedNumberList", .sign "}"]]⟩

/-- See X.680, 19.1. -/
def NamedNumberList : Production :=
  ⟨"NamedNumberList", [
    [.name "NamedNumber"],
    [.name "NamedNumberList", .sign ",", .name "NamedNumber"]]⟩

/-- See X.680, 19.1. -/
def NamedNumber : Production :=
  ⟨"NamedNumber", [
    [.name "identifier", .sign "(", .name "SignedNumber", .sign ")"],
    [.name "identifier", .sign "(", .name "DefinedValue", .sign ")"]]⟩

/-- See X.680, 19.1. -/
def SignedNumber : Production :=
  ⟨"SignedNumber", [
    [.name "number"],
    [.sign "-", .name "number"]]⟩

/-- See X.680, 19.9. -/
def IntegerValue : Production :=
  ⟨"IntegerValue", [
    [.name "SignedNumber"],
    [.name "identifier"]]⟩

/-- See X.680, 19.9. -/
def XMLIntegerValue : Production :=
  ⟨"XMLIntegerValue", [
    [.name "XMLSignedNumber"],
    [.name "EmptyElementInteger"],
    [.name "TextInteger"]]⟩

/-- See X.680, 19.9. -/
def XMLSignedNumber : Production :=
  ⟨"XMLSignedNumber", [
    [.name "number"],
    [.sign "-", .near, .name "number"]]⟩

/-- See X.680, 19.9. -/
def EmptyElementInteger : Production :=
  ⟨"EmptyElementInteger", [
    [.sign "<", .near, .name "identifier", .sign "/>"]]⟩

/-- See X.680, 19.9. -/
def TextInteger : Production :=
  ⟨"TextInteger", [
    [.name "identifier"]]⟩

/-- See X.680, 20.1. -/
def EnumeratedType : Production :=
  ⟨"EnumeratedType", [
    [.word "ENUMERATED", .sign "{", .name "Enumerations", .sign "}"]]⟩

/-- See X.680, 20.1. -/
def Enumerations : Production :=
  ⟨"Enumerations", [
    [.name "RootEnumeration"],
    [.name "RootEnumeration", .sign ",", .sign "...", .name "ExceptionSpec"],
    [.name "RootEnumeration", .sign ",", .sign "...", .name "ExceptionSpec", .sign ",", .name "AdditionalEnumeration"]]⟩

/-- See X.680, 20.1. -/
def RootEnumeration : Production :=
  ⟨"RootEnumeration", [
    [.name "Enumeration"]]⟩

/-- See X.680, 20.1. -/
def AdditionalEnumeration : Production :=
  ⟨"AdditionalEnumeration", [
    [.name "Enumeration"]]⟩

/-- See X.680, 20.1. -/
def Enumeration : Production :=
  ⟨"Enumeration", [
    [.name "EnumerationItem"],
    [.name "EnumerationItem", .sign ",", .name "Enumeration"]]⟩

/-- See X.680, 20.1. -/
def EnumerationItem : Production :=
  ⟨"EnumerationItem", [
    [.name "identifier"],
    [.name "NamedNumber"]]⟩

/-- See X.680, 20.8. -/
def EnumeratedValue : Production :=
  ⟨"EnumeratedValue", [
    [.name "identifier"]]⟩

/-- See X.680, 20.8. -/
def XMLEnumeratedValue : Production :=
  ⟨"XMLEnumeratedValue", [
    [.name "EmptyElementEnumerated"],
    [.name "TextEnumerated"]]⟩

/-- See X.680, 20.8. -/
def EmptyElementEnumerated : Production :=
  ⟨"EmptyElementEnumerated", [
    [.sign "<", .near, .name "identifier", .sign "/>"]]⟩

/-- See X.680, 20.8. -/
def TextEnumerated : Production :=
  ⟨"TextEnumerated", [
    [.name "identifier"]]⟩

/-- See X.680, 21.1. -/
def RealType : Production :=
  ⟨"RealType", [
    [.word "REAL"]]⟩

/-- See X.680, 21.6. -/
def RealValue : Production :=
  ⟨"RealValue", [
    [.name "NumericRealValue"],
    [.name "SpecialRealValue"]]⟩

/-- See X.680, 21.6. -/
def NumericRealValue : Production :=
  ⟨"NumericRealValue", [
    [.name "realnumber"],
    [.sign "-", .name "realnumber"],
    [.name "SequenceValue"]]⟩

/-- See X.680, 21.6. -/
def SpecialRealValue : Production :=
  ⟨"SpecialRealValue", [
    [.word "PLUS-INFINITY"],
    [.word "MINUS-INFINITY"],
    [.word "NOT-A-NUMBER"]]⟩

/-- See X.680, 21.6. -/
def XMLRealValue : Production :=
  ⟨"XMLRealValue", [
    [.name "XMLNumericRealValue"],
    [.name "XMLSpecialRealValue"]]⟩

/-- See X.680, 21.6. -/
def XMLNumericRealValue : Production :=
  ⟨"XMLNumericRealValue", [
    [.name "realnumber"],
    [.sign "-", .near, .name "realnumber"]]⟩

/-- See X.680, 21.6. -/
def XMLSpecialRealValue : Production :=
  ⟨"XMLSpecialRealValue", [
    [.name "EmptyElementReal"],
    [.name "TextReal"]]⟩

/-- See X.680, 21.6. -/
def EmptyElementReal : Production :=
  ⟨"EmptyElementReal", [
    [.sign "<", .near, .word "PLUS-INFINITY", .sign "/>"],
    [.sign "<", .near, .word "MINUS-INFINITY", .sign "/>"],
    [.sign "<", .near, .word "NOT-A-NUMBER", .sign "/>"]]⟩

/-- See X.680, 21.6. -/
def TextReal : Production :=
  ⟨"TextReal", [
    [.sign "INF"],
    [.sign "-", .near, .sign "INF"],
    [.sign "NaN"]]⟩

/-- See X.680, 22.1. -/
def BitStringType : Production :=
  ⟨"BitStringType", [
    [.word "BIT", .word "STRING"],
    [.word "BIT", .word "STRING", .sign "{", .name "NamedBitList", .sign "}"]]⟩

/-- See X.680, 22.1. -/
def NamedBitList : Production :=
  ⟨"NamedBitList", [
    [.name "NamedBit"],
    [.name "NamedBitList", .sign ",", .name "NamedBit"]]⟩

/-- See X.680, 22.1. -/
def NamedBit : Production :=
  ⟨"NamedBit", [
    [.name "identifier", .sign "(", .name "number", .sign ")"],
    [.name "identifier", .sign "(", .name "DefinedValue", .sign ")"]]⟩

/-- See X.680, 22.9. -/
def BitStringValue : Production :=
  ⟨"BitStringValue", [
    [.name "bstring"],
    [.name "hstring"],
    [.sign "{", .name "IdentifierList", .sign "}"],
    [.sign "{", .sign "}"],
    [.word "CONTAINING", .name "Value"]]⟩

/-- See X.680, 22.9. -/
def IdentifierList : Production :=
  ⟨"IdentifierList", [
    [.name "identifier"],
    [.name "IdentifierList", .sign ",", .name "identifier"]]⟩

/-- See X.680, 22.9. -/
def XMLBitStringValue : Production :=
  ⟨"XMLBitStringValue", [
    [.name "XMLTypedValue"],
    [.name "xmlbstring"],
    [.name "XMLIdentifierList"],
    [.name "empty"]]⟩

/-- See X.680, 22.9. -/
def XMLIdentifierList : Production :=
  ⟨"XMLIdentifierList", [
    [.name "EmptyElementList"],
    [.name "TextList"]]⟩

/-- See X.680, 22.9. -/
def EmptyElementList : Production :=
  ⟨"EmptyElementList", [
    [.sign "<", .near, .name "identifier", .sign "/>"],
    [.name "EmptyElementList", .sign "<", .near, .name "identifier", .sign "/>"]]⟩

/-- See X.680, 22.9. -/
def TextList : Production :=
  ⟨"TextList", [
    [.name "identifier"],
    [.name "TextList", .name "identifier"]]⟩

/-- See X.680, 23.1. -/
def OctetStringType : Production :=
  ⟨"OctetStringType", [
    [.word "OCTET", .word "STRING"]]⟩

/-- See X.680, 23.3. -/
def OctetStringValue : Production :=
  ⟨"OctetStringValue", [
    [.name "bstring"],
    [.name "hstring"],
    [.word "CONTAINING", .name "Value"]]⟩

/-- See X.680, 23.3. -/
def XMLOctetStringValue : Production :=
  ⟨"XMLOctetStringValue", [
    [.name "XMLTypedValue"],
    [.name "xmlhstring"]]⟩

/-- See X.680, 24.1. -/
def NullType : Production :=
  ⟨"NullType", [
    [.word "NULL"]]⟩

/-- See X.680, 24.3. -/
def NullValue : Production :=
  ⟨"NullValue", [
    [.word "NULL"]]⟩

/-- See X.680, 24.3. -/
def XMLNullValue : Production :=
  ⟨"XMLNullValue", [
    [.name "empty"]]⟩

/-- See X.680, 25.1. -/
def SequenceType : Production :=
  ⟨"SequenceType", [
    [.word "SEQUENCE", .sign "{", .sign "}"],
    [.word "SEQUENCE", .sign "{", .name "ExtensionAndException", .name "OptionalExtensionMarker", .sign "}"],
    [.word "SEQUENCE", .sign "{", .name "ComponentTypeLists", .sign "}"]]⟩

/-- See X.680, 25.1. -/
def ExtensionAndException : Production :=
  ⟨"ExtensionAndException", [
    [.sign "..."],
    [.sign "...", .name "ExceptionSpec"]]⟩

/-- See X.680, 25.1. -/
def OptionalExtensionMarker : Production :=
  ⟨"OptionalExtensionMarker", [
    [.sign ",", .sign "..."],
    [.name "empty"]]⟩

/-- See X.680, 25.1. -/
def ComponentTypeLists : Production :=
  ⟨"ComponentTypeLists", [
    [.name "RootComponentTypeList"],
    [.name "RootComponentTypeList", .sign ",", .name "ExtensionAndException", .name "ExtensionAdditions", .name "OptionalExtensionMarker"],
    [.name "RootComponentTypeList", .sign ",", .name "ExtensionAndException", .name "ExtensionAdditions", .name "ExtensionEndMarker", .sign ",", .name "RootComponentTypeList"],
    [.name "ExtensionAndException", .name "ExtensionAdditions", .name "ExtensionEndMarker", .sign ",", .name "RootComponentTypeList"],
    [.name "ExtensionAndException", .name "ExtensionAdditions", .name "OptionalExtensionMarker"]]⟩

/-- See X.680, 25.1. -/
def RootComponentTypeList : Production :=
  ⟨"RootComponentTypeList", [
    [.name "ComponentTypeList"]]⟩

/-- See X.680, 25.1. -/
def ExtensionEndMarker : Production :=
  ⟨"ExtensionEndMarker", [
    [.sign ",", .sign "..."]]⟩

/-- See X.680, 25.1. -/
def ExtensionAdditions : Production :=
  ⟨"ExtensionAdditions", [
    [.sign ",", .name "ExtensionAdditionList"],
    [.name "empty"]]⟩

/-- See X.680, 25.1. -/
def ExtensionAdditionList : Production :=
  ⟨"ExtensionAdditionList", [
    [.name "ExtensionAddition"],
    [.name "ExtensionAdditionList", .sign ",", .name "ExtensionAddition"]]⟩

/-- See X.680, 25.1. -/
def ExtensionAddition : Production :=
  ⟨"ExtensionAddition", [
    [.name "ComponentType"],
    [.name "ExtensionAdditionGroup"]]⟩

/-- See X.680, 25.1. -/
def ExtensionAdditionGroup : Production :=
  ⟨"ExtensionAdditionGroup", [
    [.sign "[[", .name "VersionNumber", .name "ComponentTypeList", .sign "]]"]]⟩

/-- See X.680, 25.1. -/
def VersionNumber : Production :=
  ⟨"VersionNumber", [
    [.name "empty"],
    [.name "number", .sign ":"]]⟩

/-- See X.680, 25.1. -/
def ComponentTypeList : Production :=
  ⟨"ComponentTypeList", [
    [.name "ComponentType"],
    [.name "ComponentTypeList", .sign ",", .name "ComponentType"]]⟩

/-- See X.680, 25.1. -/
def ComponentType : Production :=
  ⟨"ComponentType", [
    [.name "NamedType"],
    [.name "NamedType", .word "OPTIONAL"],
    [.name "NamedType", .word "DEFAULT", .name "Value"],
    [.word "COMPONENTS", .word "OF", .name "Type"]]⟩

/-- See X.680, 25.18. -/
def SequenceValue : Production :=
  ⟨"SequenceValue", [
    [.sign "{", .name "ComponentValueList", .sign "}"],
    [.sign "{", .sign "}"]]⟩

/-- See X.680, 25.18. -/
def ComponentValueList : Production :=
  ⟨"ComponentValueList", [
    [.name "NamedValue"],
    [.name "ComponentValueList", .sign ",", .name "NamedValue"]]⟩

/-- See X.680, 25.18. -/
def XMLSequenceValue : Production :=
  ⟨"XMLSequenceValue", [
    [.name "XMLComponentValueList"],
    [.name "empty"]]⟩

/-- See X.680, 25.18. -/
def XMLComponentValueList : Production :=
  ⟨"XMLComponentValueList", [
    [.name "XMLNamedValue"],
    [.name "XMLComponentValueList", .name "XMLNamedValue"]]⟩

/-- See X.680, 26.1. -/
def SequenceOfType : Production :=
  ⟨"SequenceOfType", [
    [.word "SEQUENCE", .word "OF", .name "Type"],
    [.word "SEQUENCE", .word "OF", .name "NamedType"]]⟩

/-- See X.680, 26.3. -/
def SequenceOfValue : Production :=
  ⟨"SequenceOfValue", [
    [.sign "{", .name "ValueList", .sign "}"],
    [.sign "{", .name "NamedValueList", .sign "}"],
    [.sign "{", .sign "}"]]⟩

/-- See X.680, 26.3. -/
def ValueList : Production :=
  ⟨"ValueList", [
    [.name "Value"],
    [.name "ValueList", .sign ",", .name "Value"]]⟩

/-- See X.680, 26.3. -/
def NamedValueList : Production :=
  ⟨"NamedValueList", [
    [.name "NamedValue"],
    [.name "NamedValueList", .sign ",", .name "NamedValue"]]⟩

/-- See X.680, 26.3. -/
def XMLSequenceOfValue : Production :=
  ⟨"XMLSequenceOfValue", [
    [.name "XMLValueList"],
    [.name "XMLDelimitedItemList"],
    [.name "empty"]]⟩

/-- See X.680, 26.3. -/
def XMLValueList : Production :=
  ⟨"XMLValueList", [
    [.name "XMLValueOrEmpty"],
    [.name "XMLValueOrEmpty", .name "XMLValueList"]]⟩

/-- See X.680, 26.3. -/
def XMLValueOrEmpty : Production :=
  ⟨"XMLValueOrEmpty", [
    [.name "XMLValue"],
    [.sign "<", .near, .name "NonParameterizedTypeName", .sign "/>"]]⟩

/-- See X.680, 26.3. -/
def XMLDelimitedItemList : Production :=
  ⟨"XMLDelimitedItemList", [
    [.name "XMLDelimitedItem"],
    [.name "XMLDelimitedItem", .name "XMLDelimitedItemList"]]⟩

/-- See X.680, 26.3. -/
def XMLDelimitedItem : Production :=
  ⟨"XMLDelimitedItem", [
    [.sign "<", .near, .name "NonParameterizedTypeName", .sign ">", .name "XMLValue", .sign "</", .near, .name "NonParameterizedTypeName", .sign ">"],
    [.sign "<", .near, .name "identifier", .sign ">", .name "XMLValue", .sign "</", .near, .name "identifier", .sign ">"]]⟩

/-- See X.680, 27.1. -/
def SetType : Production :=
  ⟨"SetType", [
    [.word "SET", .sign "{", .sign "}"],
    [.word "SET", .sign "{", .name "ExtensionAndException", .name "OptionalExtensionMarker", .sign "}"],
    [.word "SET", .sign "{", .name "ComponentTypeLists", .sign "}"]]⟩

/-- See X.680, 27.7. -/
def SetValue : Production :=
  ⟨"SetValue", [
    [.sign "{", .name "ComponentValueList", .sign "}"],
    [.sign "{", .sign "}"]]⟩

/-- See X.680, 27.7. -/
def XMLSetValue : Production :=
  ⟨"XMLSetValue", [
    [.name "XMLComponentValueList"],
    [.name "empty"]]⟩

/-- See X.680, 28.1. -/
def SetOfType : Production :=
  ⟨"SetOfType", [
    [.word "SET", .word "OF", .name "Type"],
    [.word "SET", .word "OF", .name "NamedType"]]⟩

/-- See X.680, 28.3. -/
def SetOfValue : Production :=
  ⟨"SetOfValue", [
    [.sign "{", .name "ValueList", .sign "}"],
    [.sign "{", .name "NamedValueList", .sign "}"],
    [.sign "{", .sign "}"]]⟩

/-- See X.680, 28.3. -/
def XMLSetOfValue : Production :=
  ⟨"XMLSetOfValue", [
    [.name "XMLValueList"],
    [.name "XMLDelimitedItemList"],
    [.name "empty"]]⟩

/-- See X.680, 29.1. -/
def ChoiceType : Production :=
  ⟨"ChoiceType", [
    [.word "CHOICE", .sign "{", .name "AlternativeTypeLists", .sign "}"]]⟩

/-- See X.680, 29.1. -/
def AlternativeTypeLists : Production :=
  ⟨"AlternativeTypeLists", [
    [.name "RootAlternativeTypeList"],
    [.name "RootAlternativeTypeList", .sign ",", .name "ExtensionAndException", .name "ExtensionAdditionAlternatives", .name "OptionalExtensionMarker"]]⟩

/-- See X.680, 29.1. -/
def RootAlternativeTypeList : Production :=
  ⟨"RootAlternativeTypeList", [
    [.name "AlternativeTypeList"]]⟩

/-- See X.680, 29.1. -/
def ExtensionAdditionAlternatives : Production :=
  ⟨"ExtensionAdditionAlternatives", [
    [.sign ",", .name "ExtensionAdditionAlternativesList"],
    [.name "empty"]]⟩

/-- See X.680, 29.1. -/
def ExtensionAdditionAlternativesList : Production :=
  ⟨"ExtensionAdditionAlternativesList", [
    [.name "ExtensionAdditionAlternative"],
    [.name "ExtensionAdditionAlternativesList", .sign ",", .name "ExtensionAdditionAlternative"]]⟩

/-- See X.680, 29.1. -/
def ExtensionAdditionAlternative : Production :=
  ⟨"ExtensionAdditionAlternative", [
    [.name "ExtensionAdditionAlternativesGroup"],
    [.name "NamedType"]]⟩

/-- See X.680, 29.1. -/
def ExtensionAdditionAlternativesGroup : Production :=
  ⟨"ExtensionAdditionAlternativesGroup", [
    [.sign "[[", .name "VersionNumber", .name "AlternativeTypeList", .sign "]]"]]⟩

/-- See X.680, 29.1. -/
def AlternativeTypeList : Production :=
  ⟨"AlternativeTypeList", [
    [.name "NamedType"],
    [.name "AlternativeTypeList", .sign ",", .name "NamedType"]]⟩

/-- See X.680, 29.11. -/
def ChoiceValue : Production :=
  ⟨"ChoiceValue", [
    [.name "identifier", .sign ":", .name "Value"]]⟩

/-- See X.680, 29.11. -/
def XMLChoiceValue : Production :=
  ⟨"XMLChoiceValue", [
    [.sign "<", .near, .name "identifier", .sign ">", .name "XMLValue", .sign "</", .near, .name "identifier", .sign ">"]]⟩

/-- See X.680, 30.1. -/
def SelectionType : Production :=
  ⟨"SelectionType", [
    [.name "identifier", .sign "<", .name "Type"]]⟩

/-- See X.680, 31.1.5. -/
def PrefixedType : Production :=
  ⟨"PrefixedType", [
    [.name "TaggedType"],
    [.name "EncodingPrefixedType"]]⟩

/-- See X.680, 31.1.6. -/
def PrefixedValue : Production :=
  ⟨"PrefixedValue", [
    [.name "Value"]]⟩

/-- See X.680, 31.1.6. -/
def XMLPrefixedValue : Production :=
  ⟨"XMLPrefixedValue", [
    [.name "XMLValue"]]⟩

/-- See X.680, 31.2.1. -/
def TaggedType : Production :=
  ⟨"TaggedType", [
    [.name "Tag", .name "Type"],
    [.name "Tag", .word "IMPLICIT", .name "Type"],
    [.name "Tag", .word "EXPLICIT", .name "Type"]]⟩

/-- See X.680, 31.2.1. -/
def Tag : Production :=
  ⟨"Tag", [
    [.sign "[", .name "EncodingReference", .name "Class", .name "ClassNumber", .sign "]"]]⟩

/-- See X.680, 31.2.1. -/
def EncodingReference : Production :=
  ⟨"EncodingReference", [
    [.name "encodingreference", .sign ":"],
    [.name "empty"]]⟩

/-- See X.680, 31.2.1. -/
def ClassNumber : Production :=
  ⟨"ClassNumber", [
    [.name "number"],
    [.name "DefinedValue"]]⟩

/-- See X.680, 31.2.1. -/
def Class : Production :=
  ⟨"Class", [
    [.word "UNIVERSAL"],
    [.word "APPLICATION"],
    [.word "PRIVATE"],
    [.name "empty"]]⟩

/-- See X.680, 31.3.1. -/
def EncodingPrefixedType : Production :=
  ⟨"EncodingPrefixedType", [
    [.name "EncodingPrefix", .name "Type"]]⟩

/-- See X.680, 31.3.1. -/
def EncodingPrefix : Production :=
  ⟨"EncodingPrefix", [
    [.sign "[", .name "EncodingReference", .name "EncodingInstruction", .sign "]"]]⟩

/-- See X.680, 32.1. -/
def ObjectIdentifierType : Production :=
  ⟨"ObjectIdentifierType", [
    [.word "OBJECT", .word "IDENTIFIER"]]⟩

/-- See X.680, 32.3. -/
def ObjectIdentifierValue : Production :=
  ⟨"ObjectIdentifierValue", [
    [.sign "{", .name "ObjIdComponentsList", .sign "}"],
    [.sign "{", .name "DefinedValue", .name "ObjIdComponentsList", .sign "}"]]⟩

/-- See X.680, 32.3. -/
def ObjIdComponentsList : Production :=
  ⟨"ObjIdComponentsList", [
    [.name "ObjIdComponents"],
    [.name "ObjIdComponents", .name "ObjIdComponentsList"]]⟩

/-- See X.680, 32.3. -/
def ObjIdComponents : Production :=
  ⟨"ObjIdComponents", [
    [.name "NameForm"],
    [.name "NumberForm"],
    [.name "NameAndNumberForm"],
    [.name "DefinedValue"]]⟩

/-- See X.680, 32.3. -/
def NameForm : Production :=
  ⟨"NameForm", [
    [.name "identifier"]]⟩

/-- See X.680, 32.3. -/
def NumberForm : Production :=
  ⟨"NumberForm", [
    [.name "number"],
    [.name "DefinedValue"]]⟩

/-- See X.680, 32.3. -/
def NameAndNumberForm : Production :=
  ⟨"NameAndNumberForm", [
    [.name "identifier", .sign "(", .name "NumberForm", .sign ")"]]⟩

/-- See X.680, 32.3. -/
def XMLObjectIdentifierValue : Production :=
  ⟨"XMLObjectIdentifierValue", [
    [.name "XMLObjIdComponentList"]]⟩

/-- See X.680, 32.3. -/
def XMLObjIdComponentList : Production :=
  ⟨"XMLObjIdComponentList", [
    [.name "XMLObjIdComponent"],
    [.name "XMLObjIdComponent", .near, .sign ".", .near, .name "XMLObjIdComponentList"]]⟩

/-- See X.680, 32.3. -/
def XMLObjIdComponent : Production :=
  ⟨"XMLObjIdComponent", [
    [.name "NameForm"],
    [.name "XMLNumberForm"],
    [.name "XMLNameAndNumberForm"]]⟩

/-- See X.680, 32.3. -/
def XMLNumberForm : Production :=
  ⟨"XMLNumberForm", [
    [.name "number"]]⟩

/-- See X.680, 32.3. -/
def XMLNameAndNumberForm : Production :=
  ⟨"XMLNameAndNumberForm", [
    [.name "identifier", .near, .sign "(", .near, .name "XMLNumberForm", .near, .sign ")"]]⟩

/-- See X.680, 33.1. -/
def RelativeOIDType : Production :=
  ⟨"RelativeOIDType", [
    [.word "RELATIVE-OID"]]⟩

/-- See X.680, 33.3. -/
def RelativeOIDValue : Production :=
  ⟨"RelativeOIDValue", [
    [.sign "{", .name "RelativeOIDComponentsList", .sign "}"]]⟩

/-- See X.680, 33.3. -/
def RelativeOIDComponentsList : Production :=
  ⟨"RelativeOIDComponentsList", [
    [.name "RelativeOIDComponents"],
    [.name "RelativeOIDComponents", .name "RelativeOIDComponentsList"]]⟩

/-- See X.680, 33.3. -/
def RelativeOIDComponents : Production :=
  ⟨"RelativeOIDComponents", [
    [.name "NumberForm"],
    [.name "NameAndNumberForm"],
    [.name "DefinedValue"]]⟩

/-- See X.680, 33.3. -/
def XMLRelativeOIDValue : Production :=
  ⟨"XMLRelativeOIDValue", [
    [.name "XMLRelativeOIDComponentList"]]⟩

/-- See X.680, 33.3. -/
def XMLRelativeOIDComponentList : Production :=
  ⟨"XMLRelativeOIDComponentList", [
    [.name "XMLRelativeOIDComponent"],
    [.name "XMLRelativeOIDComponent", .near, .sign ".", .near, .name "XMLRelativeOIDComponentList"]]⟩

/-- See X.680, 33.3. -/
def XMLRelativeOIDComponent : Production :=
  ⟨"XMLRelativeOIDComponent", [
    [.name "XMLNumberForm"],
    [.name "XMLNameAndNumberForm"]]⟩

/-- See X.680, 34.1. -/
def IRIType : Production :=
  ⟨"IRIType", [
    [.word "OID-IRI"]]⟩

/-- See X.680, 34.3. -/
def IRIValue : Production :=
  ⟨"IRIValue", [
    [.sign "\"", .name "FirstArcIdentifier", .name "SubsequentArcIdentifier", .sign "\""]]⟩

/-- See X.680, 34.3. -/
def FirstArcIdentifier : Production :=
  ⟨"FirstArcIdentifier", [
    [.sign "/", .name "ArcIdentifier"]]⟩

/-- See X.680, 34.3. -/
def SubsequentArcIdentifier : Production :=
  ⟨"SubsequentArcIdentifier", [
    [.sign "/", .name "ArcIdentifier", .name "SubsequentArcIdentifier"],
    [.name "empty"]]⟩

/-- See X.680, 34.3. -/
def ArcIdentifier : Production :=
  ⟨"ArcIdentifier", [
    [.name "integerUnicodeLabel"],
    [.name "non-integerUnicodeLabel"]]⟩

/-- See X.680, 34.3. -/
def XMLIRIValue : Production :=
  ⟨"XMLIRIValue", [
    [.name "FirstArcIdentifier", .name "SubsequentArcIdentifier"]]⟩

/-- See X.680, 35.1. -/
def RelativeIRIType : Production :=
  ⟨"RelativeIRIType", [
    [.word "RELATIVE-OID-IRI"]]⟩

/-- See X.680, 35.3. -/
def RelativeIRIValue : Production :=
  ⟨"RelativeIRIValue", [
    [.sign "\"", .name "FirstRelativeArcIdentifier", .name "SubsequentArcIdentifier", .sign "\""]]⟩

/-- See X.680, 35.3. -/
def FirstRelativeArcIdentifier : Production :=
  ⟨"FirstRelativeArcIdentifier", [
    [.name "ArcIdentifier"]]⟩

/-- See X.680, 35.3. -/
def XMLRelativeIRIValue : Production :=
  ⟨"XMLRelativeIRIValue", [
    [.name "FirstRelativeArcIdentifier", .name "SubsequentArcIdentifier"]]⟩

/-- See X.680, 36.1. -/
def EmbeddedPDVType : Production :=
  ⟨"EmbeddedPDVType", [
    [.word "EMBEDDED", .word "PDV"]]⟩

/-- See X.680, 36.8. -/
def EmbeddedPDVValue : Production :=
  ⟨"EmbeddedPDVValue", [
    [.name "SequenceValue"]]⟩

/-- See X.680, 36.8. -/
def XMLEmbeddedPDVValue : Production :=
  ⟨"XMLEmbeddedPDVValue", [
    [.name "XMLSequenceValue"]]⟩

/-- See X.680, 37.1. -/
def ExternalType : Production :=
  ⟨"ExternalType", [
    [.word "EXTERNAL"]]⟩

/-- See X.680, 37.7. -/
def ExternalValue : Production :=
  ⟨"ExternalValue", [
    [.name "SequenceValue"]]⟩

/-- See X.680, 37.7. -/
def XMLExternalValue : Production :=
  ⟨"XMLExternalValue", [
    [.name "XMLSequenceValue"]]⟩

/-- See X.680, 38.1.1. -/
def TimeType : Production :=
  ⟨"TimeType", [
    [.word "TIME"]]⟩

/-- See X.680, 38.3.2. -/
def TimeValue : Production :=
  ⟨"TimeValue", [
    [.name "tstring"]]⟩

/-- See X.680, 38.3.2. -/
def XMLTimeValue : Production :=
  ⟨"XMLTimeValue", [
    [.name "xmltstring"]]⟩

/-- See X.680, 38.4.1. -/
def DateType : Production :=
  ⟨"DateType", [
    [.word "DATE"]]⟩

/-- See X.680, 38.4.2. -/
def TimeOfDayType : Production :=
  ⟨"TimeOfDayType", [
    [.word "TIME-OF-DAY"]]⟩

/-- See X.680, 38.4.3. -/
def DateTimeType : Production :=
  ⟨"DateTimeType", [
    [.word "DATE-TIME"]]⟩

/-- See X.680, 38.4.4. -/
def DurationType : Production :=
  ⟨"DurationType", [
    [.word "DURATION"]]⟩

/-- See X.680, 40.1. -/
def CharacterStringType : Production :=
  ⟨"CharacterStringType", [
    [.name "RestrictedCharacterStringType"],
    [.name "UnrestrictedCharacterStringType"]]⟩

/-- See X.680, 40.3. -/
def CharacterStringValue : Production :=
  ⟨"CharacterStringValue", [
    [.name "RestrictedCharacterStringValue"],
    [.name "UnrestrictedCharacterStringValue"]]⟩

/-- See X.680, 40.3. -/
def XMLCharacterStringValue : Production :=
  ⟨"XMLCharacterStringValue", [
    [.name "XMLRestrictedCharacterStringValue"],
    [.name "XMLUnrestrictedCharacterStringValue"]]⟩

/-- See X.680, 41. -/
def RestrictedCharacterStringType : Production :=
  ⟨"RestrictedCharacterStringType", [
    [.word "BMPString"],
    [.word "GeneralString"],
    [.word "GraphicString"],
    [.word "IA5String"],
    [.word "ISO646String"],
    [.word "NumericString"],
    [.word "PrintableString"],
    [.word "TeletexString"],
    [.word "T61String"],
    [.word "UniversalString"],
    [.word "UTF8String"],
    [.word "VideotexString"],
    [.word "VisibleString"]]⟩

/-- See X.680, 41.8. -/
def RestrictedCharacterStringValue : Production :=
  ⟨"RestrictedCharacterStringValue", [
    [.name "cstring"],
    [.name "CharacterStringList"],
    [.name "Quadruple"],
    [.name "Tuple"]]⟩

/-- See X.680, 41.8. -/
def CharacterStringList : Production :=
  ⟨"CharacterStringList", [
    [.sign "{", .name "CharSyms", .sign "}"]]⟩

/-- See X.680, 41.8. -/
def CharSyms : Production :=
  ⟨"CharSyms", [
    [.name "CharsDefn"],
    [.name "CharSyms", .sign ",", .name "CharsDefn"]]⟩

/-- See X.680, 41.8. -/
def CharsDefn : Production :=
  ⟨"CharsDefn", [
    [.name "cstring"],
    [.name "Quadruple"],
    [.name "Tuple"],
    [.name "DefinedValue"]]⟩

/-- See X.680, 41.8. -/
def Quadruple : Production :=
  ⟨"Quadruple", [
    [.sign "{", .name "Group", .sign ",", .name "Plane", .sign ",", .name "Row", .sign ",", .name "Cell", .sign "}"]]⟩

/-- See X.680, 41.8. -/
def Group : Production :=
  ⟨"Group", [
    [.name "number"]]⟩

/-- See X.680, 41.8. -/
def Plane : Production :=
  ⟨"Plane", [
    [.name "number"]]⟩

/-- See X.680, 41.8. -/
def Row : Production :=
  ⟨"Row", [
    [.name "number"]]⟩

/-- See X.680, 41.8. -/
def Cell : Production :=
  ⟨"Cell", [
    [.name "number"]]⟩

/-- See X.680, 41.8. -/
def Tuple : Production :=
  ⟨"Tuple", [
    [.sign "{", .name "TableColumn", .sign ",", .name "TableRow", .sign "}"]]⟩

/-- See X.680, 41.8. -/
def TableColumn : Production :=
  ⟨"TableColumn", [
    [.name "number"]]⟩

/-- See X.680, 41.8. -/
def TableRow : Production :=
  ⟨"TableRow", [
    [.name "number"]]⟩

/-- See X.680, 41.9. -/
def XMLRestrictedCharacterStringValue : Production :=
  ⟨"XMLRestrictedCharacterStringValue", [
    [.name "xmlcstring"]]⟩

/-- See X.680, 44.1. -/
def UnrestrictedCharacterStringType : Production :=
  ⟨"UnrestrictedCharacterStringType", [
    [.word "CHARACTER", .word "STRING"]]⟩

/-- See X.680, 44.7. -/
def UnrestrictedCharacterStringValue : Production :=
  ⟨"UnrestrictedCharacterStringValue", [
    [.name "SequenceValue"]]⟩

/-- See X.680, 44.7. -/
def XMLUnrestrictedCharacterStringValue : Production :=
  ⟨"XMLUnrestrictedCharacterStringValue", [
    [.name "XMLSequenceValue"]]⟩

/-- See X.680, 45.1. -/
def UsefulType : Production :=
  ⟨"UsefulType", [
    [.name "typereference"]]⟩

/-- See X.680, 49.1. -/
def ConstrainedType : Production :=
  ⟨"ConstrainedType", [
    [.name "Type", .name "Constraint"],
    [.name "TypeWithConstraint"]]⟩

/-- See X.680, 49.5. -/
def TypeWithConstraint : Production :=
  ⟨"TypeWithConstraint", [
    [.word "SET", .name "Constraint", .word "OF", .name "Type"],
    [.word "SET", .name "SizeConstraint", .word "OF", .name "Type"],
    [.word "SEQUENCE", .name "Constraint", .word "OF", .name "Type"],
    [.word "SEQUENCE", .name "SizeConstraint", .word "OF", .name "Type"],
    [.word "SET", .name "Constraint", .word "OF", .name "NamedType"],
    [.word "SET", .name "SizeConstraint", .word "OF", .name "NamedType"],
    [.word "SEQUENCE", .name "Constraint", .word "OF", .name "NamedType"],
    [.word "SEQUENCE", .name "SizeConstraint", .word "OF", .name "NamedType"]]⟩

/-- See X.680, 49.6. -/
def Constraint : Production :=
  ⟨"Constraint", [
    [.sign "(", .name "ConstraintSpec", .name "ExceptionSpec", .sign ")"]]⟩

/-- See X.680, 49.6. -/
def ConstraintSpec : Production :=
  ⟨"ConstraintSpec", [
    [.name "SubtypeConstraint"],
    [.name "GeneralConstraint"]]⟩

/-- See X.680, 49.7. -/
def SubtypeConstraint : Production :=
  ⟨"SubtypeConstraint", [
    [.name "ElementSetSpecs"]]⟩

/-- See X.680, 50.1. -/
def ElementSetSpecs : Production :=
  ⟨"ElementSetSpecs", [
    [.name "RootElementSetSpec"],
    [.name "RootElementSetSpec", .sign ",", .sign "..."],
    [.name "RootElementSetSpec", .sign ",", .sign "...", .sign ",", .name "AdditionalElementSetSpec"]]⟩

/-- See X.680, 50.1. -/
def RootElementSetSpec : Production :=
  ⟨"RootElementSetSpec", [
    [.name "ElementSetSpec"]]⟩

/-- See X.680, 50.1. -/
def AdditionalElementSetSpec : Production :=
  ⟨"AdditionalElementSetSpec", [
    [.name "ElementSetSpec"]]⟩

/-- See X.680, 50.1. -/
def ElementSetSpec : Production :=
  ⟨"ElementSetSpec", [
    [.name "Unions"],
    [.word "ALL", .name "Exclusions"]]⟩

/-- See X.680, 50.1. -/
def Unions : Production :=
  ⟨"Unions", [
    [.name "Intersections"],
    [.name "UElems", .name "UnionMark", .name "Intersections"]]⟩

/-- See X.680, 50.1. -/
def UElems : Production :=
  ⟨"UElems", [
    [.name "Unions"]]⟩

/-- See X.680, 50.1. -/
def Intersections : Production :=
  ⟨"Intersections", [
    [.name "IntersectionElements"],
    [.name "IElems", .name "IntersectionMark", .name "IntersectionElements"]]⟩

/-- See X.680, 50.1. -/
def IElems : Production :=
  ⟨"IElems", [
    [.name "Intersections"]]⟩

/-- See X.680, 50.1. -/
def IntersectionElements : Production :=
  ⟨"IntersectionElements", [
    [.name "Elements"],
    [.name "Elems", .name "Exclusions"]]⟩

/-- See X.680, 50.1. -/
def Elems : Production :=
  ⟨"Elems", [
    [.name "Elements"]]⟩

/-- See X.680, 50.1. -/
def Exclusions : Production :=
  ⟨"Exclusions", [
    [.word "EXCEPT", .name "Elements"]]⟩

/-- See X.680, 50.1. -/
def UnionMark : Production :=
  ⟨"UnionMark", [
    [.sign "|"],
    [.word "UNION"]]⟩

/-- See X.680, 50.1. -/
def IntersectionMark : Production :=
  ⟨"IntersectionMark", [
    [.sign "^"],
    [.word "INTERSECTION"]]⟩

/-- See X.680, 50.6. -/
def Elements : Production :=
  ⟨"Elements", [
    [.name "SubtypeElements"],
    [.name "ObjectSetElements"],
    [.sign "(", .name "ElementSetSpec", .sign ")"]]⟩

/-- See X.680, 51.1. -/
def SubtypeElements : Production :=
  ⟨"SubtypeElements", [
    [.name "SingleValue"],
    [.name "ContainedSubtype"],
    [.name "ValueRange"],
    [.name "PermittedAlphabet"],
    [.name "SizeConstraint"],
    [.name "TypeConstraint"],
    [.name "InnerTypeConstraints"],
    [.name "PatternConstraint"],
    [.name "PropertySettings"],
    [.name "DurationRange"],
    [.name "TimePointRange"],
    [.name "RecurrenceRange"]]⟩

/-- See X.680, 51.2.1. -/
def SingleValue : Production :=
  ⟨"SingleValue", [
    [.name "Value"]]⟩

/-- See X.680, 51.3.1. -/
def ContainedSubtype : Production :=
  ⟨"ContainedSubtype", [
    [.name "Includes", .name "Type"]]⟩

/-- See X.680, 51.3.1. -/
def Includes : Production :=
  ⟨"Includes", [
    [.word "INCLUDES"],
    [.name "empty"]]⟩

/-- See X.680, 51.4.1. -/
def ValueRange : Production :=
  ⟨"ValueRange", [
    [.name "LowerEndpoint", .sign "..", .name "UpperEndpoint"]]⟩

/-- See X.680, 51.4.3. -/
def LowerEndpoint : Production :=
  ⟨"LowerEndpoint", [
    [.name "LowerEndValue"],
    [.name "LowerEndValue", .sign "<"]]⟩

/-- See X.680, 51.4.3. -/
def UpperEndpoint : Production :=
  ⟨"UpperEndpoint", [
    [.name "UpperEndValue"],
    [.sign "<", .name "UpperEndValue"]]⟩

/-- See X.680, 51.4.4. -/
def LowerEndValue : Production :=
  ⟨"LowerEndValue", [
    [.name "Value"],
    [.word "MIN"]]⟩

/-- See X.680, 51.4.4. -/
def UpperEndValue : Production :=
  ⟨"UpperEndValue", [
    [.name "Value"],
    [.word "MAX"]]⟩

/-- See X.680, 51.5.1. -/
def SizeConstraint : Production :=
  ⟨"SizeConstraint", [
    [.word "SIZE", .name "Constraint"]]⟩

/-- See X.680, 51.6.1. -/
def TypeConstraint : Production :=
  ⟨"TypeConstraint", [
    [.name "Type"]]⟩

/-- See X.680, 51.7.1. -/
def PermittedAlphabet : Production :=
  ⟨"PermittedAlphabet", [
    [.word "FROM", .name "Constraint"]]⟩

/-- See X.680, 51.8.1. -/
def InnerTypeConstraints : Production :=
  ⟨"InnerTypeConstraints", [
    [.word "WITH", .word "COMPONENT", .name "SingleTypeConstraint"],
    [.word "WITH", .word "COMPONENTS", .name "MultipleTypeConstraints"]]⟩

/-- See X.680, 51.8.4. -/
def SingleTypeConstraint : Production :=
  ⟨"SingleTypeConstraint", [
    [.name "Constraint"]]⟩

/-- See X.680, 51.8.5. -/
def MultipleTypeConstraints : Production :=
  ⟨"MultipleTypeConstraints", [
    [.name "FullSpecification"],
    [.name "PartialSpecification"]]⟩

/-- See X.680, 51.8.5. -/
def FullSpecification : Production :=
  ⟨"FullSpecification", [
    [.sign "{", .name "TypeConstraints", .sign "}"]]⟩

/-- See X.680, 51.8.5. -/
def PartialSpecification : Production :=
  ⟨"PartialSpecification", [
    [.sign "{", .sign "...", .sign ",", .name "TypeConstraints", .sign "}"]]⟩

/-- See X.680, 51.8.5. -/
def TypeConstraints : Production :=
  ⟨"TypeConstraints", [
    [.name "NamedConstraint"],
    [.name "NamedConstraint", .sign ",", .name "TypeConstraints"]]⟩

/-- See X.680, 51.8.5. -/
def NamedConstraint : Production :=
  ⟨"NamedConstraint", [
    [.name "identifier", .name "ComponentConstraint"]]⟩

/-- See X.680, 51.8.8. -/
def ComponentConstraint : Production :=
  ⟨"ComponentConstraint", [
    [.name "ValueConstraint", .name "PresenceConstraint"]]⟩

/-- See X.680, 51.8.9. -/
def ValueConstraint : Production :=
  ⟨"ValueConstraint", [
    [.name "Constraint"],
    [.name "empty"]]⟩

/-- See X.680, 51.8.10. -/
def PresenceConstraint : Production :=
  ⟨"PresenceConstraint", [
    [.word "PRESENT"],
    [.word "ABSENT"],
    [.word "OPTIONAL"],
    [.name "empty"]]⟩

/-- See X.680, 51.9.1. -/
def PatternConstraint : Production :=
  ⟨"PatternConstraint", [
    [.word "PATTERN", .name "Value"]]⟩

/-- See X.680, 51.10.1. -/
def PropertySettings : Production :=
  ⟨"PropertySettings", [
    [.word "SETTINGS", .name "simplestring"]]⟩

/-- See X.680, 51.10.2. -/
def PropertySettingsList : Production :=
  ⟨"PropertySettingsList", [
    [.name "PropertyAndSettingPair"],
    [.name "PropertySettingsList", .name "PropertyAndSettingPair"]]⟩

/-- See X.680, 51.10.2. -/
def PropertyAndSettingPair : Production :=
  ⟨"PropertyAndSettingPair", [
    [.name "PropertyName", .sign "=", .name "SettingName"]]⟩

/-- See X.680, 51.10.2. -/
def PropertyName : Production :=
  ⟨"PropertyName", [
    [.name "psname"]]⟩

/-- See X.680, 51.10.2. -/
def SettingName : Production :=
  ⟨"SettingName", [
    [.name "psname"]]⟩

/-- See X.680, 51.11.1. -/
def DurationRange : Production :=
  ⟨"DurationRange", [
    [.name "ValueRange"]]⟩

/-- See X.680, 51.12.1. -/
def TimePointRange : Production :=
  ⟨"TimePointRange", [
    [.name "ValueRange"]]⟩

/-- See X.680, 51.13.1. -/
def RecurrenceRange : Production :=
  ⟨"RecurrenceRange", [
    [.name "ValueRange"]]⟩

/-- See X.680, 53.4. -/
def ExceptionSpec : Production :=
  ⟨"ExceptionSpec", [
    [.sign "!", .name "ExceptionIdentification"],
    [.name "empty"]]⟩

/-- See X.680, 53.4. -/
def ExceptionIdentification : Production :=
  ⟨"ExceptionIdentification", [
    [.name "SignedNumber"],
    [.name "DefinedValue"],
    [.name "Type", .sign ":", .name "Value"]]⟩

/-- See X.680, 54.1. -/
def EncodingControlSections : Production :=
  ⟨"EncodingControlSections", [
    [.name "EncodingControlSection", .name "EncodingControlSections"],
    [.name "empty"]]⟩

/-- See X.680, 54.1. -/
def EncodingControlSection : Production :=
  ⟨"EncodingControlSection", [
    [.word "ENCODING-CONTROL", .name "encodingreference", .name "EncodingInstructionAssignmentList"]]⟩

/-- All of them, in their order. -/
def productions : List Production := [
  ModuleDefinition,
  ModuleIdentifier,
  DefinitiveIdentification,
  DefinitiveOID,
  DefinitiveOIDandIRI,
  DefinitiveObjIdComponentList,
  DefinitiveObjIdComponent,
  DefinitiveNumberForm,
  DefinitiveNameAndNumberForm,
  EncodingReferenceDefault,
  TagDefault,
  ExtensionDefault,
  ModuleBody,
  Exports,
  SymbolsExported,
  Imports,
  SymbolsImported,
  SymbolsFromModuleList,
  SymbolsFromModule,
  SelectionOption,
  GlobalModuleReference,
  AssignedIdentifier,
  SymbolList,
  Symbol,
  Reference,
  AssignmentList,
  Assignment,
  DefinedType,
  DefinedValue,
  NonParameterizedTypeName,
  ExternalTypeReference,
  ExternalValueReference,
  AbsoluteReference,
  ItemSpec,
  ItemId,
  ComponentId,
  TypeAssignment,
  ValueAssignment,
  XMLValueAssignment,
  XMLTypedValue,
  ValueSetTypeAssignment,
  ValueSet,
  «Type»,
  BuiltinType,
  ReferencedType,
  NamedType,
  Value,
  XMLValue,
  BuiltinValue,
  XMLBuiltinValue,
  ReferencedValue,
  NamedValue,
  XMLNamedValue,
  BooleanType,
  BooleanValue,
  XMLBooleanValue,
  EmptyElementBoolean,
  TextBoolean,
  IntegerType,
  NamedNumberList,
  NamedNumber,
  SignedNumber,
  IntegerValue,
  XMLIntegerValue,
  XMLSignedNumber,
  EmptyElementInteger,
  TextInteger,
  EnumeratedType,
  Enumerations,
  RootEnumeration,
  AdditionalEnumeration,
  Enumeration,
  EnumerationItem,
  EnumeratedValue,
  XMLEnumeratedValue,
  EmptyElementEnumerated,
  TextEnumerated,
  RealType,
  RealValue,
  NumericRealValue,
  SpecialRealValue,
  XMLRealValue,
  XMLNumericRealValue,
  XMLSpecialRealValue,
  EmptyElementReal,
  TextReal,
  BitStringType,
  NamedBitList,
  NamedBit,
  BitStringValue,
  IdentifierList,
  XMLBitStringValue,
  XMLIdentifierList,
  EmptyElementList,
  TextList,
  OctetStringType,
  OctetStringValue,
  XMLOctetStringValue,
  NullType,
  NullValue,
  XMLNullValue,
  SequenceType,
  ExtensionAndException,
  OptionalExtensionMarker,
  ComponentTypeLists,
  RootComponentTypeList,
  ExtensionEndMarker,
  ExtensionAdditions,
  ExtensionAdditionList,
  ExtensionAddition,
  ExtensionAdditionGroup,
  VersionNumber,
  ComponentTypeList,
  ComponentType,
  SequenceValue,
  ComponentValueList,
  XMLSequenceValue,
  XMLComponentValueList,
  SequenceOfType,
  SequenceOfValue,
  ValueList,
  NamedValueList,
  XMLSequenceOfValue,
  XMLValueList,
  XMLValueOrEmpty,
  XMLDelimitedItemList,
  XMLDelimitedItem,
  SetType,
  SetValue,
  XMLSetValue,
  SetOfType,
  SetOfValue,
  XMLSetOfValue,
  ChoiceType,
  AlternativeTypeLists,
  RootAlternativeTypeList,
  ExtensionAdditionAlternatives,
  ExtensionAdditionAlternativesList,
  ExtensionAdditionAlternative,
  ExtensionAdditionAlternativesGroup,
  AlternativeTypeList,
  ChoiceValue,
  XMLChoiceValue,
  SelectionType,
  PrefixedType,
  PrefixedValue,
  XMLPrefixedValue,
  TaggedType,
  Tag,
  EncodingReference,
  ClassNumber,
  Class,
  EncodingPrefixedType,
  EncodingPrefix,
  ObjectIdentifierType,
  ObjectIdentifierValue,
  ObjIdComponentsList,
  ObjIdComponents,
  NameForm,
  NumberForm,
  NameAndNumberForm,
  XMLObjectIdentifierValue,
  XMLObjIdComponentList,
  XMLObjIdComponent,
  XMLNumberForm,
  XMLNameAndNumberForm,
  RelativeOIDType,
  RelativeOIDValue,
  RelativeOIDComponentsList,
  RelativeOIDComponents,
  XMLRelativeOIDValue,
  XMLRelativeOIDComponentList,
  XMLRelativeOIDComponent,
  IRIType,
  IRIValue,
  FirstArcIdentifier,
  SubsequentArcIdentifier,
  ArcIdentifier,
  XMLIRIValue,
  RelativeIRIType,
  RelativeIRIValue,
  FirstRelativeArcIdentifier,
  XMLRelativeIRIValue,
  EmbeddedPDVType,
  EmbeddedPDVValue,
  XMLEmbeddedPDVValue,
  ExternalType,
  ExternalValue,
  XMLExternalValue,
  TimeType,
  TimeValue,
  XMLTimeValue,
  DateType,
  TimeOfDayType,
  DateTimeType,
  DurationType,
  CharacterStringType,
  CharacterStringValue,
  XMLCharacterStringValue,
  RestrictedCharacterStringType,
  RestrictedCharacterStringValue,
  CharacterStringList,
  CharSyms,
  CharsDefn,
  Quadruple,
  Group,
  Plane,
  Row,
  Cell,
  Tuple,
  TableColumn,
  TableRow,
  XMLRestrictedCharacterStringValue,
  UnrestrictedCharacterStringType,
  UnrestrictedCharacterStringValue,
  XMLUnrestrictedCharacterStringValue,
  UsefulType,
  ConstrainedType,
  TypeWithConstraint,
  Constraint,
  ConstraintSpec,
  SubtypeConstraint,
  ElementSetSpecs,
  RootElementSetSpec,
  AdditionalElementSetSpec,
  ElementSetSpec,
  Unions,
  UElems,
  Intersections,
  IElems,
  IntersectionElements,
  Elems,
  Exclusions,
  UnionMark,
  IntersectionMark,
  Elements,
  SubtypeElements,
  SingleValue,
  ContainedSubtype,
  Includes,
  ValueRange,
  LowerEndpoint,
  UpperEndpoint,
  LowerEndValue,
  UpperEndValue,
  SizeConstraint,
  TypeConstraint,
  PermittedAlphabet,
  InnerTypeConstraints,
  SingleTypeConstraint,
  MultipleTypeConstraints,
  FullSpecification,
  PartialSpecification,
  TypeConstraints,
  NamedConstraint,
  ComponentConstraint,
  ValueConstraint,
  PresenceConstraint,
  PatternConstraint,
  PropertySettings,
  PropertySettingsList,
  PropertyAndSettingPair,
  PropertyName,
  SettingName,
  DurationRange,
  TimePointRange,
  RecurrenceRange,
  ExceptionSpec,
  ExceptionIdentification,
  EncodingControlSections,
  EncodingControlSection]

end Crypto.Asn1.Gen.X680
