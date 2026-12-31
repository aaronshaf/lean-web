import Ecma.Machine.Prim.Bytes
import Ecma.Machine.Prim.Contexts
import Ecma.Machine.Prim.Dates
import Ecma.Machine.Prim.Lists
import Ecma.Machine.Prim.Nodes
import Ecma.Machine.Prim.Numbers
import Ecma.Machine.Prim.Objects
import Ecma.Machine.Prim.Pattern
import Ecma.Machine.Prim.Quantities
import Ecma.Machine.Prim.Reals
import Ecma.Machine.Prim.Text

/-!
# Primitives that give a value

The meaning of each `Ecma.Notation.Prim` (spec 011 FR2). A primitive's constructor quotes the sentence
of the specification it stands for, with its clause; the function that is it has the same name, in one of the modules beside this
one. Arguments of other types than the sentence speaks of make the machine stop: `fail`.

Everything is a plain function on data, so the kernel can run it (spec 011 FR14).
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

namespace Prim

/-- A primitive that a transcribed clause uses and the machine does not implement yet. -/
def notYet (name : Name) (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  .fail (.unsupported name) σ

/-- What the implementation has to say, by the name of the primitive: a model that has no answer does not know. -/
def asked (name : Name) (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match M.implementation name args σ with
  | some (.ok (v, σ)) => .ok v σ
  | some (.error what) => .fail (.unsupported what) σ
  | none => .fail (.unsupported name) σ

/-- Lowering turns these into calls. -/
def lowered (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  .fail (.stuck n%"not an expression") σ

/-- The meaning of a primitive. -/
def run : Notation.Prim → Env M → List (Value M) → M.Store → Res M (Value M)
  | .add => add
  | .sub => sub
  | .mul => mul
  | .div => div
  | .pow => pow
  | .neg => neg
  | .modulo => modulo
  | .abs => abs
  | .min => min
  | .max => max
  | .floor => floor
  | .truncate => truncate
  | .clamp => clamp
  | .toNumber => toNumber
  | .toBigInt => toBigInt
  | .toMath => toMath
  | .toExtendedMath => toExtendedMath
  | .complement32 => complement32
  | .shiftLeft32 => shiftLeft32
  | .shiftRightSigned32 => shiftRightSigned32
  | .shiftRightZero32 => shiftRightZero32
  | .bitString32 => bitString32
  | .bitAnd => bitAnd
  | .bitXor => bitXor
  | .bitOr => bitOr
  | .ofBitString32 => ofBitString32
  | .approximatePower => approximatePower
  | .shortestDigits => shortestDigits
  | .digits => digits
  | .radixString => radixString
  | .roundDownDigits => roundDownDigits
  | .roundUpDigits => roundUpDigits
  | .listLength => listLength
  | .listConcat => listConcat
  | .copy => copy
  | .first => first
  | .last => last
  | .take => take
  | .drop => drop
  | .reverse => reverse
  | .replicate => replicate
  | .integersFromTo => integersFromTo
  | .indexOf => indexOf
  | .entries => entries
  | .byteCount => byteCount
  | .stringLength => stringLength
  | .stringConcat => stringConcat
  | .substring => substring
  | .substringFrom => substringFrom
  | .codeUnitAt => codeUnitAt
  | .numericValue => numericValue
  | .toCodeUnit => numericValue
  | .toCodePoint => numericValue
  | .toString => toString
  | .sourceText => sourceText
  | .codePointCount => codePointCount
  | .codePointCountExcluding => codePointCountExcluding
  | .codePoint => codePoint
  | .codePoints => codePoints
  | .covered => covered
  | .childOf => childOf
  | .itemsIn => itemsIn
  | .children => children
  | .enclosing => enclosing
  | .evaluatedNode => evaluatedNode
  | .newObject => newObject
  | .newError => newError
  | .newBuiltinFunction => newBuiltinFunction
  | .newWrapper => newWrapper
  | .slotsOf => slotsOf
  | .evaluateBuiltin => lowered
  | .globalProperties => globalProperties
  | .propertyName => propertyName
  | .propertyDescriptor => propertyDescriptor
  | .legacyFunctionsAndLabelled => legacyFunctionsAndLabelled
  | .ownProperty => ownProperty
  | .attribute => attributeValue
  | .ownArrayIndexKeys => ownArrayIndexKeys
  | .ownStringKeys => ownStringKeys
  | .ownSymbolKeys => ownSymbolKeys
  | .intrinsicNamed => intrinsicNamed
  | .newRecord => newRecord
  | .boundValue => boundValue
  | .indirection => indirection
  | .newPrivateName => newPrivateName
  | .newDataBlock => newDataBlock
  | .newSharedDataBlock => newSharedDataBlock
  | .runningContext => runningContext
  | .newContext => newContext
  | .newCodeContext => newCodeContext
  | .fieldNamed => fieldNamed
  | .component => component
  | .topScriptContext => topScriptContext
  | .currentRealm => currentRealm
  | .activeFunction => activeFunction
  | .agentRecord => agentRecord
  | .implementationChoice => implementationChoice
  | .anyByte => lowered
  | .bytesAt => bytesAt
  | .floatFromBytes => floatFromBytes
  | .floatToBytes => floatToBytes
  | .unsignedFromBytes => unsignedFromBytes
  | .signedFromBytes => signedFromBytes
  | .integerToBytes => integerToBytes
  | .anyBytes => lowered
  | .parse => lowered
  | .sortedStrings => sortedStrings
  | .join => join
  | .lowercaseHex => lowercaseHex
  | .parent => parent
  | .longestPrefix => longestPrefix
  | .radixDigitsEnd => radixDigitsEnd
  | .integerInRadix => integerInRadix
  | .utf8Encode => utf8Encode
  | .utf8Decode => utf8Decode
  | .uppercaseHex => uppercaseHex
  | .leadingOnes => leadingOnes
  | .newSymbol => newSymbol
  | .symbolRegistry => symbolRegistry
  | .nativeFunctionSource => nativeFunctionSource
  | .listSeparator => listSeparator
  | .secondContext => secondContext
  | .executionContexts => executionContexts
  | .seenAsCaller => seenAsCaller
  | .occurrences => occurrences
  | .tableValue => tableValue
  | .codeUnitsAsCodePoints => codeUnitsAsCodePoints
  | .closest => closest
  | .emptyNode => emptyNode
  | .goalSymbol => goalSymbol
  | .passedArguments => lowered
  | .anyEmptyCell => anyEmptyCell
  | .shiftLeftBigInt => shiftLeftBigInt
  | .garbage => garbage
  | .closestDigits => closestDigits
  | .shortestDecimal => shortestDecimal
  | .closestInteger => closestInteger
  | .pi => pi
  | .realFunction => realFunction
  | .sumOfSquares => sumOfSquares
  | .approximate => approximate
  | .integral => integral
  | .leadingZeros => leadingZeros
  | .convert => convert
  | .numberOf => numberOf
  | .currentTime => lowered
  | .currentTimeInNanoseconds => lowered
  | .yearOfTime => yearOfTime
  | .monthStart => monthStart
  | .timeZoneIdentifiers => asked n%"timeZoneIdentifiers"
  | .primaryTimeZone => asked n%"primaryTimeZone"
  | .systemTimeZone => asked n%"systemTimeZone"
  | .instantsBefore => asked n%"instantsBefore"
  | .parseDate => parseDate
  | .dateTimeString => dateTimeString
  | .timeZoneName => timeZoneName
  | .sortedBy => sortedBy
  | .random => lowered
  | .toUppercase => toUppercase
  | .cycle => cycle
  | .replaceAll => replaceAll
  | .codeUnits => codeUnits
  | .normalize => normalize
  | .toLowercase => toLowercase
  | .asciiLowercase => asciiLowercase
  | .trim => trim
  | .charSet => charSet
  | .charSetUnion => charSetUnion
  | .charSetIntersection => charSetIntersection
  | .charSetDifference => charSetDifference
  | .characterRange => characterRange
  | .charactersOf => notYet n%"charactersOf"
  | .onlyCharacter => onlyCharacter
  | .onlyElement => onlyElement
  | .singleCharacters => singleCharacters
  | .stringsByLength => stringsByLength
  | .charSetElements => charSetElements
  | .allCodePoints => allCodePoints
  | .allCodeUnits => allCodeUnits
  | .unfoldedCodePoints => unfoldedCodePoints
  | .extraWordCharacters => extraWordCharacters
  | .charactersWithProperty => charactersWithProperty
  | .elementsWithProperty => elementsWithProperty
  | .canonicalPropertyValue => canonicalPropertyValue
  | .simpleCaseFolding => simpleCaseFolding
  | .listOf => listOf
  | .allButLast => allButLast
  | .characterIndex => characterIndex
  | .escapedPattern => escapedPattern
  | .syntaxErrors => notYet n%"syntaxErrors"
  | .nodesIn => nodesIn
  | .localeCompare => localeCompare
  | .waiterList => lowered
  | .additionalTimeout => lowered
  | .base64 => base64
  | .bytesOfBase64 => bytesOfBase64
  | .listPrefix => take
  | .listFrom => drop
  | .resume => lowered
  | .resumeCaller => lowered

/-- A primitive in a text that has Numbers and mathematical values together (`Notation.Alg.quantities`). -/
def runByValue (p : Notation.Prim) (E : Env M) (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  run p E (operands p vs) σ

end Prim

end Ecma.Machine
