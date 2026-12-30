import Shaders.Wgsl.Type

/-!
# Rules for types

The form of the rules in the tables of WGSL §6.1, §8 and §9.2. A rule has premises and conclusions, and names for the parts of the
expression or the statement that it is about: `e1`, `T`. What a premise means is what the words of the text beside it mean, which are in
the phrasebook, `spec-data/wgsl/<version>/phrasebook.txt`.
-/

namespace Shaders.Wgsl

/-- What a type can have to be. -/
inductive Class where
  | abstract
  | concrete
  | scalar
  | vector
  | struct
  | integerScalar
  | numericScalar
  | numericVector
  | constructible
  | storable
  | pointer
  | texture
  | sampler
  | hostShareable
  | plain
  | fixedFootprint
  | withoutFixedFootprint
  | fixedSizeBuffer
  /-- Neither an array nor a structure with one in it. -/
  | withoutArray
  /-- What is before it is only allowed where the feature is supported. -/
  | «if» (feature : LanguageExtension)
deriving DecidableEq, Repr

/-- The two kinds of numeric literals (§3.5.2). -/
inductive LiteralKind where
  | integer
  | floating
deriving DecidableEq, Repr

/-- What an identifier can resolve to that has a value and no memory (§8.13, §8.16). -/
inductive ValueKind where
  | parameter
  | const
  | override
  | «let»
deriving DecidableEq, Repr

/-- What has to hold before the conclusions of a rule do. Strings are the names that the rule uses. -/
inductive Premise where
  /-- A value is an unsigned integer of 64 bits: its 32 least significant bits are in the first of these components, and the others in the second. -/
  | halves (low high : Nat)
  /-- Each of these expressions has one of these types. -/
  | typed (expressions : List String) (types : List Ty)
  /-- `e1: T1`, `e2: T2` and so on. -/
  | eachTyped (expressions types : String)
  /-- A name stands for one of these types. -/
  | oneOf (name : String) (types : List Ty)
  /-- The same, and not for what the second name stands for. -/
  | oneOfOthers (name other : String) (types : List Ty)
  /-- A name stands for a type that has all classes of one of these lists. -/
  | is (name : String) (classes : List (List Class))
  /-- A name stands for one of these numbers. -/
  | count (name : String) (numbers : List Nat)
  | atLeast (name : String) (number : Nat)
  /-- A number that need not be known before the pipeline is created. -/
  | overrideCount (name : String)
  /-- A name stands for one of these letters. -/
  | letter (name : String) (letters : List Char)
  /-- An expression is a const-expression (§8.1.1). -/
  | constant (expression : String)
  | supported (feature : LanguageExtension) (is : Bool)
  /-- The module turns this extension on (§4.1.1). -/
  | enabled (extension : EnableExtension)
  /-- The first name stands for the type `vector` if the second one's is a vector, and otherwise for `other`. -/
  | ifVector (name of : String) (vector other : Ty)
  /-- The first name stands for `same` if the second one's type is `is`, and otherwise for `other`. -/
  | ifType (name of : String) (is same other : Ty)
  /-- A name of a member of a structure type, and the type of the member. -/
  | member (name struct type : String)
  /-- A swizzle name stands for this many indices. -/
  | indices (name : String) (count : Slot Nat) (indices : String)
  | literal (expression : String) (kind : LiteralKind) (suffix : Option Char)
  /-- An identifier that resolves to a variable, with its address space, its store type and its access mode. -/
  | variable (expression space store access : String)
  /-- An identifier that resolves to something with a value of this type. -/
  | declared (expression : String) (kind : ValueKind) (type : String)
  | enumerant (expression enumeration : String)
  | predeclaredType (expression : String)
  | typeAlias (expression : String)
  | struct (expression : String)
  | typeGenerator (expression : String)
  /-- A name stands for any address space, for any access mode, or for any texel format. -/
  | anySpace (name : String)
  | anyAccess (name : String)
  | anyFormat (name : String)
  | spaceIs (name : String) (spaces : List AddressSpace)
  | accessIs (name : String) (modes : List AccessMode)
  /-- An address space that can be written to. -/
  | writable (space : String)
  /-- A type that §6 allows. -/
  | validType (type : Ty)
  /-- The type of a structure that is constructible, and the types of its members. -/
  | structOf (name members : String)
  /-- Both names stand for vectors, or none does. -/
  | bothVectors (name other : String)
  /-- Both names stand for abstract types, or none does. -/
  | bothAbstract (name other : String)
  /-- The type of the components that a texel format has in a shader (§6.6.1). -/
  | channelType (name format : String)
  /-- A type that the elements of a runtime-sized array can have. -/
  | runtimeElement (name : String)
  /-- An access mode that an address space allows (§14.3). -/
  | validAccess (access space : String)
  | withoutAtomicOrBuffer (name : String)
  /-- A type that is laid out as an address space asks (§14.4.5). -/
  | layoutAllowed (name space : String)
  /-- What §6.2.9 allows only in some places. -/
  | specificContexts
deriving DecidableEq, Repr

/-- The form of an expression in a conclusion, with the names of its parts. -/
inductive Form where
  /-- `true`, `false` -/
  | literal (text : String)
  /-- What the premises say of a name: an identifier, a literal. -/
  | itself (expression : String)
  | paren (inside : String)
  | unary (operator operand : String)
  | binary (operator left right : String)
  /-- `e.x` -/
  | component (base : String) (letter : Char)
  /-- `e.IJ`, by the names that stand for its letters. -/
  | components (base : String) (letters : List String)
  /-- `e.Z`, where `Z` is a swizzle name. -/
  | swizzle (base name : String)
  /-- `e.M`, where `M` is the name of a member. -/
  | member (base name : String)
  | index (base index : String)
  /-- `tg<e1, ..., eN>`, with a comma behind the last one or without. -/
  | generated (generator parameters : String) (hasLastComma : Bool)
deriving DecidableEq, Repr

/-- A rule for the types of expressions. -/
structure Rule where
  /-- What the text calls it: `boolean negation`. Some have no name. -/
  name : String
  premises : List Premise
  conclusions : List (Form × Ty)
deriving Repr

/-- An operand in what a rule of §8.8 says that an expression is. -/
inductive Operand where
  | itself (expression : String)
  /-- The vector of a type whose components are all this value. -/
  | filled (type expression : String)
deriving Repr

/-- The forms of assignments (§9.2, §9.3). -/
inductive AssignmentForm where
  | assign (left right : String)
  | phony (right : String)
  | increment (left : String)
  | decrement (left : String)
deriving Repr

structure AssignmentRule where
  name : String
  premises : List Premise
  form : AssignmentForm
deriving Repr

/-- Where the types of a conversion have to be from (§6.1.2). -/
inductive ConversionPremise where
  | anySpace (name : String)
  | accessIs (name : String) (modes : List AccessMode)
  /-- The source is the type of an argument of a call. -/
  | argument
  /-- The target is the type of the formal parameter for that argument. -/
  | parameter
  | bothConstant (name other : String)
  /-- No other line of the table is about the two types. -/
  | otherwise
deriving Repr

/-- How good a conversion is: the smaller the better (§6.1.2). -/
inductive ConversionRank where
  | is (rank : Nat)
  /-- As good as that of the types that these names stand for. -/
  | ofComponents (source target : String)
  /-- This one if a number is less than another one, and infinite otherwise. -/
  | ifLess (rank : Nat) (less than : String)
  | infinite
deriving Repr

structure Conversion where
  name : String
  source : Ty × List ConversionPremise
  target : Ty × List ConversionPremise
  rank : ConversionRank
deriving Repr

end Shaders.Wgsl
