import Shaders.Wgsl.Rule

/-!
# The tables of data

The forms of what WGSL's tables say of formats, of memory and of a module as a whole (§2, §4, §6, §7, §12 to §14).
-/

namespace Shaders.Wgsl

/-! ## Formats (§6.6.1) -/

/-- An enumerant (§6.4.1). -/
inductive Enumerant where
  | access (is : AccessMode)
  | space (is : AddressSpace)
  | format (is : TexelFormat)
deriving DecidableEq, Repr

/-- As a module writes it. -/
def Enumerant.name : Enumerant → String
  | .access a => a.name
  | .space s => s.name
  | .format f => f.name

/-- What the bits of a channel are, whose value is called `v`. -/
inductive Stored where
  /-- An integer between two, which can be `v`. -/
  | integer (low high : Int)
  /-- A floating point number with a sign and this many bits of exponent and of fraction. -/
  | float (exponent fraction : Nat)
  /-- The same without a sign. -/
  | unsignedFloat (exponent fraction : Nat)
deriving DecidableEq, Repr

/-- The value that a shader reads: the channel transfer function. -/
inductive Loaded where
  /-- `v` divided by this number. -/
  | over (n : Nat)
  /-- The same, and then the linear number for it: “sRGB conversions from gamma to linear” (WebGPU §6.3). No row of WGSL's table has it. -/
  | overSRGB (n : Nat)
  | itself
deriving DecidableEq, Repr

/-- The value that is stored where a shader writes `T`: the inverse channel transfer function. -/
inductive Written where
  /-- `max(low, min(high, T))` -/
  | within (low high : Int)
  /-- `min(n, T)` -/
  | atMost (n : Nat)
  /-- `max(n, T)` -/
  | atLeast (n : Nat)
  /-- `quantizeToF16(T)` -/
  | quantized
  | itself
deriving DecidableEq, Repr

/-- A channel format. -/
structure ChannelLayout where
  format : ChannelFormat
  bits : Nat
  stored : Stored
  /-- The type in a shader. -/
  type : Scalar
  loaded : Loaded
  written : Written
deriving DecidableEq, Repr

/-- The formats of the channels of a texel. -/
inductive ChannelFormats where
  | all (format : ChannelFormat)
  /-- Some channels have one, and others another one. -/
  | each (formats : List (List Char × ChannelFormat))
deriving DecidableEq, Repr

/-- A component of the vector that a shader reads. -/
inductive Channel where
  | channel (letter : Char)
  | constant (is : Nat)
deriving DecidableEq, Repr

/-- A texel format. -/
structure TexelLayout where
  format : TexelFormat
  channels : ChannelFormats
  /-- The channels as they are in memory. -/
  order : List Char
  /-- The type of the components in a shader, and what they are. -/
  value : Scalar × List Channel
  «extension» : Option LanguageExtension
deriving DecidableEq, Repr

/-! ## Memory (§14.4) -/

/-- A number of bytes, as a table says it. -/
inductive Bytes where
  | bytes (n : Nat)
  /-- The number that a name stands for. -/
  | count (name : String)
  | alignOf (type : Ty)
  | sizeOf (type : Ty)
  /-- The least multiple of the first one that is not less than the second. -/
  | roundUp (to of : Bytes)
  | times (count of : Bytes)
  /-- The greatest `AlignOfMember` of a structure. -/
  | greatestAlignOfMembers (struct : String)
  /-- `OffsetOfMember` and `SizeOfMember` of its last member together. -/
  | pastLastMember (struct : String)
  /-- `NRuntime`: how many elements an array has whose size a buffer decides. -/
  | runtimeCount
  /-- The size of a buffer of WebGPU. -/
  | attachedBuffer
  | notApplicable
deriving DecidableEq, Repr

/-- The alignment and the size of some types. -/
structure Layout where
  types : List Ty × List Premise
  align : Bytes
  size : Bytes
deriving Repr

/-- Where some types can be in a variable, and not only what a function for views of a buffer returns (§17.14). -/
inductive InVariables where
  | allowed
  /-- “Disallowed if C is uniform except as the result of a buffer_view built-in function” -/
  | unlessUniform
  /-- “Disallowed except as the result of a buffer_view built-in function” -/
  | never
deriving DecidableEq, Repr

/-- `RequiredAlignOf` for some types, and where they can be (§14.4.5). -/
structure RequiredAlign where
  types : List Ty × List Premise
  standard : Bytes × InVariables
  /-- For the address space `uniform`, without the feature `uniform_buffer_standard_layout`. -/
  uniform : Bytes × InVariables
deriving Repr

/-- Which invocations share the memory of an address space (§14.3). -/
inductive Sharing where
  | invocation
  | workgroup
  | stage
deriving DecidableEq, Repr

/-! ## A module as a whole -/

/-- What the parts of an identifier are made of (§3.7). -/
inductive IdentifierPart where
  | xidStart
  | xidContinue
  | underscore
  /-- What an identifier can start with. -/
  | start
deriving DecidableEq, Repr

/-- “Identifiers use the following profile described in terms of UAX31 Grammar” (§3.7). -/
structure IdentifierProfile where
  start : List IdentifierPart
  continues : List IdentifierPart
  medial : List IdentifierPart
deriving DecidableEq, Repr

/-- What has a limit (§2.4). -/
inductive Limit where
  /-- How many members a structure type has. -/
  | members
  | nestingOfTypes
  /-- How deep statements between braces are in each other. -/
  | nestingOfStatements
  | parameters
  /-- How many values the cases of a `switch` have, `default` among them. -/
  | caseSelectors
  | privateBytes
  | functionBytes
  /-- Whether an array counts with the element count that an override gives it: “For the purposes of this limit, a fixed-footprint array is treated as a
  creation-fixed footprint array when substituting the override value.” -/
  | workgroupBytes (countsOverrides : Bool)
  | immediateBytes
  /-- How many elements the constructor of an array has. -/
  | elementsOfConstructor
deriving DecidableEq, Repr

/-- Where a filter for diagnostics can be (§2.3.3). -/
inductive FilterPlacement where
  | compound
  | function
  | «if»
  | switch
  | switchBody
  | loop
  | «while»
  | «for»
  | loopBody
  | «continuing»
deriving DecidableEq, Repr

/-- The forms of declarations (§7). -/
inductive DeclarationForm where
  | const
  | override
  | «let»
  /-- `var`, with the address space that is written there, if one is, and its access mode. -/
  | var (space : List AddressSpace) (access : AccessMode)
deriving DecidableEq, Repr

inductive DeclarationScope where
  | module
  | function
deriving DecidableEq, Repr

inductive Initializer where
  | required
  | optional
  | disallowed
deriving DecidableEq, Repr

/-- When an expression is evaluated (§8.1). -/
inductive ExpressionKind where
  | constant
  | override
  | runtime
deriving DecidableEq, Repr

/-- What a variable is in the interface of a shader (§13.3.2). -/
inductive ResourceKind where
  | storageBuffer
  | uniformBuffer
  | immediateData
  | texture
  | sampler
deriving DecidableEq, Repr

structure DeclarationKind where
  form : DeclarationForm
  isMutable : Bool
  scopes : List DeclarationScope
  /-- The classes that its type has to have, for each kind of type that is allowed. -/
  types : List (List Class)
  initializer : Initializer
  expressions : List ExpressionKind
  resource : Option ResourceKind
deriving Repr

/-- What the parameters of an attribute have to be (§12). -/
inductive AttributeParameter where
  /-- There are none. -/
  | none
  /-- A const-expression of one of these types. -/
  | constant (types : List Scalar)
  | constantOrOverride (types : List Scalar)
  | oneOf (values : List Nat)
  | positive
  | nonNegative
  | powerOfTwo
  | builtinValue
  /-- The parameter with this number is a severity, and so on. -/
  | severity (number : Nat)
  | triggeringRule (number : Nat)
  | interpolationType (number : Nat)
  | interpolationSampling (number : Nat)
  /-- Otherwise it is an error, at the time when the expression is evaluated. -/
  | errorUnlessPowerOfTwo
  /-- The first dimension of the workgroup is a multiple of it. -/
  | workgroupSizeIsMultiple
  /-- It is between the least and the greatest size of a subgroup that the device has. -/
  | withinSubgroupSizes
  /-- The device can refuse it all the same. -/
  | mayFailToCompile
  /-- From this many parameters to that many. -/
  | many (least most : Nat)
  | eachConstantOrOverride
  | sameType (types : List Scalar)
  | constantsArePositive
  | withinWorkgroupLimits
deriving DecidableEq, Repr

inductive Stage where
  | vertex
  | fragment
  | compute
deriving DecidableEq, Repr

inductive Direction where
  | input
  | output
deriving DecidableEq, Repr

inductive Extension where
  | enable (is : EnableExtension)
  | language (is : LanguageExtension)
deriving DecidableEq, Repr

/-- A built-in value in a stage (§13.3.1.1). -/
structure BuiltinValueForm where
  value : BuiltinValue
  stage : Stage
  direction : Direction
  /-- Its type, and the greatest number of elements that `N` stands for. -/
  type : Ty × Option Nat
  extensions : List Extension
deriving Repr

/-- What a variable is for a binding of WebGPU (§13.3.3). -/
inductive WgslResource where
  | uniformBuffer
  | storageBuffer (access : AccessMode)
  | sampler
  | comparisonSampler
  | sampledTexture
  | depthTexture
  | multisampledTexture
  | storageTexture (access : AccessMode)
  | externalTexture
deriving DecidableEq, Repr

end Shaders.Wgsl
