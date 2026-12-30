import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Table
import EcmaEngine.Everywhere

/-!
# Which algorithms use what

The text says of some things that only certain algorithms use them, or none: "The only specified use of [[ErrorData]] is to identify … instances as Error
objects within `Object.prototype.toString` and `Error.isError`" (§20.5.4), "This exception is not currently used within this specification" (§20.5.5.1), "no
other operations implicitly normalize the strings upon which they operate" (§6.1.4). The kernel goes through all steps of ES2026 once, those of closures
as well, and looks for each use of what stands in a table.
-/

namespace EcmaEngine.UsesTest

open Ecma Ecma.Notation Everywhere

/-- ES2026 without Annex B, and with it. -/
def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-! ## What a use is -/

/-- The ways to use something that has a name. -/
inductive Way where
  /-- `_x_.[[F]]`: a field, or an internal slot, is read. -/
  | reads
  /-- "Set _x_.[[F]] to …" -/
  | sets
  /-- `[[F]]` in a list of the internal slots that a new object gets. -/
  | gives
  /-- "_x_ has a [[F]] internal slot", or a field. -/
  | asks
  /-- `F(…)`, a call of an operation. -/
  | calls
  /-- `_env_.F(…)`, a call of a method of a Record. -/
  | callsMethod
  /-- `_O_.[[F]](…)`, a call of an internal method of an object. -/
  | callsInternal
  /-- "Throw a *TypeError* exception", "a newly created *TypeError* object". -/
  | makesError
  /-- One of the primitives that change an object's properties, or that normalize Strings. -/
  | does
  /-- `%X%`: a step names an intrinsic object. -/
  | names
deriving DecidableEq

/-- A use of something as one number, so that a table finds it. -/
def use (way : Way) (x : Name) : Name :=
  let n := match way with
    | .reads => 0 | .sets => 1 | .gives => 2 | .asks => 3 | .calls => 4 | .callsMethod => 5 | .callsInternal => 6 | .makesError => 7 | .does => 8 | .names => 9
  x * 16 + n

/-- The names of some primitives. -/
def nameOfPrim : Prim → Option Name
  | .normalize => some n%"normalize"
  | .localeCompare => some n%"localeCompare"
  | .listSeparator => some n%"listSeparator"
  | .timeZoneName => some n%"timeZoneName"
  | .newSymbol => some n%"newSymbol"
  | _ => none

def nameOfAction : Action → Option Name
  | .createDataProperty | .createAccessorProperty => some n%"createProperty"
  | .replaceWithAccessor | .replaceWithData | .setAttributes => some n%"changeProperty"
  | .removeOwnProperty => some n%"removeProperty"
  | _ => none

def ofExpr : Expr → List Name
  | .field _ f => [use .reads f]
  | .lit (.field f) => [use .gives f]
  | .lit (.intrinsic x) => [use .names x]
  | .call f _ => [use .calls f]
  | .method _ m _ => [use .callsMethod m]
  | .internalMethod _ m _ => [use .callsInternal m]
  | .prim .newError (.lit (.enum x) :: _) => [use .makesError x]
  | .prim p _ => ((nameOfPrim p).map (use .does)).toList
  | _ => []

def ofCond : Cond → List Name
  | .hasSlot _ f | .hasField _ f => [use .asks f]
  | _ => []

def ofStep : Step → List Name
  | .set _ (.field _ f) _ => [use .sets f]
  | .throw_ _ x => [use .makesError x]
  | .act _ a _ => ((nameOfAction a).map (use .does)).toList
  | _ => []

/-- All uses in an algorithm. -/
def usesOf (a : Alg) : List Name := found { expr := ofExpr, cond := ofCond, step := ofStep } a

/-! ## Who has which -/

/-- What is looked for, each with all algorithms that have it. -/
def table : List (Name × List Name) := [
  -- §6.1.4: "no other operations implicitly normalize the strings upon which they operate".
  (use .does n%"normalize", [n%"%String.prototype.normalize%"]),
  (use .does n%"localeCompare", [n%"%String.prototype.localeCompare%"]),
  -- "Operation results are not language- and/or locale-sensitive unless stated otherwise": it is stated for these.
  (use .does n%"listSeparator", [n%"%Array.prototype.toLocaleString%", n%"TypedArrayToLocaleString"]),
  (use .does n%"timeZoneName", [n%"TimeZoneString"]),
  (use .calls n%"NumberInLocale", [n%"%Number.prototype.toLocaleString%", n%"NumberInLocale"]),
  (use .calls n%"BigIntInLocale", [n%"%BigInt.prototype.toLocaleString%"]),
  (use .calls n%"DateInLocale", [n%"%Date.prototype.toLocaleString%", n%"%Date.prototype.toLocaleDateString%",
    n%"%Date.prototype.toLocaleTimeString%"]),
  -- §6.1.5: "Each Symbol has an immutable [[Description]] internal slot".
  (use .does n%"newSymbol", [n%"%Symbol%", n%"%Symbol.for%"]),
  (use .sets n%"Description", []),
  -- §6.1.7.2: [[Call]] and [[Construct]] are only used where an object has been asked for them.
  (use .callsInternal n%"Call", [n%"Call"]),
  (use .callsInternal n%"Construct", [n%"Construct"]),
  (use .calls n%"Construct", [n%"%Array.of%", n%"EvaluateNew", n%"%Array.from%", n%"%Map.groupBy%", n%"%Array.fromAsync%", n%"ArraySpeciesCreate",
    n%"%Reflect.construct%", n%"NewPromiseCapability", n%"%ArrayBuffer.prototype.slice%", n%"TypedArrayCreateFromConstructor",
    n%"Proxy exotic object.[[Construct]]", n%"%RegExp.prototype [ Symbol.split ]%", n%"%SharedArrayBuffer.prototype.slice%",
    n%"%RegExp.prototype [ Symbol.matchAll ]%", n%"bound function exotic object.[[Construct]]", n%"Evaluation@SuperCall.1",
    n%"ClassDefinitionEvaluation@ClassTail.1"]),
  -- §14.7.5.9, §14.7.5.10.2, §27.1.5.2: "is never directly accessible to ECMAScript code": two prototypes are only there for the iterators that inherit from
  -- them, and these only for `for`-`in` statements and for what asks for an async iterator.
  (use .names n%"ForInIteratorPrototype", [n%"CreateForInIterator"]),
  (use .calls n%"CreateForInIterator", [n%"EnumerateObjectProperties"]),
  (use .calls n%"EnumerateObjectProperties", [n%"ForIn/OfHeadEvaluation"]),
  (use .names n%"AsyncFromSyncIteratorPrototype", [n%"CreateAsyncFromSyncIterator"]),
  (use .calls n%"CreateAsyncFromSyncIterator", [n%"GetIterator", n%"%Array.fromAsync%"]),
  -- §7.3.29: "This abstract operation is only invoked by ECMAScript hosts that are web browsers."
  (use .calls n%"HostEnsureCanAddPrivateElement", [n%"PrivateFieldAdd", n%"PrivateMethodOrAccessorAdd"]),
  -- §10.1: [[Extensible]] never becomes *true* again, and only [[SetPrototypeOf]] changes the [[Prototype]] of an object that is there.
  (use .sets n%"Extensible", [n%"MakeBasicObject", n%"CreateBuiltinFunction", n%"OrdinaryPreventExtensions"]),
  (use .sets n%"Prototype", [n%"ArrayCreate", n%"StringCreate", n%"TypedArrayCreate", n%"BoundFunctionCreate", n%"OrdinaryObjectCreate",
    n%"CreateBuiltinFunction", n%"CreateMappedArgumentsObject", n%"OrdinarySetPrototypeOf"]),
  -- §10.1.6.3: properties are created, changed and removed at these places only.
  (use .does n%"createProperty", [n%"ValidateAndApplyPropertyDescriptor", n%"ModuleNamespaceCreate"]),
  (use .does n%"changeProperty", [n%"ValidateAndApplyPropertyDescriptor"]),
  (use .does n%"removeProperty", [n%"OrdinaryDelete"]),
  -- §10.4.4: an arguments object is made with the slot, and what makes it sets it: to *undefined* for an ordinary one. The third is that of `f.arguments`, for a profile.
  (use .gives n%"ParameterMap", [n%"ArgumentsObjectOf", n%"CreateUnmappedArgumentsObject", n%"CreateMappedArgumentsObject"]),
  (use .sets n%"ParameterMap", [n%"ArgumentsObjectOf", n%"CreateUnmappedArgumentsObject", n%"CreateMappedArgumentsObject"]),
  -- §10.4.4: "the [[ParameterMap]] internal slot is only used by `Object.prototype.toString` … to identify them as such".
  (use .asks n%"ParameterMap", [n%"%Object.prototype.toString%"]),
  (use .reads n%"ParameterMap", [n%"ArgumentsObjectOf", n%"CreateUnmappedArgumentsObject", n%"CreateMappedArgumentsObject", n%"arguments exotic object.[[GetOwnProperty]]",
    n%"arguments exotic object.[[DefineOwnProperty]]", n%"arguments exotic object.[[Get]]", n%"arguments exotic object.[[Set]]",
    n%"arguments exotic object.[[Delete]]"]),
  -- §10.5: "The [[ProxyHandler]] and [[ProxyTarget]] internal slots … typically may not be modified."
  (use .sets n%"ProxyHandler", [n%"ProxyCreate", n%"%Proxy.revocable%"]),
  (use .sets n%"ProxyTarget", [n%"ProxyCreate", n%"%Proxy.revocable%"]),
  -- §20.5.4: "The only specified use of [[ErrorData]] is to identify Error, AggregateError, and _NativeError_ instances as Error objects within
  -- `Object.prototype.toString` and `Error.isError`." §20.5.6.4 and §20.5.7.4 say the same.
  (use .asks n%"ErrorData", [n%"%Object.prototype.toString%", n%"%Error.isError%"]),
  (use .reads n%"ErrorData", []),
  (use .sets n%"ErrorData", []),
  -- §20.5.5.1: "This exception is not currently used within this specification."
  (use .makesError n%"EvalError", []),
  (use .makesError n%"Error", []),
  -- §20.5.5.2: "Indicates a value that is not in the set or range of allowable values."
  (use .makesError n%"RangeError", [n%"%Array%", n%"ToIndex", n%"%DataView%", n%"ArrayCreate", n%"GetSetRecord", n%"GetViewValue", n%"SetViewValue",
    n%"ArraySetLength", n%"BigInt::divide", n%"NumberToBigInt", n%"%Math.sumPrecise%", n%"BigInt::remainder", n%"AllocateArrayBuffer",
    n%"CreateByteDataBlock", n%"BigInt::exponentiate", n%"ValidateAtomicAccess", n%"%Array.prototype.with%", n%"%String.fromCodePoint%",
    n%"RevalidateAtomicAccess", n%"%Iterator.prototype.drop%", n%"%Iterator.prototype.take%", n%"%String.prototype.repeat%",
    n%"AllocateSharedArrayBuffer", n%"%Number.prototype.toFixed%", n%"%TypedArray.prototype.set%", n%"SetTypedArrayFromArrayLike",
    n%"%BigInt.prototype.toString%", n%"%Number.prototype.toString%", n%"%TypedArray.prototype.with%", n%"SetTypedArrayFromTypedArray",
    n%"%Date.prototype.toISOString%", n%"%String.prototype.normalize%", n%"%ArrayBuffer.prototype.resize%", n%"%Number.prototype.toPrecision%",
    n%"%Number.prototype.toExponential%", n%"%SharedArrayBuffer.prototype.grow%", n%"InitializeTypedArrayFromArrayBuffer"]),
  -- §20.5.5.3: "Indicate that an invalid reference has been detected": by the operations on References and bindings, and where a call is assigned to (§B.3.9).
  (use .makesError n%"ReferenceError", [n%"GetValue", n%"PutValue", n%"BindThisValue", n%"ForIn/OfBodyEvaluation",
    n%"module namespace exotic object.[[Get]]", n%"Module Environment Record.GetBindingValue", n%"Object Environment Record.GetBindingValue",
    n%"Function Environment Record.GetThisBinding", n%"Object Environment Record.SetMutableBinding", n%"Declarative Environment Record.GetBindingValue",
    n%"Declarative Environment Record.SetMutableBinding", n%"Evaluation@UnaryExpression.2", n%"Evaluation@UpdateExpression.2",
    n%"Evaluation@UpdateExpression.3", n%"Evaluation@UpdateExpression.4", n%"Evaluation@UpdateExpression.5", n%"Evaluation@AssignmentExpression.5",
    n%"Evaluation@AssignmentExpression.6"]),
  -- §20.5.5.4: "Indicates that a parsing error has occurred": of a program, a pattern, JSON, a BigInt, or the digits of base 64 and base 16.
  (use .makesError n%"SyntaxError", [n%"FromHex", n%"ToBigInt", n%"ParseJSON", n%"FromBase64", n%"PerformEval", n%"%JSON.rawJSON%", n%"RegExpInitialize",
    n%"InnerModuleLoading", n%"CreateDynamicFunction", n%"DecodeFinalBase64Chunk", n%"EvalDeclarationInstantiation", n%"GlobalDeclarationInstantiation",
    n%"Source Text Module Record.InitializeEnvironment"]),
  -- §20.5.5.6: "one of the global URI handling functions was used in a way that is incompatible with its definition".
  (use .makesError n%"URIError", [n%"Encode", n%"Decode"]),
  -- §9.1.1.1.9, §9.1.1.2.9: GetThisBinding "is never used within this specification" for a Declarative or an Object Environment Record. Three rules ask for it of what
  -- GetThisEnvironment (§9.4.3) gives, which has a *this* binding, and these two have none. [[Construct]] (§10.2.2) asks the environment that PrepareForOrdinaryCall made, a Function
  -- Environment Record. §9.1.1.2.3 says it of CreateImmutableBinding of an Object Environment
  -- Record: BlockDeclarationInstantiation and the others call it for a new Declarative Environment Record or a global one, whose [[DeclarativeRecord]] gets it.
  -- §9.1.1.5.2: and of DeleteBinding of a Module Environment Record, which `delete x` would ask for (§13.5.1.2), an early error in strict mode code (§13.5.1.1).
  (use .callsMethod n%"GetThisBinding", [n%"ResolveThisBinding", n%"ECMAScript function object.[[Construct]]", n%"Evaluation@SuperProperty.1",
    n%"Evaluation@SuperProperty.2"]),
  (use .callsMethod n%"CreateImmutableBinding", [n%"EvalDeclarationInstantiation", n%"BlockDeclarationInstantiation", n%"GlobalDeclarationInstantiation",
    n%"FunctionDeclarationInstantiation", n%"Source Text Module Record.InitializeEnvironment", n%"Global Environment Record.CreateImmutableBinding",
    n%"ForLoopEvaluation@ForStatement.3", n%"ClassDefinitionEvaluation@ClassTail.1", n%"ForDeclarationBindingInstantiation@ForDeclaration.1",
    n%"InstantiateAsyncFunctionExpression@AsyncFunctionExpression.1+2", n%"InstantiateOrdinaryFunctionExpression@FunctionExpression.1+1",
    n%"InstantiateGeneratorFunctionExpression@GeneratorExpression.1+2", n%"InstantiateAsyncGeneratorFunctionExpression@AsyncGeneratorExpression.1+3"]),
  (use .callsMethod n%"DeleteBinding", [n%"Global Environment Record.DeleteBinding", n%"Evaluation@UnaryExpression.2"]),
  -- §9.1.1: a Module Environment Record is made for a module when it is linked.
  (use .calls n%"NewModuleEnvironment", [n%"Synthetic Module Record.Link", n%"Source Text Module Record.InitializeEnvironment"]),
  -- §9.5.2: a host that is no web browser has the default of HostMakeJobCallback, whose [[HostDefined]] is ~empty~. The host here keeps in that field who registered the callback, and no step
  -- can tell: the one that reads a field of this name reads it of a GraphLoadingState Record, "for communication with the host".
  (use .reads n%"HostDefined", [n%"InnerModuleLoading"]),
  (use .asks n%"HostDefined", []),
  (use .sets n%"HostDefined", []),
  -- §9.8: "an agent does not cause another agent to become blocked except via explicit APIs that provide blocking".
  (use .calls n%"SuspendThisAgent", [n%"DoWait"]),
  (use .calls n%"DoWait", [n%"%Atomics.wait%", n%"%Atomics.waitAsync%"]),
  -- §10.4.7: "[[Prototype]] internal slot that will not change once it is initialized": its [[SetPrototypeOf]] asks SetImmutablePrototype.
  (use .calls n%"OrdinarySetPrototypeOf", [n%"ordinary object.[[SetPrototypeOf]]"]),
  (use .calls n%"SetImmutablePrototype", [n%"module namespace exotic object.[[SetPrototypeOf]]", n%"immutable prototype exotic object.[[SetPrototypeOf]]"]),
  -- §10.4.6, §28.3: "such an object is created for each module that is imported by" a |NameSpaceImport|; `import()` and a name that stands for a namespace ask for it too.
  (use .calls n%"ModuleNamespaceCreate", [n%"GetModuleNamespace"]),
  (use .calls n%"GetModuleNamespace", [n%"ContinueDynamicImport", n%"module namespace exotic object.[[Get]]", n%"Source Text Module Record.InitializeEnvironment"]),
  -- §25.1.2, §25.2.1: the length of a fixed-length buffer.
  (use .sets n%"ArrayBufferByteLength", [n%"DetachArrayBuffer", n%"AllocateArrayBuffer", n%"AllocateSharedArrayBuffer", n%"%ArrayBuffer.prototype.resize%"]),
  (use .sets n%"ArrayBufferByteLengthData", [n%"AllocateSharedArrayBuffer"]),
  -- §27.2: a promise is settled once: only the functions of CreateResolvingFunctions fulfill or reject it, and they ask [[Value]] of _alreadyResolved_ first.
  (use .sets n%"PromiseState", [n%"%Promise%", n%"RejectPromise", n%"FulfillPromise"]),
  (use .calls n%"FulfillPromise", [n%"CreateResolvingFunctions"]),
  (use .calls n%"RejectPromise", [n%"CreateResolvingFunctions"]),
  (use .calls n%"CreateResolvingFunctions", [n%"%Promise%", n%"NewPromiseResolveThenableJob"]),
  -- §27.3.4, §27.4.4, §27.7.4: "The value of the [[IsClassConstructor]] internal slot for all such instances is *false*": *true* is for classes only, and only a class and a
  -- |FunctionDeclaration| or |FunctionExpression|, also one of `Function(…)`, get a [[Construct]].
  (use .sets n%"IsClassConstructor", [n%"MakeClassConstructor", n%"OrdinaryFunctionCreate"]),
  (use .calls n%"MakeClassConstructor", [n%"ClassDefinitionEvaluation@ClassTail.1"]),
  (use .calls n%"MakeConstructor", [n%"CreateDynamicFunction", n%"ClassDefinitionEvaluation@ClassTail.1", n%"InstantiateOrdinaryFunctionObject@FunctionDeclaration.1",
    n%"InstantiateOrdinaryFunctionObject@FunctionDeclaration.2", n%"InstantiateOrdinaryFunctionExpression@FunctionExpression.1-1",
    n%"InstantiateOrdinaryFunctionExpression@FunctionExpression.1+1"]),
  -- §24.3, §24.4: "an ECMAScript implementation must not provide any means to observe a key of a WeakMap that does not require the observer to present the observed key", nor to see
  -- whether a WeakSet has a value without it: these look into the two, and each of them gets the key or the value as an argument.
  (use .reads n%"WeakMapData", [n%"%WeakMap%", n%"%WeakMap.prototype.get%", n%"%WeakMap.prototype.has%", n%"%WeakMap.prototype.set%", n%"%WeakMap.prototype.delete%",
    n%"%WeakMap.prototype.getOrInsert%", n%"%WeakMap.prototype.getOrInsertComputed%"]),
  (use .reads n%"WeakSetData", [n%"%WeakSet%", n%"%WeakSet.prototype.add%", n%"%WeakSet.prototype.has%", n%"%WeakSet.prototype.delete%"]),
  -- §9.9.2: only WeakRefDeref looks at what a WeakRef refers to, and only `deref` asks for it.
  (use .calls n%"WeakRefDeref", [n%"%WeakRef.prototype.deref%"]),
  (use .reads n%"WeakRefTarget", [n%"%WeakRef%", n%"WeakRefDeref", n%"CleanupFinalizationRegistry"]),
  -- §25.1.7: "This internal slot is only ever set by certain embedding environments, not by algorithms in this specification."
  (use .sets n%"ArrayBufferDetachKey", [])]

/-- The same, for looking something up. -/
def users : NameMap (List Name) := .ofEntries table

/-- Whether an algorithm is among the users of all that it uses. -/
def isListed (a : Alg) : Bool := (usesOf a).all fun u => match users.find? u with
  | some who => who.contains a.id
  | none => true

/-- ES2026 has no other users. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, isListed a = true := by
  refine forall_algs (of_parts isListed 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- Nor does ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isListed a = true := by
  refine forall_algs (of_parts isListed 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- The rule of a syntax-directed operation with a name such as `Evaluation@SuperCall.1`. -/
def ruleOf (P : Notation.Program) (id : Name) : Option Alg :=
  (P.sdos.find? (((Name.bytes id).takeWhile (· != 0x40)).foldl (fun n c => n * 256 + c) 0)).bind fun op => (algsOf op).find? (Nat.beq ·.id id)

/-- spec 010 FR12 (§6.1.4, §6.1.5, §6.1.7.2, §7.3.29, §10.1, §10.1.6.3, §10.4.4, §10.5, §14.7.5.10.2, §20.5.4, §20.5.5.1 to §20.5.5.6, §25.1.7, §27.1.5.2): what stands in the table is used by the algorithms beside it and by no
other one, with Annex B or without; and each of them does use it. -/
theorem uses_are_listed : (∀ a ∈ algs Ecma.Gen.Es2026.program, isListed a = true) ∧
    (∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isListed a = true) ∧
    programs.all (fun P => table.all fun (u, who) => who.all fun id =>
      match (P.algs.find? id).or (ruleOf P id) with
      | some a => (usesOf a).contains u
      | none => false) = true := ⟨es2026, annexB, by decide +kernel⟩

/-- The errors that a step throws or creates. -/
def errors : Look Name := {
  expr := fun | .prim .newError (.lit (.enum x) :: _) => [x] | _ => []
  step := fun | .throw_ _ x => [x] | _ => [] }

/-- The errors of §20.5.5 but EvalError, and AggregateError (§20.5.7). -/
def isThrown (x : Name) : Bool := [n%"RangeError", n%"ReferenceError", n%"SyntaxError", n%"TypeError", n%"URIError", n%"AggregateError"].contains x

/-- spec 010 FR12 (§20.5, §20.5.5, §20.5.5.5): "When an ECMAScript implementation detects a runtime error, it throws a new instance of one of the _NativeError_ objects …
or a new instance of the AggregateError object": no step throws or creates an error of another kind. A *TypeError* is what is left "when none of the other
_NativeError_ objects are an appropriate indication of the failure cause": the table above says where the others are thrown. -/
theorem errors_are_native_errors : programs.all (fun P =>
    all (fun a => (found errors a).all isThrown) P.algs && all (fun op => (algsOf op).all fun a => (found errors a).all isThrown) P.sdos) = true := by
  decide +kernel

/-- An algorithm with one step. -/
def alg (s : Step) : Alg := { id := n%"A", clause := n%"test", body := .steps [.repeat_ 1 [s]] }

/-- spec 010 FR12, spec 005 FR13: each kind of use is seen, in a step under another one, in a condition, and in the steps of a closure. -/
theorem uses_are_seen :
    [Step.throw_ 2 n%"EvalError", .set 2 (.field .thisValue n%"Description") .thisValue,
      .assert 2 (.not (.hasSlot .thisValue n%"ErrorData")), .act 2 .removeOwnProperty [], .return_ 2 (.internalMethod .thisValue n%"Call" []),
      .perform 2 (.closure false [] [] [.perform 1 (.prim .normalize [.thisValue])]),
      .let_ 2 n%"error" (.call n%"ThrowCompletion" [.prim .newError [.lit (.enum n%"EvalError")]]), .return_ 2 (.lit (.intrinsic n%"ForInIteratorPrototype"))].all (fun s => !isListed (alg s)) = true ∧
    [Step.throw_ 2 n%"TypeError", .set 2 (.field .thisValue n%"Name") .thisValue, .return_ 2 (.field .thisValue n%"Description"),
      .assert 2 (.hasSlot .thisValue n%"MapData")].all (fun s => isListed (alg s)) = true := by decide +kernel

end EcmaEngine.UsesTest
