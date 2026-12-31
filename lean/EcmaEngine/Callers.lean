import Ecma.Ops

/-!
# Who a function says that it was called by

A function that is not strict has a *"caller"* in every engine, and the standard leaves room for it (§10.2.4, §17.1; DIFFERENCES.md, `caller-of-a-function`).
Where another such function called it that is the answer, and *null* where a script or strict code did. The engines differ in what they make of all else that can
stand in between: built-in functions, `eval`, generators and async functions, and the code of a class that is in no method.

It was found by calling: each function that can be reached from the global object, with values whose methods ask who called them, in Node 26.15.1,
SpiderMonkey 162.0.2 and JavaScriptCore 331672 (`tests/profiles/caller-of-a-function.js` and `caller-through-functions.js` have a part of it).
-/

namespace EcmaEngine

open Ecma

/-- How an engine finds the caller of a function. -/
inductive Callers where
  | v8
  | spidermonkey
  | javascriptcore
deriving DecidableEq, Repr

namespace Callers

/-- The constructor of a class that has none of its own: ECMA-262 makes a built-in function for it (§15.7.14). -/
def defaultConstructor : Name := n%"ClassDefinitionEvaluation@ClassTail.1#01"

/-- The built-in functions that V8 looks past: those that are written in C++. The others end the search with *null*. -/
def pastInV8 : List Name := [
  n%"%Array%", n%"%Array.prototype.concat%", n%"%Array.prototype.fill%", n%"%Array.prototype.pop%", n%"%Array.prototype.push%", n%"%ArrayBuffer%",
  n%"%ArrayBuffer.prototype.resize%", n%"%ArrayBuffer.prototype.slice%", n%"%ArrayBuffer.prototype.transfer%", n%"%ArrayBuffer.prototype.transferToFixedLength%",
  n%"%AsyncFunction%", n%"%AsyncGeneratorFunction%", n%"%Atomics.isLockFree%", n%"%Atomics.notify%", n%"%Atomics.wait%", n%"%Atomics.waitAsync%", n%"%BigInt%",
  n%"%BigInt.asIntN%", n%"%BigInt.asUintN%", n%"%BigInt.prototype.toLocaleString%", n%"%BigInt.prototype.toString%", n%"%DataView%", n%"%Date%", n%"%Date.UTC%",
  n%"%Date.parse%", n%"%Date.prototype.setDate%", n%"%Date.prototype.setFullYear%", n%"%Date.prototype.setHours%", n%"%Date.prototype.setMilliseconds%",
  n%"%Date.prototype.setMinutes%", n%"%Date.prototype.setMonth%", n%"%Date.prototype.setSeconds%", n%"%Date.prototype.setTime%", n%"%Date.prototype.setUTCDate%",
  n%"%Date.prototype.setUTCFullYear%", n%"%Date.prototype.setUTCHours%", n%"%Date.prototype.setUTCMilliseconds%", n%"%Date.prototype.setUTCMinutes%",
  n%"%Date.prototype.setUTCMonth%", n%"%Date.prototype.setUTCSeconds%", n%"%Date.prototype.setYear%", n%"%Date.prototype.toJSON%",
  n%"%Date.prototype.toLocaleDateString%", n%"%Date.prototype.toLocaleString%", n%"%Date.prototype.toLocaleTimeString%", n%"%Error%", n%"%Error.prototype.toString%",
  n%"%EvalError%", n%"%Function%", n%"%Function.prototype.apply%", n%"%Function.prototype.bind%", n%"%Function.prototype.call%", n%"%GeneratorFunction%", n%"%JSON.parse%",
  n%"%JSON.rawJSON%", n%"%JSON.stringify%", n%"%Number.prototype.toExponential%", n%"%Number.prototype.toFixed%", n%"%Number.prototype.toLocaleString%",
  n%"%Number.prototype.toPrecision%", n%"%Object.defineProperties%", n%"%Object.defineProperty%", n%"%Object.freeze%", n%"%Object.getOwnPropertyDescriptors%",
  n%"%Object.getOwnPropertySymbols%", n%"%Object.isFrozen%", n%"%Object.isSealed%", n%"%Object.prototype.__defineGetter__%", n%"%Object.prototype.__defineSetter__%",
  n%"%Object.prototype.__lookupGetter__%", n%"%Object.prototype.__lookupSetter__%", n%"%Object.prototype.propertyIsEnumerable%", n%"%Object.seal%", n%"%RangeError%",
  n%"%ReferenceError%", n%"%Reflect.apply%", n%"%Reflect.construct%", n%"%Reflect.defineProperty%", n%"%Reflect.ownKeys%", n%"%Reflect.set%",
  n%"%RegExp.prototype.toString%", n%"%SharedArrayBuffer%", n%"%SharedArrayBuffer.prototype.grow%", n%"%SharedArrayBuffer.prototype.slice%", n%"%String.fromCodePoint%",
  n%"%String.prototype.lastIndexOf%", n%"%String.prototype.localeCompare%", n%"%String.prototype.normalize%", n%"%String.prototype.toLocaleUpperCase%",
  n%"%String.prototype.toUpperCase%", n%"%String.raw%", n%"%Symbol%", n%"%Symbol.for%", n%"%SyntaxError%", n%"%TypeError%", n%"%TypedArray.prototype.copyWithin%",
  n%"%TypedArray.prototype.fill%", n%"%TypedArray.prototype.includes%", n%"%TypedArray.prototype.indexOf%", n%"%TypedArray.prototype.lastIndexOf%", n%"%URIError%",
  n%"%Uint8Array.fromBase64%", n%"%Uint8Array.fromHex%", n%"%Uint8Array.prototype.setFromBase64%", n%"%Uint8Array.prototype.setFromHex%",
  n%"%Uint8Array.prototype.toBase64%", n%"%Uint8Array.prototype.toHex%", n%"%decodeURI%", n%"%decodeURIComponent%", n%"%encodeURI%", n%"%encodeURIComponent%",
  n%"%escape%", n%"%eval%", n%"%get Object.prototype.__proto__%", n%"%set Object.prototype.__proto__%", n%"%unescape%",
  n%"CreatePromiseAllResolveElement#01", n%"PerformPromiseAllSettled#01", n%"PerformPromiseAllSettled#02", n%"PerformPromiseAny#01"]

/-- The functions of promises that V8 gives as the caller themselves: the two that a promise is settled with, and those that `finally` makes. -/
def seenInV8 : List Name := [n%"CreateResolvingFunctions#01", n%"CreateResolvingFunctions#02", n%"%Promise.prototype.finally%#01", n%"%Promise.prototype.finally%#03"]

/-- The built-in functions that JavaScriptCore looks past. The others end the search with *null*. -/
def pastInJavaScriptCore : List Name := [
  n%"%Function.prototype.call%", n%"%Function.prototype.apply%", n%"%Reflect.apply%", n%"%Reflect.construct%", n%"%ArrayIteratorPrototype.next%",
  n%"%WrapForValidIteratorPrototype.next%", n%"%WrapForValidIteratorPrototype.return%", n%"%Iterator.prototype.forEach%", n%"%Iterator.prototype.toArray%",
  n%"%Array.prototype.flatMap%", n%"%Function.prototype [ Symbol.hasInstance ]%", n%"CreateResolvingFunctions#01"]

/-- How many characters a name has. -/
def sizeOf (x : Name) : Nat := Nat.log2 x / 8 + 1

/-- Whether a name starts with another one. -/
def startsWith (x start : Name) : Bool := Nat.ble (sizeOf start) (sizeOf x) && Nat.beq (Nat.shiftRight x (8 * (sizeOf x - sizeOf start))) start

/-- V8 has Temporal and Intl in C++, too, but for the formatting of lists. -/
def isLaterInV8 (a : Name) : Bool :=
  let ofLists := [n%"%Intl.ListFormat.prototype.format%", n%"%Intl.ListFormat.prototype.formatToParts%"]
  let ofObjects := [n%"%DateTime format function%", n%"%Number format function%", n%"%Collator compare function%"]
  ofObjects.any (Nat.beq a) || [n%"%Temporal.", n%"%get Temporal.", n%"%Intl.", n%"%get Intl."].any (startsWith a) && !ofLists.any (Nat.beq a)

/-- What the search makes of a built-in function, by its algorithm, or of another kind of code (`Ecma.Ops.seenAsCaller`). -/
def of (engine : Callers) (a : Name) : SeenAs :=
  match engine with
  | .v8 =>
    if [n%"eval"].any (Nat.beq a) || pastInV8.any (Nat.beq a) || isLaterInV8 a then .past
    else if Nat.beq a n%"generator" || seenInV8.any (Nat.beq a) then .itself
    else .nobody
  | .spidermonkey => if [n%"generator", n%"field", defaultConstructor].any (Nat.beq a) then .nobody else .past
  | .javascriptcore =>
    if Nat.beq a defaultConstructor then .itself
    else if Nat.beq a n%"field" || pastInJavaScriptCore.any (Nat.beq a) then .past
    else .nobody

end Callers

end EcmaEngine
