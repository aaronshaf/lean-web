import Ecma.Ops

/-!
# The source text of a function that is not written in the program

`Function.prototype.toString` gives it (§20.2.3.5): "an implementation-defined String source code representation". It is to have the syntax of a |NativeFunction|, whose
name is a |PropertyName|, and that name is to be the [[InitialName]] of the function. Both can not hold where the name is none, as in `RegExp`'s `$&`
(`docs/spec-issues/text-of-an-odd-name.md`), and the engines write such a name all the same.

A getter or setter has "get" or "set" in front of its name. Whether [[InitialName]] has it as well is left to the implementation, for each function (§10.2.9, step 6.b.ii):
V8 has it always, SpiderMonkey never, and JavaScriptCore for the functions below.

It was found by calling: the text of every function that can be reached from the global object, in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672, and of those that
only a running program gets (`tests/profiles/text-of-an-accessor.js`, `text-of-a-function-without-a-name.js`, `text-of-a-bound-function.js` and others have a part of it).
-/

namespace EcmaEngine

open Ecma

/-- How an implementation writes these texts. -/
inductive NativeTexts where
  /-- As the standard asks: a text that would not have the syntax has no name. The rest is as in V8. -/
  | standard
  | v8
  | spidermonkey
  | javascriptcore
deriving DecidableEq, Repr

namespace NativeTexts

/-- The getters and setters whose text says in JavaScriptCore what they are. -/
def withPrefixInJavaScriptCore : List Name := [
  n%"%get Object.prototype.__proto__%", n%"%set Object.prototype.__proto__%",
  n%"%get Array [ Symbol.species ]%", n%"%get ArrayBuffer [ Symbol.species ]%", n%"%get Map [ Symbol.species ]%", n%"%get Promise [ Symbol.species ]%",
  n%"%get RegExp [ Symbol.species ]%", n%"%get Set [ Symbol.species ]%", n%"%get SharedArrayBuffer [ Symbol.species ]%", n%"%get TypedArray [ Symbol.species ]%",
  n%"%get RegExp.prototype.dotAll%", n%"%get RegExp.prototype.flags%", n%"%get RegExp.prototype.global%", n%"%get RegExp.prototype.hasIndices%",
  n%"%get RegExp.prototype.ignoreCase%", n%"%get RegExp.prototype.multiline%", n%"%get RegExp.prototype.source%", n%"%get RegExp.prototype.sticky%",
  n%"%get RegExp.prototype.unicode%", n%"%get RegExp.prototype.unicodeSets%",
  n%"%get Map.prototype.size%", n%"%get Set.prototype.size%",
  n%"%get ArrayBuffer.prototype.byteLength%", n%"%get ArrayBuffer.prototype.detached%", n%"%get ArrayBuffer.prototype.maxByteLength%",
  n%"%get ArrayBuffer.prototype.resizable%", n%"%get SharedArrayBuffer.prototype.byteLength%", n%"%get SharedArrayBuffer.prototype.growable%",
  n%"%get SharedArrayBuffer.prototype.maxByteLength%", n%"%get DataView.prototype.byteLength%",
  n%"%get TypedArray.prototype.buffer%", n%"%get TypedArray.prototype.byteLength%", n%"%get TypedArray.prototype.byteOffset%", n%"%get TypedArray.prototype.length%",
  n%"%get TypedArray.prototype [ Symbol.toStringTag ]%",
  n%"%get DisposableStack.prototype.disposed%", n%"%get AsyncDisposableStack.prototype.disposed%"]

/-- Whether [[InitialName]] has the prefix of a getter or setter, by its algorithm (`Ecma.Ops.keepsPrefix`). -/
def keepsPrefix (t : NativeTexts) (what : Name) : Bool :=
  match t with
  | .standard | .v8 => true
  | .spidermonkey => false
  | .javascriptcore => withPrefixInJavaScriptCore.any (Nat.beq what)

/-- The functions without a name that have no space in SpiderMonkey before the parentheses either: bound ones, those that `Promise.all` and its companions and
`finally` make, the one that revokes a Proxy, and %ThrowTypeError%. The other ones without a name have the space. -/
def withoutSpaceInSpiderMonkey : List Name := [
  n%"bound function exotic object.[[Call]]", n%"%ThrowTypeError%", n%"%Proxy.revocable%#01",
  n%"CreatePromiseAllResolveElement#01", n%"PerformPromiseAllSettled#01", n%"PerformPromiseAllSettled#02", n%"PerformPromiseAny#01",
  n%"PerformPromiseAllKeyed#01", n%"PerformPromiseAllKeyed#02",
  n%"%Promise.prototype.finally%#01", n%"%Promise.prototype.finally%#01#01", n%"%Promise.prototype.finally%#03", n%"%Promise.prototype.finally%#03#01"]

/-- What stands behind the parentheses: on three lines in SpiderMonkey and JavaScriptCore. -/
def code : NativeTexts → Utf16
  | .standard | .v8 => u%" { [native code] }"
  | .spidermonkey | .javascriptcore => u%" {\n    [native code]\n}"

/-- The text of a function, by its algorithm, or by its [[Call]] when it is none of those that are built in, and by its [[InitialName]] (`Ecma.Ops.nativeText`). -/
def text (t : NativeTexts) (what : Name) (name : List Nat) : List Nat :=
  let head := match t, name with
    | .spidermonkey, [] => if withoutSpaceInSpiderMonkey.any (Nat.beq what) then u%"function".units else u%"function ".units
    | .javascriptcore, _ => if Nat.beq what n%"Proxy exotic object.[[Call]]" then u%"function ProxyObject".units else u%"function ".units ++ name
    | _, _ => u%"function ".units ++ name
  head ++ u%"()".units ++ t.code.units

end NativeTexts

end EcmaEngine
