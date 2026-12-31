import Web.Idl.DictionaryTest

/-!
# Steps of Web IDL that asked for something that isn't there

Each of these stopped at a value that the text allows, and no check had seen it before a program ran the step: an interface without `[Global]`, a callback interface without `[Exposed]`, a type of a typed
array, one with an extended attribute, and an array to be frozen. The cases run the text's own algorithms.
-/

namespace Web.Idl.PlacesTest

open Ecma Machine Notation Web.InfraTest Web.Idl.DictionaryTest

def x (name : Name) : Expr := .var name
def text (s : Utf16) : Expr := .lit (.string s)
def record (fields : List (Name × Expr)) : Expr := .record n%"Record" (fields.map (·.1)) (fields.map (·.2))

/-- What a program with the text and these algorithms gives when it runs `Main`; `more` are the names of what it calls of ES2026. -/
def runs (own : List Alg) (body : List Step) (more : List Name := [n%"IsFixedLengthArrayBuffer", n%"TypedArrayElementSize"]) : V :=
  let program := programWith ({ id := n%"Main", clause := n%"case", params := [], body := .steps body } :: own) more
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match activate program n%"Main" [] σ with
    | .error why => .stops why
    | .ok (frame, σ) => match Machine.run 100000 program Web.InfraTest.host ⟨[frame], [], agent, σ, page, 0⟩ [] with
      | .done v c _ => show_ c.store 8 v
      | .stop why _ _ => .stops why
      | _ => .goesOn

/-! ## Exposure (§3.3.7, §3.7.8, §3.8) -/

/-- An interface with its name, what it inherits from, and the names that `[Global]` gives it, if it has any. -/
def interface (name : Utf16) (inherited : Expr) (globals : List Utf16) : Expr :=
  record ([(n%"construct", .lit (.enum n%"interface")), (n%"identifier", text name), (n%"inherited interface", inherited)] ++
    if globals.isEmpty then [] else [(n%"Global", .list (globals.map text))])

/-- A realm whose global object is a `Window`, which is an `EventTarget`, and an `EventTarget` has no global names. It is in no cross-origin isolated page. -/
def realm (p : StepPath) : List Step := [
  .let_ p n%"global" (.call n%"MakeBasicObject" [.list [.lit (.field n%"PrimaryInterface")]]),
  .set p (.field (x n%"global") n%"PrimaryInterface") (interface u%"Window" (interface u%"EventTarget" (.lit .null) []) [u%"Window"]),
  .let_ p n%"realm" (record [(n%"GlobalObject", x n%"global"), (n%"HostDefined", record [(n%"cross-origin isolated capability", .lit (.algorithm n%"IsIsolated"))])])]

/-- What HTML says of a settings object, for no case here is about that: it is a secure context and isn't isolated. -/
def ofHtml : List Alg := [
  { id := n%"IsASecureContext", clause := n%"case", params := [{ name := n%"settings" }], body := .steps [.return_ 1 (.lit (.bool true))] },
  { id := n%"IsIsolated", clause := n%"case", params := [], body := .steps [.return_ 1 (.lit (.bool false))] }]

/-- spec 020 FR2 (Web IDL §3.3.7, §3.3.8): whether a global object implements an interface with one of some names. `EventTarget` has no `[Global]` and so no global names, and the steps go on with it all the same. -/
theorem interfaces_without_global_names :
    let ask (names : List Utf16) : List Step := realm 1 ++ [.return_ 2 (.call n%"ImplementsOneOf" [x n%"global", .list (names.map text)])]
    same (runs [] (ask [u%"Window"])) (.b true) = true ∧ same (runs [] (ask [u%"Worker"])) (.b false) = true := by decide +kernel

/-- spec 020 FR2 (Web IDL §2.4, §3.8): only a callback interface with constants has to say where it is exposed, and the global object has a property for each of those alone. One without them, as
`EventListener` is, is not asked. -/
theorem callback_interfaces_without_constants :
    let callback (name : Utf16) (constants : List Expr) (more : List (Name × Expr)) : Expr :=
      record ([(n%"construct", .lit (.enum n%"callback interface")), (n%"identifier", text name), (n%"constants", .list constants), (n%"extended attributes", .call n%"MapOf" [])] ++ more)
    let declared : Alg := { id := n%"TheIDLDeclarations", clause := n%"case", params := [], body := .steps [.return_ 1 (record [(n%"callback interfaces",
      .list [callback u%"EventListener" [] [], callback u%"NodeFilter" [text u%"FILTER_ACCEPT"] [(n%"Exposed", text u%"Window")], callback u%"Other" [text u%"ONE"] [(n%"Exposed", text u%"Worker")]])])] }
    let names : List Step := realm 1 ++ [.let_ 2 n%"names" (.list []),
      .forEach 3 n%"one" (.call n%"CallbackInterfacesWithConstants" [x n%"realm"]) [.act 0x0300 .append [.field (x n%"one") n%"identifier", x n%"names"]], .return_ 4 (x n%"names")]
    same (runs (declared :: ofHtml) names) (.xs [.s u%"NodeFilter"]) = true := by decide +kernel

set_option exponentiation.threshold 2100 in
/-- spec 020 FR2 (Web IDL §3.7.8): "If the interface has an exposed stringifier, then there must exist a property": one that is declared by itself has extended attributes, too, and is asked where it is
exposed. Geometry has one that is there in windows and not in workers, `[Exposed=Window] stringifier;`. -/
theorem stringifiers_are_where_they_are_exposed :
    let member (exposed : List Utf16) : Expr := record ([(n%"construct", .lit (.enum n%"interface member")), (n%"identifier", text u%""), (n%"extended attributes", .list (if exposed.isEmpty then [] else [text u%"Exposed"])),
      (n%"host interface", x n%"matrix"), (n%"declared on", x n%"matrix")] ++ if exposed.isEmpty then [] else [(n%"Exposed", .list (exposed.map text))])
    let steps (exposed : List Utf16) : List Step := realm 1 ++ [
      .let_ 2 n%"matrix" (record [(n%"construct", .lit (.enum n%"interface")), (n%"identifier", text u%"DOMMatrixReadOnly"), (n%"extended attributes", .list []),
        (n%"Exposed", .list [text u%"Window", text u%"Worker"]), (n%"stringifier", .lit (.enum n%"declaration"))]),
      .set 3 (.field (x n%"matrix") n%"stringifier member") (member exposed),
      .let_ 4 n%"context" (.prim .newContext []), .act 4 .setComponent [x n%"context", .lit (.enum n%"Realm"), x n%"realm"], .act 4 .pushContext [x n%"context"],
      .set 5 (.field (x n%"realm") n%"Intrinsics") (record [(n%"Function.prototype", .lit .null)]),
      .let_ 6 n%"target" (.call n%"OrdinaryObjectCreate" [.lit .null]),
      .perform 7 (.call n%"DefineTheStringifier" [x n%"matrix", x n%"target", x n%"realm"]),
      .let_ 8 n%"property" (.mustBeNormal (.internalMethod (x n%"target") n%"GetOwnProperty" [text u%"toString"])),
      .if_ 9 (.is (x n%"property") (.lit .undefined)) [.return_ 0x0901 (.lit (.bool true))] [.return_ 0x0902 (.lit (.bool false))]]
    let functions : List Name := [n%"CreateBuiltinFunction", n%"SetFunctionLength", n%"SetFunctionName", n%"DefinePropertyOrThrow"]
    [([], false), ([u%"Window"], false), ([u%"Worker"], true)].all (fun (exposed, isGone) => same (runs ofHtml (steps exposed) functions) (.b isGone)) = true := by decide +kernel

/-! ## Typed arrays and frozen arrays (§3.2.26, §3.2.27) -/

/-- The type of a typed array by its name. -/
def typeNamed (name : Utf16) : Expr := record [(n%"kind", .lit (.enum n%"buffer source type")), (n%"name", text name)]

/-- A typed array of a kind, as far as the steps here look at it. -/
def typedArray (p : StepPath) (name : Utf16) : List Step :=
  let slots : List (Name × Expr) := [(n%"TypedArrayName", text name), (n%"ViewedArrayBuffer", .call n%"MakeBasicObject" [.list [.lit (.field n%"ArrayBufferData")]])]
  .let_ p n%"view" (.call n%"MakeBasicObject" [.list (slots.map fun one => .lit (.field one.1))]) :: slots.map fun one => .set p (.field (x n%"view") one.1) one.2

/-- spec 020 FR2 (Web IDL §3.2.26): the element size is asked of a type, to make a view, and of a view, to write into it. -/
theorem element_sizes_of_types_and_views :
    let size (one : Expr) : Expr := .call n%"ElementSizeOf" [one]
    same (runs [] (typedArray 1 u%"Float64Array" ++ [.return_ 2 (.list [size (typeNamed u%"Uint8Array"), size (typeNamed u%"BigInt64Array"), size (x n%"view")])])) (.xs [.n 1, .n 8, .n 8]) = true := by
  decide +kernel

/-- spec 020 FR2 (Web IDL §3.2.26): a typed array is one of a type with extended attributes too, such as `[AllowShared] Uint8Array`. -/
theorem typed_arrays_of_annotated_types :
    let allowed : Expr := record [(n%"kind", .lit (.enum n%"annotated type")), (n%"inner type", typeNamed u%"Uint8Array"), (n%"annotations", .list [text u%"AllowShared"])]
    same (runs [] (typedArray 1 u%"Uint8Array" ++ [.let_ 2 n%"given" (.call n%"ConvertToTypedArray" [x n%"view", allowed]), .return_ 3 (.field (x n%"given") n%"Type")])) (.e n%"normal") = true := by
  decide +kernel

/-- What the conversion of a list to an array calls of ES2026. -/
def arrays : List Name := [n%"ArrayCreate", n%"Array exotic object.[[DefineOwnProperty]]", n%"ArraySetLength", n%"SetIntegrityLevel", n%"ordinary object.[[PreventExtensions]]",
  n%"OrdinaryPreventExtensions", n%"DefinePropertyOrThrow", n%"ToUint32", n%"ToNumber"]

/-- spec 020 FR2 (Web IDL §3.2.27): an array of the type `FrozenArray` is frozen: no element comes to it, and its length can not be written. -/
theorem frozen_arrays_are_frozen :
    let realm : List Step := [.let_ 1 n%"context" (.prim .newContext []), .act 2 .setComponent [x n%"context", .lit (.enum n%"Realm"), record [(n%"Intrinsics", record [(n%"Array.prototype", .lit .null)])]],
      .act 3 .pushContext [x n%"context"]]
    let array : List Step := [.let_ 4 n%"array" (.mustBeNormal (.call n%"CreateAFrozenArray" [.list [], record [(n%"kind", .lit (.enum n%"DOMString"))]])),
      .let_ 5 n%"length" (.mustBeNormal (.internalMethod (x n%"array") n%"GetOwnProperty" [text u%"length"])),
      .return_ 6 (.list [.field (x n%"length") n%"Value", .field (x n%"length") n%"Writable", .mustBeNormal (.internalMethod (x n%"array") n%"IsExtensible" [])])]
    same (runs [] (realm ++ array) arrays) (.xs [.num 0, .b false, .b false]) = true := by decide +kernel

end Web.Idl.PlacesTest
