import Web.Idl.DictionaryTest

/-!
# What an object has from the start, and what a promise is reacted to with

Web IDL's steps run here for a new object of an interface, for a value that steps end without, and for the reaction to a promise of a type that has one value only.
-/

namespace Web.Idl.ObjectTest

open Ecma Machine Notation Web.InfraTest DictionaryTest

/-- What an algorithm of `DictionaryTest.program`, with those of a case, returns, or why it stops. -/
def runWith (own : List Alg) (args : List V) (alg : Name := n%"Main") : V :=
  let program := DictionaryTest.programWith own
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program Web.InfraTest.host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-! ## The slots of an object -/

/-- An interface, with what the texts say that its objects have. -/
def interface (name : Utf16) (inherited : V) (more : List (Name × V)) : V :=
  .r n%"Record" ([(n%"identifier", .s name), (n%"inherited interface", inherited), (n%"regular attributes", .xs [])] ++ more)

def slot (name : Name) (first : Option V) : V := .r n%"Record" ((n%"name", .e name) :: (first.map (n%"first value", ·)).toList)

def exception : V := interface u%"DOMException" .null [(n%"slots of its objects", .xs [slot n%"name" none, slot n%"message" none])]

def quota : V := interface u%"QuotaExceededError" exception [(n%"slots of its objects", .xs [slot n%"requested" (some .null), slot n%"quota" (some .null)])]

/-- `Main ( interface, names )`: creates an object with [[Prototype]] and [[Extensible]], and returns the values of the slots with these names, in a List. -/
def mainOfSlots : Alg :=
  let x (name : Name) : Expr := .var name
  { id := n%"Main", clause := n%"case", params := [{ name := n%"interface" }, { name := n%"names" }]
    body := .steps [
      .let_ 1 n%"object" (.call n%"MakeAnObjectThatImplements" [x n%"interface", .list [.lit (.field n%"Prototype"), .lit (.field n%"Extensible")], .lit .null]),
      .let_ 2 n%"found" (.list []),
      .forEach 3 n%"name" (x n%"names") [.act 0x0300 .append [.prim .fieldNamed [x n%"object", x n%"name"], x n%"found"]],
      .return_ 4 (x n%"found")] }

/-- spec 020 FR1 (Web IDL §2.8.3, §4.4): an object has the slots that the texts say of its interface and of those that it inherits from, each with its first value where one is said.
One that no text says is not there, and asking for it stops the run. -/
theorem an_object_has_what_its_interfaces_say :
    same (runWith [mainOfSlots] [quota, .xs [.e n%"requested", .e n%"quota", .e n%"Extensible"]]) (.xs [.null, .null, .b true]) = true ∧
      same (runWith [mainOfSlots] [exception, .xs [.e n%"name"]]) (.xs [.other]) = true ∧
      (match runWith [mainOfSlots] [exception, .xs [.e n%"quota"]] with | .stops _ => true | _ => false) = true := by decide +kernel

/-- spec 020 FR1 (Web IDL §2.5.11, §2.5.12): the map entries and the set entries of an object are there from the start, and empty; an object of an interface without such a declaration has none. -/
theorem entries_are_empty_at_first :
    let entries (declaration : Name) := interface u%"M" .null [(declaration, .r n%"Record" [])]
    same (runWith [mainOfSlots] [entries n%"maplike declaration", .xs [.e n%"map entries"]]) (.xs [.m []]) = true ∧
      same (runWith [mainOfSlots] [entries n%"setlike declaration", .xs [.e n%"set entries"]]) (.xs [.xs []]) = true ∧
      (match runWith [mainOfSlots] [interface u%"M" .null [], .xs [.e n%"map entries"]] with | .stops _ => true | _ => false) = true := by decide +kernel

/-- `Main ( interface )`: creates an object of an interface whose Record has [[first states of its objects]], and returns what stands in [[path]]. -/
def mainOfFirstStates : Alg :=
  let x (name : Name) : Expr := .var name
  { id := n%"Main", clause := n%"case", params := [{ name := n%"interface" }]
    body := .steps [
      .let_ 1 n%"object" (.call n%"MakeAnObjectThatImplements" [x n%"interface", .list [.lit (.field n%"Prototype")], .lit .null]),
      .return_ 2 (.field (x n%"object") n%"path")] }

/-- `initial …` of a case: adds an item to [[path]], which the one before it has made. -/
def begins (id : Name) (item : Utf16) (isFirst : Bool) : Alg :=
  let path : Expr := .field (.var n%"object") n%"path"
  { id, clause := n%"case", params := [{ name := n%"object" }]
    body := .steps ((if isFirst then [.set 1 path (.list [])] else []) ++ [.act 2 .append [.lit (.string item), path], .return_ 3 (.lit (.enum n%"unused"))]) }

/-- spec 020 FR1 (Web IDL §3.8; HTML §4.12.5.1.6, “its path must be initialized to zero subpaths”): the algorithms that give an object its first state run when it is made, those of what its interface inherits from
first, and those of one interface in their order. -/
theorem first_states_run_from_the_top :
    let state (algorithms : List Name) : List (Name × V) := [(n%"first states of its objects", .xs (algorithms.map .f)), (n%"slots of its objects", .xs [slot n%"path" none])]
    let above := interface u%"CanvasPath" .null (state [n%"initial CanvasPath"])
    let own := interface u%"Path2D" above (state [n%"initial Path2D", n%"initial Path2D of svg2"])
    same (runWith [mainOfFirstStates, begins n%"initial CanvasPath" u%"above" true, begins n%"initial Path2D" u%"own" false, begins n%"initial Path2D of svg2" u%"another text" false] [own])
      (.xs [.s u%"above", .s u%"own", .s u%"another text"]) = true := by decide +kernel

/-! ## `undefined` -/

/-- `Main ( type )`: what steps that end without a value give, as a value of a type in JavaScript: *true* when that is *undefined*. -/
def mainOfNothing : Alg :=
  { id := n%"Main", clause := n%"case", params := [{ name := n%"type" }]
    body := .steps [
      .let_ 1 n%"value" (.mustBeNormal (.call n%"ConvertToJavaScript" [.lit (.enum n%"unused"), .var n%"type"])),
      .if_ 2 (.is (.var n%"value") (.lit .undefined)) [.return_ 3 (.lit (.bool true))] [.return_ 4 (.lit (.bool false))]] }

/-- spec 020 FR1 (Web IDL §3.2.2): "The unique IDL `undefined` value is converted to the JavaScript undefined value.", also when it is an `any` value: steps that end without a
value have that one. -/
theorem steps_without_a_value_give_undefined :
    [n%"undefined", n%"any"].all (fun kind => same (runWith [mainOfNothing] [plain kind]) (.b true)) = true := by decide +kernel

/-! ## Reactions to a promise -/

/-- `React ( promise, whenFulfilled, whenRejected )`, as far as the steps that it is given are concerned: they are performed as when a promise with this [[type parameter]] was
fulfilled with *undefined*. -/
def react : Alg :=
  { id := n%"React", clause := n%"case", params := [{ name := n%"promise" }, { name := n%"whenFulfilled" }, { name := n%"whenRejected" }], completion := true
    body := .steps [.return_ 1 (.returnIfAbrupt (.call n%"TheResultOfPerforming" [.var n%"whenFulfilled", .lit .undefined, .field (.var n%"promise") n%"type parameter"]))] }

/-- The steps under “reacting to _promise_”, which are given nothing. -/
def theSteps : Alg := { id := n%"TheSteps", clause := n%"case", completion := true, body := .steps [.return_ 1 (.lit (.string u%"done"))] }

/-- `Main ( type )`: reacts to a promise of a type in either case. -/
def mainOfReactions : Alg :=
  { id := n%"Main", clause := n%"case", params := [{ name := n%"type" }]
    body := .steps [
      .let_ 1 n%"promise" (.record n%"Record" [n%"type parameter"] [.var n%"type"]),
      .return_ 2 (.mustBeNormal (.call n%"ReactInEitherCase" [.var n%"promise", .lit (.algorithm n%"TheSteps")]))] }

/-- spec 020 FR1 (Web IDL §3.2.24.1): steps that react in either case are performed whatever the type of the promise is, also when they get no value because it is `undefined`. -/
theorem steps_react_to_a_promise_without_a_value :
    [n%"undefined", n%"any"].all (fun kind => same (runWith [mainOfReactions, react, theSteps] [plain kind]) (.s u%"done")) = true := by decide +kernel

end Web.Idl.ObjectTest
