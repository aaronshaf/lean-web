import Ecma.Notation.Program

/-!
# Conditions that the text gives in prose

A few early error rules ask something that no expression can answer, because it takes other syntax-directed
operations: "the PrivateBoundIdentifiers of |ClassElementList| contains any duplicate entries, unless …". Their
meaning is an algorithm here, in the notation, and lowering turns the condition into a call of it. Each quotes
the sentence. The name starts with `#`, as no name of a standard does.
-/

namespace Ecma.Lower.Prose

open Notation

/-- An algorithm that answers a question about Parse Nodes. The numbers of the steps are positions, for the
reports of a run that stops. -/
def question (id : Name) (clause : ClauseId) (params : List Name) (steps : List Step) : Alg :=
  { id, clause, params := params.map fun x => { name := x }, body := .steps steps }

def var (x : Name) : Expr := .var x
def yes : Expr := .lit (.bool true)
def no : Expr := .lit (.bool false)
def int (n : Int) : Expr := .lit (.math n 1)

/-- The outermost instances of a nonterminal in the Parse Node `x`. -/
def items (nt : Name) (x : Name) : Expr := .prim .itemsIn [.lit (.nonterminal nt), var x]

/-- "the PropertyNameList of |PropertyDefinitionList| contains any duplicate entries for *"__proto__"* and at
least two of those entries were obtained from productions of the form PropertyDefinition : PropertyName `:`
AssignmentExpression" (§13.2.5.1). Two entries from that production are duplicates. -/
def hasDuplicateProto : Alg :=
  question n%"#hasDuplicateProto" n%"sec-object-initializer-static-semantics-early-errors" [n%"list"] [
    .let_ 1 n%"count" (int 0),
    .forEach 2 n%"definition" (items n%"PropertyDefinition" n%"list") [
      .if_ 0x0201
        (.and [
          .exists_ n%"child" (.prim .children [var n%"definition"]) (.isA (var n%"child") (.node n%"PropertyName")),
          .is (.sdo n%"PropName" (var n%"definition") []) (.lit (.string u%"__proto__"))])
        [.set 0x020101 (.var n%"count") (.prim .add [var n%"count", int 1])] []],
    .if_ 3 (.compare .gt (var n%"count") (int 1)) [.return_ 0x0301 yes] [],
    .return_ 4 no]

/-- "The duplicate entries are only bound by FunctionDeclarations" (§14.2.1, §14.12.1), of the
LexicallyDeclaredNames of a |StatementList| or |CaseBlock|: nothing else declares a name that is there more than
once. -/
def duplicatesAreFunctions : Alg :=
  question n%"#duplicatesAreFunctions" n%"sec-block-static-semantics-early-errors" [n%"code"] [
    .let_ 1 n%"names" (.sdo n%"LexicallyDeclaredNames" (var n%"code") []),
    .forEach 2 n%"declaration" (.sdo n%"LexicallyScopedDeclarations" (var n%"code") []) [
      .if_ 0x0201 (.not (.isA (var n%"declaration") (.node n%"FunctionDeclaration"))) [
        .forEach 0x020101 n%"name" (.sdo n%"BoundNames" (var n%"declaration") []) [
          .if_ 0x02010101
            (.compare .gt (.prim .occurrences [var n%"names", var n%"name"]) (int 1))
            [.return_ 0x0201010101 no] []]] []],
    .return_ 3 yes]

/-- What a |ClassElement| defines: ~getter~, ~setter~ or ~other~, by the first symbol of its
|MethodDefinition|. -/
def accessorKind : Alg :=
  question n%"#accessorKind" n%"sec-class-definitions-static-semantics-early-errors" [n%"element"] [
    .forEach 1 n%"child" (.prim .children [var n%"element"]) [
      .if_ 0x0101 (.isA (var n%"child") (.node n%"MethodDefinition")) [
        .forEach 0x010101 n%"symbol" (.prim .children [var n%"child"]) [
          .if_ 0x01010101 (.pred .isInstanceOf [var n%"symbol", .lit (.terminal [0x67, 0x65, 0x74])])
            [.return_ 0x0101010101 (.lit (.enum n%"getter"))] [],
          .if_ 0x01010102 (.pred .isInstanceOf [var n%"symbol", .lit (.terminal [0x73, 0x65, 0x74])])
            [.return_ 0x0101010201 (.lit (.enum n%"setter"))] [],
          .return_ 0x01010103 (.lit (.enum n%"other"))]] []],
    .return_ 2 (.lit (.enum n%"other"))]

/-- "the PrivateBoundIdentifiers of |ClassElementList| contains any duplicate entries, unless the name is used
once for a getter and once for a setter and in no other entries, and the getter and setter are either both
static or both non-static" (§15.7.1) -/
def hasPrivateNameConflict : Alg :=
  let namesOf (x : Name) : Expr := .sdo n%"PrivateBoundIdentifiers" (var x) []
  let kindOf (x : Name) : Expr := .call accessorKind.id [var x]
  question n%"#hasPrivateNameConflict" n%"sec-class-definitions-static-semantics-early-errors" [n%"list"] [
    .let_ 1 n%"names" (namesOf n%"list"),
    .if_ 2 (.not (.pred .hasDuplicates [var n%"names"])) [.return_ 0x0201 no] [],
    .let_ 3 n%"elements" (items n%"ClassElement" n%"list"),
    .forEach 4 n%"a" (var n%"elements") [
      .forEach 0x0401 n%"name" (namesOf n%"a") [
        .if_ 0x040101 (.compare .gt (.prim .occurrences [var n%"names", var n%"name"]) (int 2))
          [.return_ 0x04010101 yes] [],
        .forEach 0x040102 n%"b" (var n%"elements") [
          .if_ 0x04010201
            (.and [.not (.pred .sameNode [var n%"a", var n%"b"]), .contains (namesOf n%"b") (var n%"name")]) [
              .if_ 0x0401020101
                (.not (.is (.sdo n%"IsStatic" (var n%"a") []) (.sdo n%"IsStatic" (var n%"b") [])))
                [.return_ 0x040102010101 yes] [],
              .if_ 0x0401020102
                (.not (.or [
                  .and [.is (kindOf n%"a") (.lit (.enum n%"getter")), .is (kindOf n%"b") (.lit (.enum n%"setter"))],
                  .and [.is (kindOf n%"a") (.lit (.enum n%"setter")), .is (kindOf n%"b") (.lit (.enum n%"getter"))]]))
                [.return_ 0x040102010201 yes] []] []]]],
    .return_ 5 no]

/-- "replacing the |FunctionDeclaration| _f_ with a |VariableStatement| that has _F_ as a |BindingIdentifier| would
not produce any Early Errors" (Annex B.3.2.1 to B.3.2.3). `var F` would be an error where something around _f_, up
to the function or script, declares _F_ lexically: a block (§14.2.1, §14.12.1), the head of a `for` statement
(§14.7.4.1, §14.7.5.1), a pattern in `catch` (§14.15.1; Annex B.3.4 allows a single name), or the top level
(§15.2.1, §16.1.1).

The block of _f_ is not in the way: whatever declares _F_ there is _f_ itself, or more than one function (§14.2.1). As the
text has it, two functions of one name would each stand in the way of the other (`functions-of-one-name-in-a-block` in
DIFFERENCES.md). -/
def areReplaceable : Alg :=
  let is (nt : Name) : Cond := .pred .isInstanceOf [var n%"n", .lit (.nonterminal nt)]
  let childIs (nt : Name) : Cond := .pred .isInstanceOf [var n%"child", .lit (.nonterminal nt)]
  let names (x : Name) : Expr := .sdo n%"BoundNames" (var x) []
  let symbols := [n%"Block", n%"CaseBlock", n%"ForStatement", n%"ForInOfStatement", n%"Catch", n%"FunctionBody",
    n%"ScriptBody"]
  question n%"#areReplaceable" n%"sec-block-level-function-declarations-web-legacy-compatibility-semantics"
    [n%"f", n%"F"] [
    .let_ 1 n%"n" (var n%"f"),
    .repeat_ 2 [
      .set 0x0201 (.var n%"n") (.prim .closest [.list (symbols.map fun nt => .lit (.nonterminal nt)), var n%"n"]),
      .if_ 0x0202 (.or [is n%"ForStatement", is n%"ForInOfStatement", is n%"Catch"])
        [.forEach 0x020201 n%"child" (.prim .children [var n%"n"]) [
          .if_ 0x02020101
            (.and [
              .or [childIs n%"LexicalDeclaration", childIs n%"ForDeclaration",
                .and [childIs n%"CatchParameter",
                  .not (.exists_ n%"part" (.prim .children [var n%"child"])
                    (.pred .isInstanceOf [var n%"part", .lit (.nonterminal n%"BindingIdentifier")]))]],
              .contains (names n%"child") (var n%"F")])
            [.return_ 0x0202010101 no] []]]
        [.if_ 0x020202
            (.and [
              .contains (.sdo n%"LexicallyDeclaredNames" (var n%"n") []) (var n%"F"),
              .not (.contains (.sdo n%"LexicallyScopedDeclarations" (var n%"n") []) (var n%"f"))])
            [.return_ 0x02020201 no] [],
          .if_ 0x020203 (.or [is n%"FunctionBody", is n%"ScriptBody"]) [.return_ 0x02020301 yes] []]]]

/-- “the time value (UTC) identifying the current time” (§21.4.2.1): the environment answers with a choice of the run, since
no profile fixes it (spec 012 FR8, spec 014 FR3). -/
def currentTime : Alg := { id := n%"#currentTime", clause := n%"sec-date.now", params := [], body := .hostDefined }

/-- The current time as nanoseconds since the epoch, for HostSystemUTCEpochNanoseconds (Temporal,
`sec-hostsystemutcepochnanoseconds`): likewise. -/
def currentTimeInNanoseconds : Alg :=
  { id := n%"#currentTimeInNanoseconds", clause := n%"sec-hostsystemutcepochnanoseconds", params := [], body := .hostDefined }

/-- “a Number value with positive sign, greater than or equal to *+0*𝔽 but strictly less than *1*𝔽, chosen randomly or
pseudo randomly” (§21.3.2.28): likewise. -/
def random : Alg := { id := n%"#random", clause := n%"sec-math.random", params := [], body := .hostDefined }

/-- What a read-modify-write event writes, when the running agent has added it to its [[EventList]]: what its [[ModifyOp]] makes of
the bytes that it read and its [[Payload]], as ComposeWriteEventBytes says (§29.5.4). -/
def modify : Alg :=
  let event (f : Name) : Expr := .field (var n%"event") f
  { id := n%"#modify", clause := n%"sec-composewriteeventbytes", params := [{ name := n%"event" }]
    body := .steps [
      .let_ 1 n%"bytes" (.prim .bytesAt [event n%"Block", event n%"ByteIndex", event n%"ElementSize"]),
      .let_ 2 n%"bytesModified" (.apply (event n%"ModifyOp") [var n%"bytes", event n%"Payload"]),
      .act 3 .storeBytes [var n%"bytesModified", event n%"Block", event n%"ByteIndex"],
      .return_ 4 (.lit (.enum n%"unused"))] }

/-! What the steps of §25.4.3 say about the agents of a cluster, which only the environment knows (spec 013 FR6). -/

/-- An algorithm that the environment answers. -/
def byEnvironment (id : Name) (clause : ClauseId) (params : List Name) : Alg :=
  { id, clause, params := params.map fun x => { name := x }, body := .hostDefined }

def waiterList : Alg := byEnvironment n%"#waiterList" n%"sec-getwaiterlist" [n%"block", n%"i"]
def enterCriticalSection : Alg := byEnvironment n%"#enterCriticalSection" n%"sec-entercriticalsection" [n%"WL"]
def leaveCriticalSection : Alg := byEnvironment n%"#leaveCriticalSection" n%"sec-leavecriticalsection" [n%"WL"]
/-- Without an argument, it is about any WaiterList Record. -/
def isInCriticalSection : Alg := byEnvironment n%"#isInCriticalSection" n%"sec-entercriticalsection" [n%"WL"]
def suspendAgent : Alg := byEnvironment n%"#suspendAgent" n%"sec-suspendthisagent" [n%"time"]
def wakeAgent : Alg := byEnvironment n%"#wakeAgent" n%"sec-notifywaiter" [n%"signifier"]
def additionalTimeout : Alg := byEnvironment n%"#additionalTimeout" n%"sec-dowait" []

/-! ## Garbage collection (spec 013 FR5)

“At any time, if a set of objects and/or symbols _S_ is not live, an ECMAScript implementation may perform the following steps
atomically” (§9.9.3). A program can see it only when a WeakRef is asked for its target, or when a callback of a FinalizationRegistry
runs. So it is enough to ask the environment at those times: lowering puts a call of `#collectGarbage` in front of the steps of
WeakRefDeref, and an environment calls it between two jobs, or when a program asks for a collection. -/

/-- What the environment refers to itself, as a List, or ~empty~ when it collects nothing now. _isRequested_ says whether the program
asked for a collection. -/
def hostReferences : Alg := byEnvironment n%"#hostReferences" n%"sec-weakref-execution" [n%"isRequested"]
/-- The environment chooses which of these objects and symbols are taken. -/
def garbageToTake : Alg := byEnvironment n%"#garbageToTake" n%"sec-weakref-execution" [n%"garbage"]

/-- A program registers an object or a symbol with a FinalizationRegistry, so from now on a callback can run without another call of
the program. An environment that asks for garbage between two jobs has to know that; lowering puts a call in front of the steps of
FinalizationRegistry.prototype.register, before they check their arguments. -/
def registersForCleanup : Alg := byEnvironment n%"#registersForCleanup" n%"sec-finalization-registry.prototype.register" []

/-- “Optionally, perform HostEnqueueFinalizationRegistryCleanupJob(_fg_)”: once for every one that lost a target. -/
def collectGarbage : Alg :=
  { id := n%"#collectGarbage", clause := n%"sec-weakref-execution", params := [{ name := n%"isRequested" }]
    body := .steps [
      .let_ 1 n%"held" (.call hostReferences.id [var n%"isRequested"]),
      .if_ 2 (.is (var n%"held") (.lit (.enum n%"empty"))) [.return_ 0x0201 (.lit (.enum n%"unused"))] [],
      .let_ 3 n%"garbage" (.prim .garbage [var n%"held"]),
      .let_ 4 n%"chosen" (.call garbageToTake.id [var n%"garbage"]),
      .let_ 5 n%"registries" (.list []),
      .act 6 .takeGarbage [var n%"chosen", var n%"held", var n%"registries"],
      .forEach 7 n%"fg" (var n%"registries") [
        .perform 0x0701 (.call n%"HostEnqueueFinalizationRegistryCleanupJob" [var n%"fg"])],
      .return_ 8 (.lit (.enum n%"unused"))] }

/-- All of them. They become part of every program. -/
def algorithms : List Alg :=
  [hasDuplicateProto, duplicatesAreFunctions, accessorKind, hasPrivateNameConflict, areReplaceable, currentTime,
    currentTimeInNanoseconds, random, modify, waiterList, enterCriticalSection, leaveCriticalSection, isInCriticalSection, suspendAgent,
    wakeAgent, additionalTimeout, hostReferences, garbageToTake, registersForCleanup, collectGarbage]

end Ecma.Lower.Prose
