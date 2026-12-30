import Ecma.Lower.Collect
import Ecma.Lower.Prose
import Ecma.Machine.Reads

/-!
# Lowering an algorithm

The steps of an algorithm as the machine's code (spec 011 FR4). What the text leaves implicit becomes
explicit here:

* **Evaluation order.** "When complex expressions appear in algorithm steps, these are to be understood as
  being evaluated in a left-to-right, inside-to-outside order" (§5.2). A nested call goes first, into a
  temporary local; what is on its left and could change meanwhile is put in a temporary before it.
* **`?` and `!`** (§5.2.4.3) become the instructions `returnIfAbrupt` and `mustBeNormal`.
* **"Throw a *TypeError* exception"** means "Return ThrowCompletion(a newly created *TypeError* object)"
  (§5.2.4.2).
* **The implicit NormalCompletion** (§5.2.4.4): in an algorithm "declared to return a Completion Record, and
  within all built-in functions, the returned value is first passed to NormalCompletion", unless the step
  returns "the result of applying Completion, NormalCompletion, ThrowCompletion, or ReturnCompletion" or "the
  result of constructing a Completion Record". A few steps return an alias that holds a Completion Record
  ("Return _R_.", §14.12.4), which the clause calls an editorial error; what they mean is that record.
* **"such that"**: a search through a List is a loop, and the element it finds has its alias afterwards.

Jumps are relative, so the code of a step does not depend on where it stands.
-/

namespace Ecma.Lower

open Notation Machine

/-- What the lowering of an algorithm knows. -/
structure Ctx where
  /-- The productions of the program's grammars. -/
  grammar : NameMap Production
  /-- The algorithm, for the ids of the closures in it. -/
  owner : AlgId
  /-- What its locals hold; the temporaries come after them. -/
  locals : List Local
  /-- How many locals there are. -/
  size : Nat
  /-- The parameters of the algorithm. -/
  params : List Name
  /-- Whether a returned value is passed to NormalCompletion. -/
  wrap : Bool
  /-- Whether it has a *this* value and NewTarget: a built-in function, or steps inside one. -/
  hasThis : Bool
  /-- Whether a Number beside a mathematical value counts by its value (`Notation.Alg.quantities`). -/
  quantities : Bool := false
  /-- The local with the element _x_, in the condition of "contains an element _x_ such that". -/
  element : Option Nat := none

/-- What the lowering of an algorithm collects. -/
structure St where
  /-- How many temporaries are in use. -/
  used : Nat := 0
  /-- The most that were in use at once. -/
  most : Nat := 0
  /-- The algorithms of the closures met so far, the last first. -/
  closures : List Proc := []

/-- A piece of lowering: its result, and what is collected after it. -/
abbrev L (α : Type) := St → α × St

/-- The local that holds `x`: its position, or one that no algorithm has when nothing declares `x` (reading
it stops the machine). -/
def Ctx.slot (c : Ctx) (x : Local) : Nat :=
  match position? x c.locals 0 with
  | some i => i
  | none => 1000000

/-- A new temporary local. -/
def temp (c : Ctx) : L Nat := fun s =>
  (c.size + s.used, { s with used := s.used + 1, most := Nat.max s.most (s.used + 1) })

/-- Whether the value of an expression cannot change while a call runs: a call changes no local of its
caller. -/
def stable : Exp → Bool
  | .var _ | .lit _ => true
  | _ => false

/-! ## Pieces of code -/

/-- Code before an expression or a condition, and the expression or condition without its calls. -/
structure Piece (α : Type) where
  code : List Instr
  result : α

/-- Code that evaluates the results of the pieces in order, when a later piece has code: an earlier result
that a call could change is put in a temporary. -/
def sequence (c : Ctx) : List (Piece Exp) → L (Piece (List Exp))
  | [], s => (⟨[], []⟩, s)
  | p :: ps, s =>
    match sequence c ps s with
    | (⟨[], es⟩, s) => (⟨p.code, p.result :: es⟩, s)
    | (⟨code, es⟩, s) => match stable p.result with
      | true => (⟨p.code ++ code, p.result :: es⟩, s)
      | false => match temp c s with
        | (t, s) => (⟨p.code ++ .eval t p.result :: code, .var t :: es⟩, s)

/-- `sequence`, and what is made of the results. -/
def combine {β : Type} (c : Ctx) (f : List Exp → β) (ps : List (Piece Exp)) : L (Piece β) := fun s =>
  match sequence c ps s with
  | (⟨code, es⟩, s) => (⟨code, f es⟩, s)

/-- What a function of two expressions makes of a list of them. Lowering gives it two. -/
def ofTwo {β : Type} (f : Exp → Exp → β) (dflt : β) : List Exp → β
  | [a, b] => f a b
  | _ => dflt

/-- The same code with its result in the local `x`: the instruction that puts it in the temporary `t` can put
it there. -/
def retarget (x t : Nat) : List Instr → List Instr
  | [] => [.eval x (.var t)]
  | i :: [] => match i with
    | .call d f args => match Nat.beq d t with
      | true => [.call x f args]
      | false => [i, .eval x (.var t)]
    | .returnIfAbrupt d e => match Nat.beq d t with
      | true => [.returnIfAbrupt x e]
      | false => [i, .eval x (.var t)]
    | .mustBeNormal d e => match Nat.beq d t with
      | true => [.mustBeNormal x e]
      | false => [i, .eval x (.var t)]
    | _ => [i, .eval x (.var t)]
  | i :: is => i :: retarget x t is

/-- Whether an instruction only goes on to the next one. -/
def isStraight : Instr → Bool
  | .branch .. | .jump _ | .loop _ | .next .. | .nextSuch .. | .first .. => false
  | _ => true

/-- Code that puts the value of a piece in the local `x`. In code with branches, more than one instruction can put the value in
its temporary, so that one stays. -/
def putInto (c : Ctx) (x : Nat) (p : Piece Exp) : List Instr :=
  match p.result with
  | .var t => match Nat.ble c.size t && p.code.all isStraight with
    | true => retarget x t p.code
    | false => p.code ++ [.eval x (.var t)]
  | e => p.code ++ [.eval x e]

/-- `yes` when a condition holds, and otherwise `no`. -/
def choose (t : Test) (yes no : List Instr) : List Instr :=
  match no with
  | [] => .branch t yes.length :: yes
  | no => .branch t (yes.length + 1) :: yes ++ .jump no.length :: no

/-- `body` for each element of the local `rest`, in the local `x`. Code in `body` that skips past its end
leaves the loop only if it skips one more. -/
def eachOf (x rest : Nat) (body : List Instr) : List Instr :=
  .next x rest (body.length + 1) :: body ++ [.loop (body.length + 1)]

/-- The elements that a loop goes over. "each child node of" a Parse Node is a List that nothing but the loop sees
(`Ecma.Machine.childNodes_are_children`). -/
def elementsOf : Exp → Exp
  | .prim .children args => .childNodes args
  | xs => .elements xs

/-- The truth value in a local. -/
def isTrue (t : Nat) : Test := .is (.var t) (.lit (.bool true))

/-- Puts a truth value in a local. -/
def setBool (t : Nat) (b : Bool) : Instr := .eval t (.lit (.bool b))

/-! ## Connectives -/

/-- Code that goes through conditions in order and stops at the first that is `stop`: `t` is then `stop`, and
otherwise the opposite. -/
def decideBool (t : Nat) (stop : Bool) : List (Piece Test) → List Instr
  | [] => [setBool t !stop]
  | p :: ps => p.code ++ match stop with
    | true => choose p.result [setBool t true] (decideBool t stop ps)
    | false => choose p.result (decideBool t stop ps) [setBool t false]

/-- Whether a condition after the first has code. Whether that code runs depends on the conditions before
it. -/
def needsBranches : List (Piece Test) → Bool
  | [] => false
  | _ :: ps => ps.any fun p => !p.code.isEmpty

/-- The operations with whose Lists the early errors compare another one. They say something of a Parse Node and do nothing else (§8.2.4, §8.2.6), so
"the VarDeclaredNames of |StatementList|" is a List with the same elements each time. -/
def namesOf (op : Name) : Bool := Nat.beq op n%"VarDeclaredNames" || Nat.beq op n%"LexicallyDeclaredNames"

/-- Whether an instruction of a condition is something else than a call of one of these operations, or speaks of the element in the local `x`. -/
def isAbout (x : Nat) : Instr → Bool
  | .call _ (.sdo op) args => !namesOf op || Exp.anyReads x args
  | _ => true

/-- Whether each part of a condition calls something, and nothing that is about the element of the search that they are in. Then all calls can come
first, and they are made once (`searchOnce`): "does not also occur in either the VarDeclaredNames of |ModuleItemList|, or the LexicallyDeclaredNames of
|ModuleItemList|" (§16.2.1.1) speaks of two Lists, whichever of them decides. A part that calls nothing can guard a call: in "|A| is present and the
VarDeclaredNames of |A| contains _x_" nothing may be asked of an |A| that isn't there. -/
def saysTheSame (c : Ctx) (ps : List (Piece Test)) : Bool :=
  match c.element with
  | some x => ps.all fun p => !p.code.isEmpty && !p.code.any (isAbout x)
  | none => false

/-- `and` (or `or`) of conditions: a later part is only evaluated when the earlier ones do not decide. The
text relies on it: "If _x_ is an Object and _x_.[[F]] is …". -/
def connect (c : Ctx) (isAnd : Bool) (ps : List (Piece Test)) : L (Piece Test) := fun s =>
  match needsBranches ps && !saysTheSame c ps with
  | false =>
    let tests := ps.map (·.result)
    (⟨ps.flatMap (·.code), match isAnd with | true => .and tests | false => .or tests⟩, s)
  | true => match temp c s with
    | (t, s) => (⟨decideBool t (!isAnd) ps, isTrue t⟩, s)

/-! ## Searches

`x` is the alias of the element, `xs` the List and `cond` the condition on it. The alias has the element that
was found when the search is over. A search is one instruction when the condition has no calls, and a loop otherwise. -/

/-- "`xs` contains an element `x` such that `cond`", when the condition calls something, but says the same to every call whatever the element is: "any
element of the LexicallyDeclaredNames of |StatementList| also occurs in the VarDeclaredNames of |StatementList|" (§14.2.1) speaks of two Lists, and
not of another one for each element of the first. So the calls are made once, when there is an element, and then the search is one instruction. This
gives the answer that the loop gives (`Ecma.Lower.once_is_each`). -/
def searchOnce (x rest t : Nat) (xs : Exp) (cond : Piece Test) : List Instr :=
  .eval rest (elementsOf xs) :: .next x rest (cond.code.length + 2) :: cond.code ++ [.search .any t x xs cond.result, .jump 1, setBool t false]

/-- The same, element by element. -/
def searchEach (x rest t : Nat) (xs : Exp) (cond : Piece Test) : List Instr :=
  .eval rest (elementsOf xs) :: eachOf x rest (cond.code ++ choose cond.result [setBool t true, .jump 2] []) ++ [setBool t false]

/-- "`xs` contains an element `x` such that `cond`": `t` says whether. -/
def searchAny (x rest t : Nat) (xs : Piece Exp) (cond : Piece Test) : List Instr :=
  match cond.code with
  | [] => xs.code ++ [.search .any t x xs.result cond.result]
  | code => match code.any (isAbout x) || !stable xs.result with
    | false => xs.code ++ searchOnce x rest t xs.result cond
    | true => xs.code ++ searchEach x rest t xs.result cond

/-- "every element `x` of `xs` is such that `cond`": `t` says whether. -/
def searchAll (x rest t : Nat) (xs : Piece Exp) (cond : Piece Test) : List Instr :=
  match cond.code with
  | [] => xs.code ++ [.search .all t x xs.result cond.result]
  | code =>
    let failed := code ++ choose cond.result [] [setBool t false, .jump 2]
    xs.code ++ .eval rest (elementsOf xs.result) :: eachOf x rest failed ++ [setBool t true]

/-- "Exactly one element `x` of `xs` is such that `cond`": `t` says whether, and `keep` holds the element
until the end. -/
def searchOne (x rest t keep : Nat) (xs : Piece Exp) (cond : Piece Test) : List Instr :=
  match cond.code with
  | [] => xs.code ++ [.search .one t x xs.result cond.result]
  | code =>
    let found := choose (isTrue t) [setBool t false, .jump 6] [setBool t true, .eval keep (.var x)]
    let body := code ++ choose cond.result found []
    xs.code ++ .eval rest (elementsOf xs.result) :: setBool t false :: eachOf x rest body ++
      choose (isTrue t) [.eval x (.var keep)] []

/-- "the element `x` of `xs` such that `cond`", in the local `t`. The text says there is one. -/
def searchThe (x rest t : Nat) (xs : Piece Exp) (cond : Piece Test) : List Instr :=
  match cond.code with
  | [] => xs.code ++ [.search .the t x xs.result cond.result]
  | code =>
    let found := code ++ choose cond.result [.eval t (.var x), .jump 2] []
    xs.code ++ .eval rest (elementsOf xs.result) :: eachOf x rest found ++ [.assert (.or [])]

/-! ## Calls and Completion Records -/

/-- A call, with its result in a temporary. -/
def callInto (c : Ctx) (f : Callee) (args : List (Piece Exp)) : L (Piece Exp) := fun s =>
  match sequence c args s with
  | (⟨code, es⟩, s) => match temp c s with
    | (t, s) => (⟨code ++ [.call t f es], .var t⟩, s)

/-- `?` or `!` on a value: the instruction puts what is inside the Completion Record where the record was,
when that is a temporary. -/
def unwrapInto (c : Ctx) (i : Nat → Exp → Instr) (p : Piece Exp) : L (Piece Exp) := fun s =>
  match p.result with
  | .var t => match Nat.ble c.size t with
    | true => (⟨p.code ++ [i t p.result], .var t⟩, s)
    | false => match temp c s with
      | (t, s) => (⟨p.code ++ [i t p.result], .var t⟩, s)
  | _ => match temp c s with
    | (t, s) => (⟨p.code ++ [i t p.result], .var t⟩, s)

/-- `Completion Record { [[Type]]: type, [[Value]]: e, [[Target]]: ~empty~ }` (§6.2.4). -/
def completionOf (type : Name) (e : Exp) : Exp :=
  .record n%"Completion Record" [n%"Type", n%"Value", n%"Target"]
    [.lit (.enum type), e, .lit (.enum n%"empty")]

/-- Whether an expression is "clearly marked as a Completion Record" in the step that returns it: "the result
of applying Completion, NormalCompletion, ThrowCompletion, or ReturnCompletion", or "the result of
constructing a Completion Record" (§5.2.4.4). -/
def isMarked : Expr → Bool
  | .call f _ => Nat.beq f n%"Completion" || Nat.beq f n%"NormalCompletion" ||
      Nat.beq f n%"ThrowCompletion" || Nat.beq f n%"ReturnCompletion"
  | .record schema _ _ => Nat.beq schema n%"Completion Record"
  | _ => false

/-! ## Primitives that are more than an expression -/

/-- A newly created *SyntaxError* object. -/
def newSyntaxError : Exp := .prim .newError [.lit (.enum n%"SyntaxError")]

/-- "Attempt to parse _sourceText_ using _goalSymbol_ as the goal symbol, and analyse the parse result for any
early error conditions" (§11.1.6): the Parse Node, or a List of *SyntaxError* objects. The early error rules
are closures that say whether their node has an error; each error is one object. -/
def parseCode (text goal : Exp) (t rest rule answer errors : Nat) : List Instr :=
  .eval t (.parse text goal) ::
  choose (.is (.var t) (.lit (.enum n%"syntax-error")))
    [.eval t (.list [newSyntaxError])]
    (.eval rest (.earlyErrors (.var t)) :: .eval errors (.list []) ::
      eachOf rule rest
        (.call answer .value [.var rule] ::
          choose (isTrue answer) [.act .append [newSyntaxError, .var errors]] []) ++
      choose (.pred .isEmpty [.var errors]) [] [.eval t (.var errors)])

/-- Date.parse for a String (§21.4.3.2), into the temporary `t`: *NaN* for one that is no date; and otherwise the time it
describes, which UTC (§21.4.1.26) takes when it is a local time, in the range of time values. -/
def parseDateCode (string : Exp) (t : Nat) : List Instr :=
  .eval t (.prim .parseDate [string]) ::
  choose (.isA (.var t) .number) []
    (choose (.is (.field (.var t) n%"IsLocal") (.lit (.bool true)))
        [.call t (.alg n%"UTC") [.field (.var t) n%"Time"]]
        [.eval t (.field (.var t) n%"Time")] ++
      [.call t (.alg n%"TimeClip") [.var t]])

/-- The alternative of a nonterminal whose right-hand side is empty. -/
def emptyAlternative? (G : NameMap Production) (nt : Name) : Option Name :=
  match G.find? nt with
  | some p => match p.alternatives.find? (·.symbols.isEmpty) with
    | some a => some a.id
    | none => none
  | none => none

/-- "all characters corresponding to a code point on the right-hand side of" the alternatives of a production (§22.2.2.9),
as CharSets: the code points that are written, and what a phrase stands for. -/
def charactersOf (alts : List Alternative) : Option (List Exp) :=
  match alts with
  | [] => some []
  | a :: alts => match a.symbols, charactersOf alts with
    | [.terminal [c]], some es => some (.prim .charSet [.list [.lit (.codePoint c)]] :: es)
    -- <USP> is "any code point in general category “Space_Separator”" (§12.2).
    | [.descriptive .spaceSeparator], some es => some (.prim .charactersWithProperty
        [.lit (.text (Name.bytes n%"General_Category")), .lit (.text (Name.bytes n%"Space_Separator"))] :: es)
    | _, _ => none

/-- `f` on two values, in a temporary: the instruction puts it there. -/
def instrInto (c : Ctx) (f : Nat → List Exp → Instr) (ps : List (Piece Exp)) : L (Piece Exp) := fun s =>
  match sequence c ps s with
  | (⟨code, es⟩, s) => match temp c s with
    | (t, s) => (⟨code ++ [f t es], .var t⟩, s)

/-- Code that makes the List of the arguments a built-in function was passed, in the temporary `t`: what was passed for
each parameter, where something was, and then the elements of the rest parameter, the only one without a local for what was
passed. `none` without a rest parameter: arguments beyond the parameters are not kept. -/
def gatherArguments (c : Ctx) (t : Nat) (params : List Name) : Option (List Instr) :=
  match params.any fun x => (position? (.passed x) c.locals 0).isNone with
  | false => none
  | true => some (.eval t (.list []) :: params.flatMap fun x => match position? (.passed x) c.locals 0 with
    | some i => [.branch (.isPresent (.var i)) 1, .act .append [.var i, .var t]]
    | none => [.act .appendAll [.var (c.slot (.alias x)), .var t]])

/-- A new block of a size, or a *RangeError* where it cannot be created. -/
def blockOrThrow (c : Ctx) (new : Prim) (possible : Pred) (size : List (Piece Exp)) : L (Piece Exp) := fun s =>
  match sequence c size s with
  | (⟨code, es⟩, s) => (⟨code ++ [.branch (.not (.pred possible es)) 1,
      .ret (completionOf n%"throw" (.prim .newError [.lit (.enum n%"RangeError")]))], .prim new es⟩, s)

/-- What an algorithm that reads a Shared Data Block calls the block and the index of the byte that it reads. "a List of length
_elementSize_ whose elements are nondeterministically chosen byte values" (§25.1.3.15) has those that are there: the last ones
that were written, in the order of the steps of the run. -/
def readFrom (owner : AlgId) : Option (Name × Name) :=
  [(n%"GetRawBytesFromSharedBlock", n%"block", n%"byteIndex"), (n%"GetModifySetValueInBuffer", n%"block", n%"byteIndex"),
    (n%"AtomicCompareExchangeInSharedBlock", n%"block", n%"byteIndexInBuffer"),
    (n%"CopyDataBlockBytes", n%"fromBlock", n%"fromIndex")].lookup owner

/-- Says of the running agent whether it is in the middle of an event: it has read a block, and the event that did it has not
taken effect yet. An event is one thing for the other agents of a cluster, so none of them takes a step then. -/
def setInEvent (b : Bool) : Instr := .setField (.prim .agentRecord []) n%"IsInEvent" (.lit (.bool b))

/-- The List that a step appends to, where it is one of the running agent's Agent Events Record. The first events of a block set its
bytes to 0, which they are when it is new, and are before all others (§6.2.9.2, §29.6.6): nothing has to be done for them. -/
def eventsListOf (owner : AlgId) (a : Action) (args : List Expr) : Option Action :=
  match a, args with
  | .append, [_, .field _ f] =>
    match Nat.beq f n%"EventList" && !Nat.beq owner n%"CreateSharedByteDataBlock", Nat.beq f n%"AgentSynchronizesWith" with
    | true, _ => some .addEvent
    | _, true => some .addSynchronization
    | _, _ => none
  | _, _ => none

/-- Whether the closures of an algorithm give a value and no Completion Record, by what the text says that they are: "a read-modify-write
modification function … takes two Lists of byte values as arguments and returns a List of byte values" (§25.1.1); and IteratorZip takes "an
Abstract Closure that takes a List of ECMAScript language values and returns an ECMAScript language value" (§27.1.3.4.1 of the draft after ES2026),
which `Iterator.zip` and `Iterator.zipKeyed` make. -/
def givesValues (owner : AlgId) : Bool :=
  [n%"%Atomics.add%", n%"%Atomics.and%", n%"%Atomics.exchange%", n%"%Atomics.or%", n%"%Atomics.sub%", n%"%Atomics.xor%", n%"%Iterator.zip%",
    n%"%Iterator.zipKeyed%"].any (Nat.beq owner)

/-- MakeDay without what an implementation finds out of range. -/
def everyDay : AlgId := n%"#MakeDay"

/-- The operation that a call in `owner` names. In MakeDay "some argument is out of range" where an implementation says so
(§21.4.1.28), and GetUTCEpochNanoseconds asserts that MakeDay finds the day (§21.4.1.18), so that one has a MakeDay that finds
every day there is. -/
def calleeOf (owner f : AlgId) : AlgId :=
  match Nat.beq f n%"MakeDay", Nat.beq owner n%"GetUTCEpochNanoseconds" with
  | true, true => everyDay
  | _, _ => f

/-- The operations of §7.2 that compare two values and do nothing else. A call of one is part of an expression, so a condition about the
elements of a List can have it and still be asked in one step. -/
def sameness? (f : AlgId) : Option Sameness :=
  find? f [(n%"SameType", .type), (n%"SameValue", .value), (n%"SameValueZero", .valueZero), (n%"IsStrictlyEqual", .strict)]

/-! In a text that has Numbers and mathematical values together, what looks for a value among others, in a List or a table, gets one argument more and
compares by value. -/

def searchesPrim : Prim → Bool
  | .indexOf | .occurrences | .tableValue => true
  | _ => false

def searchesPred : Pred → Bool
  | .hasDuplicates | .isInTable => true
  | _ => false

def searchesAction : Action → Bool
  | .remove | .replace => true
  | _ => false

def byValue : List Exp := [.lit (.enum n%"by value")]

/-- The meaning of a primitive whose arguments are lowered. Most are part of an expression. -/
def lowerPrim (c : Ctx) (p : Prim) (ps : List (Piece Exp)) : L (Piece Exp) := fun s =>
  match p with
  -- "the Completion Record that is the result of evaluating _F_" (§10.3.3)
  | .evaluateBuiltin => match callInto c .builtin ps s with
    | (q, s) => (⟨q.code, .asCompletion q.result⟩, s)
  | .parse => match sequence c ps s with
    | (⟨code, [text, goal]⟩, s) => match temp c s with
      | (t, s) => match temp c s with
        | (rest, s) => match temp c s with
          | (rule, s) => match temp c s with
            | (answer, s) => match temp c s with
              | (errors, s) =>
                (⟨code ++ parseCode text goal t rest rule answer errors, .var t⟩, s)
    | (⟨code, _⟩, s) => (⟨code ++ [.unsupported n%"parse"], .lit .undefined⟩, s)
  -- A String object is an exotic object, which the standard has an operation for (§10.4.3.4).
  | .newWrapper => match ps with
    | [⟨_, .lit (.enum n%"String")⟩, _, value] =>
      callInto c (.alg n%"StringCreate") [value, ⟨[], .lit (.intrinsic n%"String.prototype")⟩] s
    | ps => combine c (.prim .newWrapper) ps s
  -- "x × 2ℤ ^ y" (§6.1.6.2.9): no BigInt for the power.
  | .mul => match ps with
    | [x, ⟨[], .prim .pow [.lit (.bigint (.ofNat 2)), y]⟩] => combine c (.prim .shiftLeftBigInt) [x, ⟨[], y⟩] s
    | ps => combine c (.prim .mul) ps s
  -- What an implementation chooses can depend on all that the algorithm was given.
  | .implementationChoice =>
    combine c (fun es => .prim .implementationChoice (es ++ c.params.map fun x => .var (c.slot (.alias x))))
      ps s
  -- What MakeDay was given, where the implementation can find it out of range.
  | .monthStart => match Nat.beq c.owner n%"MakeDay" with
    | true => combine c (fun es => .prim .monthStart (es ++ c.params.map fun x => .var (c.slot (.alias x)))) ps s
    | false => combine c (.prim .monthStart) ps s
  -- "the String value that is made from _n_ copies of _S_ appended together" (§22.1.3.18): no List of the copies.
  | .join => match ps with
    | [⟨[], .prim .replicate [.var S, n]⟩, ⟨[], .lit (.string ⟨0, 0, _⟩)⟩] =>
      (⟨[], .prim .cycle [.var S, .prim .mul [n, .prim .stringLength [.var S]]]⟩, s)
    | ps => combine c (.prim .join) ps s
  -- What fills a String becomes a part of one with _maxLength_ code units (§22.1.3.17.2). An implementation knows that first.
  | .cycle => match Nat.beq c.owner n%"StringPad" with
    | true => combine c (fun es => .prim .cycle (es ++ [.var (c.slot (.alias n%"maxLength"))])) ps s
    | false => combine c (.prim .cycle) ps s
  -- An implementation approximates with the Numbers that the function converted its arguments to.
  | .approximate =>
    let given := match position? (.alias n%"coerced") c.locals 0 with
      | some k => [k]
      | none => [n%"n", n%"ny", n%"nx"].filterMap fun x => position? (.alias x) c.locals 0
    combine c (fun es => .prim .approximate (es ++ .lit (.enum c.owner) :: given.map .var)) ps s
  -- With the parameters that ECMA-402 gives a meaning to.
  | .localeCompare => combine c (fun es => .prim .localeCompare
      (es ++ [n%"reserved1", n%"reserved2"].map fun x => .var (c.slot (.alias x)))) ps s
  -- What the environment answers.
  | .currentTime => callInto c (.alg Prose.currentTime.id) [] s
  | .currentTimeInNanoseconds => callInto c (.alg Prose.currentTimeInNanoseconds.id) [] s
  | .random => callInto c (.alg Prose.random.id) [] s
  | .waiterList => callInto c (.alg Prose.waiterList.id) ps s
  | .additionalTimeout => callInto c (.alg Prose.additionalTimeout.id) [] s
  | .parseDate => match sequence c ps s with
    | (⟨code, [string]⟩, s) => match temp c s with
      | (t, s) => (⟨code ++ parseDateCode string t, .var t⟩, s)
    | (⟨code, _⟩, s) => (⟨code ++ [.unsupported n%"parseDate"], .lit .undefined⟩, s)
  -- In a syntax-directed operation that is the operation's own Parse Node.
  | .evaluatedNode => match position? .node c.locals 0 with
    | some i => (⟨[], .var i⟩, s)
    | none => (⟨[], .prim .evaluatedNode []⟩, s)
  -- "The goal symbol of the syntactic grammar" is that of the text the operation's Parse Node is part of.
  | .goalSymbol => (⟨[], .prim .goalSymbol [.var (c.slot .node)]⟩, s)
  | .emptyNode => match ps with
    | [⟨_, .lit (.nonterminal nt)⟩] => match emptyAlternative? c.grammar nt with
      | some alt => (⟨[], .prim .emptyNode [.lit (.enum alt)]⟩, s)
      | none => (⟨[.unsupported nt], .lit .undefined⟩, s)
    | _ => (⟨[.unsupported n%"emptyNode"], .lit .undefined⟩, s)
  | .charactersOf => match ps with
    | [⟨_, .lit (.nonterminal nt)⟩] => match (c.grammar.find? nt).bind fun p => charactersOf p.alternatives with
      | some es => (⟨[], es.foldr (fun e f => .prim .charSetUnion [e, f]) (.prim .charSet [.list []])⟩, s)
      | none => (⟨[.unsupported nt], .lit .undefined⟩, s)
    | _ => (⟨[.unsupported n%"charactersOf"], .lit .undefined⟩, s)
  -- "a List containing one or more *SyntaxError* objects" (§22.2.3.4)
  | .syntaxErrors => (⟨[], .list [newSyntaxError]⟩, s)
  -- With no parameters, all arguments are the rest.
  | .passedArguments => match c.params with
    | [] => (⟨[], .var (c.slot .arguments)⟩, s)
    | params => match temp c s with
      | (t, s) => match gatherArguments c t params with
        | some code => (⟨code, .var t⟩, s)
        | none => (⟨[.unsupported n%"passedArguments"], .lit .undefined⟩, s)
  | .anyBytes => match readFrom c.owner with
    | some (block, index) => match combine c
        (fun es => .prim .bytesAt (.var (c.slot (.alias block)) :: .var (c.slot (.alias index)) :: es)) ps s with
      | (q, s) => (⟨q.code ++ [setInEvent true], q.result⟩, s)
    | none => (⟨[.unsupported n%"anyBytes"], .lit .undefined⟩, s)
  | .anyByte => match readFrom c.owner with
    | some (block, index) =>
      (⟨[setInEvent true], .index (.var (c.slot (.alias block))) (.var (c.slot (.alias index)))⟩, s)
    | none => (⟨[.unsupported n%"anyByte"], .lit .undefined⟩, s)
  -- "If it is impossible to create such a Data Block, throw a *RangeError* exception" (§6.2.9.1)
  | .newDataBlock => blockOrThrow c .newDataBlock .canCreateDataBlock ps s
  | .newSharedDataBlock => blockOrThrow c .newSharedDataBlock .canCreateSharedDataBlock ps s
  | .resume => instrInto c (fun t es => match es with
    | [context, value] => .resume t context value
    | _ => .unsupported n%"resume") ps s
  | .resumeCaller => instrInto c (fun t es => match es with
    | [caller, value, context] => .suspend t caller value context
    | _ => .unsupported n%"resumeCaller") ps s
  | p => combine c (.prim p) ps s

/-- A question that an algorithm answers with *true* or *false*. -/
def ask (c : Ctx) (question : Alg) (ps : List (Piece Exp)) : L (Piece Test) := fun s =>
  match callInto c (.alg question.id) ps s with
  | (p, s) => (⟨p.code, .is p.result (.lit (.bool true))⟩, s)

/-- Whether an expression is a text that is written down: `yield` is one as a terminal symbol and as source text. -/
def isText (text : List Nat) : Exp → Bool
  | .lit (.terminal s) | .lit (.text s) => s == text
  | _ => false

/-- "the StringValue of any |ReservedWord|", as Strings, but for the words in `except`. The words are the
alternatives of the production (§12.7.2). -/
def reservedWords (G : NameMap Production) (except : List Exp) : List Exp :=
  match G.find? n%"ReservedWord" with
  | some p => p.alternatives.filterMap fun a => match a.symbols with
    | [.terminal word] => match except.any (isText word) with
      | true => none
      | false => some (.lit (.string (Utf16.ofUnits word)))
    | _ => none
  | none => []

/-- The algorithm of the environment that an action is. -/
def byEnvironment? : Action → Option Alg
  | .enterCriticalSection => some Prose.enterCriticalSection
  | .leaveCriticalSection => some Prose.leaveCriticalSection
  | .suspendAgent => some Prose.suspendAgent
  | .wakeAgent => some Prose.wakeAgent
  | _ => none

/-- The meaning of a predicate whose arguments are lowered. Most are part of a condition. -/
def lowerPred (c : Ctx) (p : Pred) (ps : List (Piece Exp)) : L (Piece Test) := fun s =>
  match p with
  | .hasDuplicateProto => ask c Prose.hasDuplicateProto ps s
  | .duplicatesAreFunctions => ask c Prose.duplicatesAreFunctions ps s
  | .hasPrivateNameConflict => ask c Prose.hasPrivateNameConflict ps s
  -- The third argument is the function, script or body that _f_ is in.
  | .areReplaceable => ask c Prose.areReplaceable (ps.take 2) s
  | .isInCriticalSection => ask c Prose.isInCriticalSection ps s
  | .isReservedWord => match ps with
    | [x, ⟨_, .list except⟩] => (⟨x.code, .isOneOf x.result (reservedWords c.grammar except)⟩, s)
    | _ => combine c (.pred .isReservedWord) ps s
  | p => combine c (.pred p) ps s

/-! ## Steps as code with their place -/

/-- An instruction with its step, or a jump out of the closest loop around it, or to its next round. -/
inductive Op where
  | line (l : Line)
  | break_ (p : StepPath)
  | continue_ (p : StepPath)

/-- Instructions of one step. -/
def ops (p : StepPath) : List Instr → List Op
  | [] => []
  | i :: is => .line ⟨p, i⟩ :: ops p is

/-- The body of a loop, whose `n` operations are followed by the one that goes back to the start: the jumps
in it get their targets. -/
def inLoop : (n : Nat) → List Op → List Op
  | _, [] => []
  | n, .break_ p :: os => .line ⟨p, .jump n⟩ :: inLoop (n - 1) os
  | n, .continue_ p :: os => .line ⟨p, .jump (n - 1)⟩ :: inLoop (n - 1) os
  | n, o :: os => o :: inLoop (n - 1) os

/-- `head`, then a branch or `next` that leaves the loop when it skips, then the body, again and again. -/
def loopOf (p : StepPath) (head : List Instr) (enter : (skip : Nat) → List Instr) (body : List Op) :
    List Op :=
  let enter := enter (body.length + 1)
  ops p (head ++ enter) ++ inLoop body.length body ++
    ops p [.loop (head.length + enter.length + body.length)]

/-- "For each _x_ of the elements that are left, do": they are in the local `rest`, and `body` is done for one after the other. -/
def eachLeft (p : StepPath) (x rest : Nat) (body : List Op) : List Op :=
  loopOf p [] (fun skip => [.next x rest skip]) body

/-- "For each _x_ of the elements that are left, do: if `t`, then `yes`". One step can ask that of one element after the other, up to the first for
which it holds (`Instr.nextSuch`). This does what `eachLeft` does (`Ecma.Lower.such_is_each`). -/
def eachSuch (p d : StepPath) (x rest : Nat) (t : Test) (yes : List Op) : List Op :=
  ops d [.nextSuch x rest t (yes.length + 1)] ++ inLoop yes.length yes ++ ops p [.loop (yes.length + 1)]

/-- The question of a loop whose body only asks one and calls nothing for it: where that step is, the condition, and the code of what is done when it
holds. When it doesn't, the body is over. -/
def question? : List Op → Option (StepPath × Test × List Op)
  | .line ⟨d, .branch t skip⟩ :: yes => match Nat.beq skip yes.length with
    | true => some (d, t, yes)
    | false => none
  | _ => none

/-- Whether an instruction only goes on to the next one, and doesn't read the local `r`. One that is not among these is taken for one that does. -/
def goesOnWithout (r : Nat) : Instr → Bool
  | .eval _ e => !e.reads r
  | .setField o _ e => !Exp.anyReads r [o, e]
  | .act _ args => !Exp.anyReads r args
  | .assert t => !t.reads r
  | .search _ _ _ xs t => !xs.reads r && !t.reads r
  | _ => false

/-- Whether code goes from its first instruction to the last one, which returns, and none of them reads the local `r`. -/
def returnsWithout (r : Nat) : List Op → Bool
  | [.line ⟨_, .ret e⟩] => !e.reads r
  | .line ⟨_, i⟩ :: os => goesOnWithout r i && returnsWithout r os
  | _ => false

/-- "For each _x_ of `xs`, do: if `t`, then `yes`", where `yes` returns, so that it is done for one element at most, and `t` asks for its key. One step
goes to that element (`Instr.first`). This does what `eachLeft` does (`Ecma.Lower.first_is_each`). -/
def toFirst (d : StepPath) (x rest : Nat) (xs : Exp) (t : Test) (yes : List Op) : List Op :=
  ops d [.first x rest xs t yes.length] ++ yes

/-- Whether a loop is of that kind. -/
def goesToFirst (x rest : Nat) (t : Test) (yes : List Op) : Bool :=
  match t.byKey? x with
  | some _ => !Nat.beq x rest && !t.reads rest && returnsWithout rest yes
  | none => false

/-- "For each _x_ of `xs`, do": the elements that are left are in the local `rest`. A loop over the child nodes of a Parse Node takes them one by one,
also when it asks one question: compiled code takes the walks of an operation over a tree in one go, and knows them by their steps
(`Ecma.Machine.Walk`). -/
def forEachOf (p : StepPath) (x rest : Nat) (xs : Exp) (body : List Op) : List Op :=
  let all := ops p [.eval rest (elementsOf xs)]
  match elementsOf xs, question? body with
  | .childNodes _, _ | _, none => all ++ eachLeft p x rest body
  | _, some (d, t, yes) => match goesToFirst x rest t yes with
    | true => toFirst d x rest xs t yes
    | false => all ++ eachSuch p d x rest t yes

/-- The lines of an algorithm. A jump that is in no loop is an error of the transcription. -/
def linesOf : List Op → List Line
  | [] => []
  | .line l :: os => l :: linesOf os
  | .break_ p :: os => ⟨p, .unsupported n%"Break"⟩ :: linesOf os
  | .continue_ p :: os => ⟨p, .unsupported n%"Continue"⟩ :: linesOf os

/-- The name a trace gives a local. -/
def nameOf : Local → Name
  | .alias x => x
  | .node => n%"this node"
  | .child nt _ => nt
  | .this => n%"this value"
  | .newTarget => n%"NewTarget"
  | .arguments => n%"arguments"
  | .passed x => x

/-- Whether a local is the *this* value, NewTarget or the List of arguments: what a function has. -/
def ofFunction : Local → Bool
  | .this | .newTarget | .arguments => true
  | _ => false

/-- What a closure takes from the algorithm around it: the aliases it says it captures, and the children and
other values of that algorithm its steps refer to. -/
def captured (names : List Name) (body : List Step) : List Local :=
  union (names.map .alias) (outer (steps body))

/-- "Let _x_, _y_, and _z_ be …": the elements of the List in the local `t`, one for each alias. -/
def spread (c : Ctx) (t : Nat) : (i : Nat) → List Name → List Instr
  | _, [] => []
  | i, x :: xs => .eval (c.slot (.alias x)) (.index (.var t) (.lit (.math i 1))) :: spread c t (i + 1) xs

mutual

/-- The code before an expression and the expression without its calls. -/
def lowerExpr (c : Ctx) : Expr → L (Piece Exp)
  | .var x, s => (⟨[], .var (c.slot (.alias x))⟩, s)
  | .lit v, s => (⟨[], .lit v⟩, s)
  | .thisValue, s => (⟨[], .var (c.slot .this)⟩, s)
  | .newTarget, s => (⟨[], .var (c.slot .newTarget)⟩, s)
  | .thisNode, s => (⟨[], .var (c.slot .node)⟩, s)
  | .child nt n, s => (⟨[], .var (c.slot (.child nt n))⟩, s)
  | .list items, s => match lowerExprs c items s with
    | (ps, s) => combine c .list ps s
  | .record schema fields values, s => match lowerExprs c values s with
    | (ps, s) => combine c (.record schema fields) ps s
  | .field e f, s => match lowerExpr c e s with
    | (p, s) => (⟨p.code, .field p.result f⟩, s)
  | .index e i, s => match lowerExpr c e s with
    | (p, s) => match lowerExpr c i s with
      | (q, s) => combine c (ofTwo .index (.lit .undefined)) [p, q] s
  | .call a args, s => match lowerExprs c args s with
    | (ps, s) => match sameness? a with
      | some how => combine c (ofTwo (.same how) (.lit .undefined)) ps s
      | none => callInto c (.alg (calleeOf c.owner a)) ps s
  | .method r m args, s => match lowerExpr c r s with
    | (p, s) => match lowerExprs c args s with
      | (ps, s) => callInto c (.method m) (p :: ps) s
  | .internalMethod o m args, s => match lowerExpr c o s with
    | (p, s) => match lowerExprs c args s with
      | (ps, s) => callInto c (.internalMethod m) (p :: ps) s
  | .apply f args, s => match lowerExpr c f s with
    | (p, s) => match lowerExprs c args s with
      | (ps, s) => callInto c .value (p :: ps) s
  | .sdo op n args, s => match lowerExpr c n s with
    | (p, s) => match lowerExprs c args s with
      | (ps, s) => callInto c (.sdo op) (p :: ps) s
  | .prim p args, s => match lowerExprs c args s with
    | (ps, s) => match c.quantities, isArithmetic p || isOfMathematicalValues p, searchesPrim p with
      | true, true, _ => combine c (.byValue p) ps s
      | true, _, true => combine c (fun es => .prim p (es ++ byValue)) ps s
      | _, _, _ => lowerPrim c p ps s
  | .find x xs d, s => match lowerExpr c xs s with
    | (p, s) => match lowerCond c d s with
      | (q, s) => match temp c s with
        | (rest, s) => match temp c s with
          | (t, s) => (⟨searchThe (c.slot (.alias x)) rest t p q, .var t⟩, s)
  | .returnIfAbrupt e, s => match lowerExpr c e s with
    | (p, s) => unwrapInto c .returnIfAbrupt p s
  | .mustBeNormal e, s => match lowerExpr c e s with
    | (p, s) => unwrapInto c .mustBeNormal p s
  | .closure job params captures body, s =>
    -- A parameter of its own is present or not by itself.
    let own? : Local → Bool := fun x => params.any fun p => x.same (.passed p.name)
    let known : Local → Bool := fun x => match x with
      | .passed _ => c.locals.any x.same && !own? x
      | _ => true
    let outside := (captured captures body).filter known
    -- Steps that are not within a built-in function and refer to the *this* value are the behaviour of one:
    -- "Let _steps_ be the following series of steps" that CreateBuiltinFunction takes (Web IDL §3.7.6).
    let isFunction := !c.hasThis && outside.any ofFunction
    let takesNewTarget := outside.any Local.newTarget.same
    let takesArguments := isFunction && outside.any Local.arguments.same
    let outside := match isFunction with
      | true => outside.filter fun x => !ofFunction x
      | false => outside
    let own : List Local := match isFunction with
      | true => [.this, .newTarget]
      | false => []
    let id := closureId c.owner (s.closures.length + 1)
    let names := params.map (·.name)
    let rest : List Local := match takesArguments with
      | true => [.arguments]
      | false => []
    let locals := union (union (outside ++ own) (names.map .alias) ++ rest) ((steps body).filter known)
    -- The steps of a closure are within the algorithm that creates it, so they return Completion Records
    -- when that algorithm does; those of a Job always do (§9.5), and so do those of "all built-in functions"
    -- (§5.2.4.4). What the text says to give a value gives it as it is.
    let inner : Ctx := {
      grammar := c.grammar, owner := id, locals, size := locals.length, params := names
      wrap := (c.wrap && !givesValues c.owner) || job || isFunction
      hasThis := c.hasThis || isFunction
      quantities := c.quantities }
    match lowerSteps inner body {} with
    | (code, t) =>
      let proc : Proc := {
        id
        kind := match isFunction with | true => .builtin | false => .operation
        -- Steps that ask for NewTarget are a constructor's.
        isConstructor := isFunction && takesNewTarget
        params := (outside ++ own).map (fun _ => .optional) ++ params.map (·.mode) ++
          rest.map fun _ => .rest
        size := inner.size + t.most
        node := position? .node outside 0
        code := (linesOf code).toArray
        onLimit := onLimitOf (linesOf code) inner.wrap
        names := locals.map nameOf }
      (⟨[], .closure id (outside.map c.slot)⟩,
        { s with closures := t.closures ++ proc :: s.closures })

/-- `lowerExpr` for each expression of a list. -/
def lowerExprs (c : Ctx) : List Expr → L (List (Piece Exp))
  | [], s => ([], s)
  | e :: es, s => match lowerExpr c e s with
    | (p, s) => match lowerExprs c es s with
      | (ps, s) => (p :: ps, s)

/-- The code before a condition and the condition without its calls. -/
def lowerCond (c : Ctx) : Cond → L (Piece Test)
  | .is a b, s => match lowerExpr c a s with
    | (p, s) => match lowerExpr c b s with
      | (q, s) => match c.quantities with
        | true => combine c (ofTwo (fun a b => .isByValue a [b]) (.or [])) [p, q] s
        | false => combine c (ofTwo .is (.or [])) [p, q] s
  | .isOneOf a bs, s => match lowerExpr c a s with
    | (p, s) => match lowerExprs c bs s with
      | (ps, s) => match c.quantities with
        | true => combine c (fun | a :: bs => .isByValue a bs | [] => .or []) (p :: ps) s
        | false => combine c (fun | a :: bs => .isOneOf a bs | [] => .or []) (p :: ps) s
  -- "the parent of _candidate_ is not a |UnaryExpression| Parse Node" (§25.5.2.5): that node itself, not one it stands for
  | .isA (.prim .parent args) (.node nt), s => match lowerExprs c args s with
    | (ps, s) => match lowerPrim c .parent ps s with
      | (p, s) => (⟨p.code, .pred .isInstanceOf [p.result, .lit (.nonterminal nt)]⟩, s)
  | .isA a t, s => match lowerExpr c a s with
    | (p, s) => match c.quantities with
      | true => (⟨p.code, .isAByValue p.result t⟩, s)
      | false => (⟨p.code, .isA p.result t⟩, s)
  | .compare op a b, s => match lowerExpr c a s with
    | (p, s) => match lowerExpr c b s with
      | (q, s) => match c.quantities with
        | true => combine c (ofTwo (.compareByValue op) (.or [])) [p, q] s
        | false => combine c (ofTwo (.compare op) (.or [])) [p, q] s
  | .not d, s => match lowerCond c d s with
    | (p, s) => (⟨p.code, .not p.result⟩, s)
  | .and cs, s => match lowerConds c cs s with
    | (ps, s) => connect c true ps s
  | .or cs, s => match lowerConds c cs s with
    | (ps, s) => connect c false ps s
  | .implies a b, s => match lowerCond c a s with
    | (p, s) => match lowerCond c b s with
      | (q, s) => connect c false [⟨p.code, .not p.result⟩, q] s
  -- "_genContext_ does not have a Generator component" (§27.5.3.5): reading it would be an error
  | .isPresent (.prim .component [r, .lit (.enum f)]), s => match lowerExpr c r s with
    | (p, s) => (⟨p.code, .hasField p.result f⟩, s)
  | .isPresent (.var x), s => match position? (.passed x) c.locals 0 with
    | some i => (⟨[], .isPresent (.var i)⟩, s)
    | none => (⟨[], .isPresent (.var (c.slot (.alias x)))⟩, s)
  | .isPresent e, s => match lowerExpr c e s with
    | (p, s) => (⟨p.code, .isPresent p.result⟩, s)
  | .hasField e f, s => match lowerExpr c e s with
    | (p, s) => (⟨p.code, .hasField p.result f⟩, s)
  | .hasSlot e f, s => match lowerExpr c e s with
    | (p, s) => (⟨p.code, .hasSlot p.result f⟩, s)
  | .hasInternalMethod e m, s => match lowerExpr c e s with
    | (p, s) => (⟨p.code, .hasInternalMethod p.result m⟩, s)
  | .contains xs x, s => match lowerExpr c xs s with
    | (p, s) => match lowerExpr c x s with
      | (q, s) => match c.quantities with
        | true => combine c (ofTwo .containsByValue (.or [])) [p, q] s
        | false => combine c (ofTwo .contains (.or [])) [p, q] s
  | .exists_ x xs d, s => match lowerExpr c xs s with
    | (p, s) => match lowerCond { c with element := some (c.slot (.alias x)) } d s with
      | (q, s) => match temp c s with
        | (rest, s) => match temp c s with
          | (t, s) => (⟨searchAny (c.slot (.alias x)) rest t p q, isTrue t⟩, s)
  | .forall_ x xs d, s => match lowerExpr c xs s with
    | (p, s) => match lowerCond c d s with
      | (q, s) => match temp c s with
        | (rest, s) => match temp c s with
          | (t, s) => (⟨searchAll (c.slot (.alias x)) rest t p q, isTrue t⟩, s)
  | .existsOne x xs d, s => match lowerExpr c xs s with
    | (p, s) => match lowerCond c d s with
      | (q, s) => match temp c s with
        | (rest, s) => match temp c s with
          | (t, s) => match temp c s with
            | (keep, s) => (⟨searchOne (c.slot (.alias x)) rest t keep p q, isTrue t⟩, s)
  | .isInstanceOf n alts, s => match lowerExpr c n s with
    | (p, s) => (⟨p.code, .isInstanceOf p.result alts⟩, s)
  | .pred p args, s => match lowerExprs c args s with
    | (ps, s) => match c.quantities && searchesPred p with
      | true => combine c (fun es => .pred p (es ++ byValue)) ps s
      | false => lowerPred c p ps s

/-- `lowerCond` for each condition of a list. -/
def lowerConds (c : Ctx) : List Cond → L (List (Piece Test))
  | [], s => ([], s)
  | d :: ds, s => match lowerCond c d s with
    | (p, s) => match lowerConds c ds s with
      | (ps, s) => (p :: ps, s)

/-- The code of one step. -/
def lowerStep (c : Ctx) : Step → L (List Op)
  | .let_ p x e, s => match lowerExpr c e s with
    | (q, s) => (ops p (putInto c (c.slot (.alias x)) q), s)
  | .lets p xs e, s => match lowerExpr c e s with
    | (q, s) => match temp c s with
      | (t, s) => (ops p (putInto c t q ++ spread c t 0 xs), s)
  | .set p (.var x) e, s => match lowerExpr c e s with
    | (q, s) => (ops p (putInto c (c.slot (.alias x)) q), s)
  | .set p (.field r f) e, s => match lowerExpr c r s with
    | (a, s) => match lowerExpr c e s with
      | (b, s) => match combine c (ofTwo (.setField · f) (.unsupported f)) [a, b] s with
        | (q, s) => (ops p (q.code ++ [q.result]), s)
  | .set p (.index l i) e, s => match lowerExpr c l s with
    | (a, s) => match lowerExpr c i s with
      | (b, s) => match lowerExpr c e s with
        | (d, s) =>
          match combine c (fun | [l, i, e] => .setElem l i e | _ => .unsupported n%"Set") [a, b, d] s with
          | (q, s) => (ops p (q.code ++ [q.result]), s)
  | .set p (.prim .component [r, .lit (.enum f)]) e, s => match lowerExpr c r s with
    | (a, s) => match lowerExpr c e s with
      | (b, s) => match combine c (ofTwo (.setField · f) (.unsupported f)) [a, b] s with
        | (q, s) => (ops p (q.code ++ [q.result]), s)
  | .set p (.prim .fieldNamed [r, n]) e, s => match lowerExpr c r s with
    | (a, s) => match lowerExpr c n s with
      | (b, s) => match lowerExpr c e s with
        | (d, s) => match combine c (.act .setFieldNamed) [a, b, d] s with
          | (q, s) => (ops p (q.code ++ [q.result]), s)
  | .set p _ _, s => (ops p [.unsupported n%"Set"], s)
  | .if_ p d yes no, s => match lowerCond c d s with
    | (q, s) => match lowerSteps c yes s with
      | (yes, s) => match lowerSteps c no s with
        | (no, s) => match no with
          | [] => (ops p (q.code ++ [.branch q.result yes.length]) ++ yes, s)
          | no => (ops p (q.code ++ [.branch q.result (yes.length + 1)]) ++ yes ++
              ops p [.jump no.length] ++ no, s)
  | .while_ p d body, s => match lowerCond c d s with
    | (q, s) => match lowerSteps c body s with
      | (body, s) => (loopOf p q.code (fun skip => [.branch q.result skip]) body, s)
  | .until_ p d body, s => match lowerCond c d s with
    | (q, s) => match lowerSteps c body s with
      | (body, s) => (loopOf p q.code (fun skip => [.branch (.not q.result) skip]) body, s)
  | .repeat_ p body, s => match lowerSteps c body s with
    | (body, s) => (loopOf p [] (fun _ => []) body, s)
  | .forEach p x xs body, s => match lowerExpr c xs s with
    | (q, s) => match temp c s with
      | (rest, s) => match lowerSteps c body s with
        | (body, s) => (ops p q.code ++ forEachOf p (c.slot (.alias x)) rest q.result body, s)
  | .return_ p e, s => match lowerExpr c e s with
    | (q, s) => match c.wrap && !isMarked e with
      | true => (ops p (q.code ++ [.ret (.asCompletion q.result)]), s)
      | false => (ops p (q.code ++ [.ret q.result]), s)
  | .throw_ p error, s =>
    (ops p [.ret (completionOf n%"throw" (.prim .newError [.lit (.enum error)]))], s)
  | .assert p d, s => match lowerCond c d s with
    | (q, s) => (ops p (q.code ++ [.assert q.result]), s)
  | .perform p e, s => match lowerExpr c e s with
    | (q, s) => match stable q.result with
      | true => (ops p q.code, s)
      | false => match temp c s with
        | (t, s) => (ops p (q.code ++ [.eval t q.result]), s)
  | .break_ p, s => ([.break_ p], s)
  | .continue_ p, s => ([.continue_ p], s)
  | .act p a args, s => match eventsListOf c.owner a args, lowerExprs c args s with
    | some .addEvent, ([event, events], s) => match temp c s with
      | (t, s) => match callInto c (.alg Prose.modify.id) [⟨[], .var t⟩] s with
        | (q, s) => (ops p (event.code ++ .eval t event.result :: events.code ++ .act .addEvent [.var t, events.result] ::
          choose (.isA (.var t) (.record n%"ReadModifyWriteSharedMemory")) q.code [] ++ [setInEvent false]), s)
    | some a, (ps, s) => match combine c (.act a) ps s with
      | (q, s) => (ops p (q.code ++ [q.result]), s)
    | none, (ps, s) => match byEnvironment? a with
      | some answer => match callInto c (.alg answer.id) ps s with
        | (q, s) => (ops p q.code, s)
      | none => match combine c (fun es => .act a (match c.quantities && searchesAction a with | true => es ++ byValue | false => es)) ps s with
        | (q, s) => (ops p (q.code ++ [q.result]), s)
  | .claim _, s => ([], s)
  | .note _, s => ([], s)

/-- The code of steps. The temporaries of one are free for the next. -/
def lowerSteps (c : Ctx) : List Step → L (List Op)
  | [], s => ([], s)
  | d :: ds, s => match lowerStep c d s with
    | (l, s') => match lowerSteps c ds { s' with used := s.used } with
      | (ls, s) => (l ++ ls, s)

end

end Ecma.Lower
