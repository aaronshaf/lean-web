import EcmaParse.Syntax.Again
import EcmaParse.Syntax.Roles

/-!
# From the engine's trees to Parse Nodes

One pass over a parse tree gives its nodes their spans and numbers, marks strict mode code
(§11.2.2) and attaches what cover grammars cover (§5.1.4). It goes along the tokens of the tree, so
that a covered node is parsed again from exactly the tokens that its node matched.
-/

namespace EcmaParse
open Ecma Ecma.Notation

mutual
/-- The number of tokens of a tree of the syntactic grammar. -/
def Raw.tokens : Raw → Nat
  | .absent => 0
  | .leaf _ _ _ => 1
  | .node alt _ ks => if Nat.beq alt 0 then 1 else Raw.tokensAll ks
/-- The number of tokens of a list of trees. -/
def Raw.tokensAll : List Raw → Nat
  | [] => 0
  | k :: ks => k.tokens + Raw.tokensAll ks
end

namespace Finish

/-! ## Strict mode code -/

/-- The alternative's nonterminal. -/
def lhs (alt : Name) : Name := ParseNode.lhs 8 alt

/-- The |StringLiteral| that an expression consists entirely of, as its code points: a chain of
productions with one symbol each, down to the token. -/
def stringLiteral? : Raw → Option (List Nat)
  | .node alt _ [k] =>
    if Nat.beq alt 0 then
      match k with
      | .node a _ _ => if Nat.beq (lhs a) n%"StringLiteral" then some (k.cps []) else none
      | _ => none
    else stringLiteral? k
  | _ => none

/-- “each |ExpressionStatement| in the sequence consists entirely of a |StringLiteral| token followed
by a semicolon” (§11.2.1): the text of that token, when a |StatementListItem| is one. -/
def directive? : Raw → Option (List Nat)
  | .node _ _ [k] => directive? k
  | .node alt _ [e, _] =>
    if Nat.beq (lhs alt) n%"ExpressionStatement" then stringLiteral? e else none
  | _ => none

/-- “either of the exact code point sequences `"use strict"` or `'use strict'`” (§11.2.1) -/
def isUseStrict (text : List Nat) : Bool :=
  decide (text = 0x22 :: useStrict ++ [0x22]) || decide (text = 0x27 :: useStrict ++ [0x27])
where
  useStrict : List Nat := [0x75, 0x73, 0x65, 0x20, 0x73, 0x74, 0x72, 0x69, 0x63, 0x74]

/-- The Directive Prologue of a |StatementList| (§11.2.1): whether the whole list is one, and whether
it contains a Use Strict Directive. -/
def prologue : Raw → Bool × Bool
  | .node _ _ [item] => one item (true, false)
  | .node _ _ [items, item] => one item (prologue items)
  | _ => (false, false)
where
  one (item : Raw) : Bool × Bool → Bool × Bool
    | (true, found) => match directive? item with
      | some text => (true, found || isUseStrict text)
      | none => (false, found)
    | r => r

/-- The nonterminals between the body of a script or function and its |StatementList|. -/
def bodyParts : List Name :=
  [n%"Script", n%"ScriptBody", n%"FunctionStatementList"] ++ Roles.bodies

mutual
/-- Does the code of a script or of a function's body begin with a Directive Prologue that contains a
Use Strict Directive? -/
def beginsStrict : Raw → Bool
  | .node alt args ks =>
    if Nat.beq (lhs alt) n%"StatementList" then (prologue (.node alt args ks)).2
    else if bodyParts.any (Nat.beq (lhs alt)) then beginsStrictAny ks
    else false
  | _ => false
/-- `beginsStrict` of one of a list. -/
def beginsStrictAny : List Raw → Bool
  | [] => false
  | k :: ks => beginsStrict k || beginsStrictAny ks
end

/-- Is the child of a function that is its body strict by itself? -/
def bodyStrict (body : Option Nat) (ks : List Raw) : Bool :=
  match body with
  | none => false
  | some i => match ks[i]? with
    | some k => beginsStrict k
    | none => false

/-! ## Covers -/

/-- Is the tree an instance of `nt`? “If |LeftHandSideExpression| is either an |ObjectLiteral| or an
|ArrayLiteral|” asks this of a chain of productions with one symbol each. -/
def isA (nt : Name) : Raw → Bool
  | .node alt _ [k] => if Nat.beq alt 0 then false else Nat.beq (lhs alt) nt || isA nt k
  | .node alt _ _ => Nat.beq (lhs alt) nt
  | _ => false

/-- The parameters of |N|, “set to the same values used when _P_ was originally parsed” (§5.1.4). -/
def coverMask (c : Cover) (args : Nat) : Nat := maskOf (isSet c.given args) c.params
where
  /-- The parameters that are set in `env`, as the bits of a number. -/
  maskOf (env : Name → Bool) : List Name → Nat
    | [] => 0
    | p :: ps => (if env p then 1 else 0) + 2 * maskOf env ps

/-- What the child number `i` has to cover, when it is the tree `t`: the rule, and the parameters of
|N|. -/
def need (c : Option Cover) (i : Nat) (t : Raw) : Option (Cover × Nat) :=
  match c, t with
  | some c, .node alt args _ =>
    if Nat.beq c.pos i && !Nat.beq alt 0 && (c.only.isEmpty || c.only.any (isA · t)) then
      some (c, coverMask c args)
    else none
  | _, _ => none

/-! ## The pass -/

/-- Where the pass is. -/
structure At where
  /-- The tokens that are left. -/
  ts : List Token
  /-- The source after the last token passed. -/
  rest : List Ch
  /-- Whether that is the start of a |Script| or |Module|. -/
  first : Bool
  /-- Where that token ended. -/
  pos : Nat
  /-- The next node's number. -/
  id : Nat

/-- Past one token. -/
def At.pass (a : At) : At :=
  match a.ts with
  | [] => a
  | k :: ts => { a with ts, rest := k.rest, first := false, pos := k.stop }

/-- Where a list of finished nodes starts, or `d` when none of them has any text. -/
def startOf (d : Nat) : List ParseNode → Nat
  | [] => d
  | k :: ks => if Nat.blt k.start k.stop then k.start else startOf d ks

/-- Where a list of finished nodes stops, or `d` when none of them has any text. -/
def stopOf (d : Nat) : List ParseNode → Nat
  | [] => d
  | k :: ks => stopOf (if Nat.blt k.start k.stop then k.stop else d) ks

mutual
/-- The Parse Node of a tree of the lexical grammar, numbered from `id`, and the next number. A node
without text is at `pos`. -/
def lexNode (strict : Bool) (pos : Nat) : Raw → (id : Nat) → ParseNode × Nat
  | .absent, id => (.absent, id)
  | .leaf s e _, id => (.term s e, id)
  | .node alt args ks, id =>
    if Nat.beq alt 0 then
      -- a run of code points is one terminal
      match lexNodes strict pos ks id with
      | (ns, id) => (.term (startOf pos ns) (stopOf pos ns), id)
    else
      match lexNodes strict pos ks (id + 1) with
      | (ns, id') => (.node id alt args strict (startOf pos ns) (stopOf pos ns) ns [], id')
/-- `lexNode` for a list of trees. -/
def lexNodes (strict : Bool) (pos : Nat) : List Raw → (id : Nat) → List ParseNode × Nat
  | [], id => ([], id)
  | k :: ks, id =>
    match lexNode strict pos k id with
    | (n, id) => match lexNodes strict pos ks id with
      | (ns, id) => (n :: ns, id)
end

/-- A Parse Node with what it covers. -/
def withCover (c : ParseNode) : ParseNode → ParseNode
  | .node id alt args strict start stop kids _ =>
    .node id alt args strict start stop kids [c]
  | n => n

section
variable (P : Parser) (R : Roles)
  (covered : (strict : Bool) → Raw → At → Except ParseFailure (ParseNode × At))

/-- The Parse Node `n` of the tree `k`, which starts at `a`, with the |N| that it covers; `mask` has the
parameters of |N| and `id` is the next number. -/
def cover (c : Cover) (mask : Nat) (strict : Bool) (k : Raw) (n : ParseNode) (a : At) (id : Nat) :
    Except ParseFailure (ParseNode × Nat) :=
  match c.same.find? fun s => Nat.beq s.1 n.alt && Nat.beq (lhs n.alt) c.child with
  | some (_, alt) =>
    -- the same right-hand side, so the same children
    .ok (withCover (.node id alt mask strict n.start n.stop n.kids []) n, id + 1)
  | none =>
    match P.again c.nt mask (if a.first then P.goals.hashbang else P.goals.div) a.rest
        (a.ts.take k.tokens) with
    | none => .error (.unsupported c.nt)
    | some .ambiguous => .error (.unsupported n%"ambiguous")
    | some .limit => .error .limit
    -- “Otherwise (if the parse fails), it is an early Syntax Error.” (§5.1.4)
    | some (.ok none) => .error (.syntaxError n.start)
    | some (.ok (some t)) =>
      match covered strict t { a with id } with
      | .ok (m, a') => .ok (withCover m n, a'.id)
      | .error e => .error e

mutual
/-- The Parse Node of a tree of the syntactic grammar whose tokens come next. -/
def node (strict : Bool) : Raw → At → Except ParseFailure (ParseNode × At)
  | .absent, a => .ok (.absent, a)
  | .leaf s e _, a => .ok (.term s e, a.pass)
  | .node alt args ks, a =>
    if Nat.beq alt 0 then
      -- a token of the lexical grammar
      match lexNodes strict a.pos ks a.id with
      | (n :: _, id) => .ok (n, { a.pass with id })
      | ([], _) => .ok (.absent, a.pass)
    else
      match R.find? alt with
      | none =>
        match nodes strict strict none 0 [] ks { a with id := a.id + 1 } with
        | .ok (ns, a') =>
          .ok (.node a.id alt args strict (startOf a.pos ns) (stopOf a.pos ns) ns [], a')
        | .error e => .error e
      | some r =>
        let outer := strict || r.isClass
        let inner := outer || bodyStrict r.body ks
        match nodes outer inner r.cover 0 r.code ks { a with id := a.id + 1 } with
        | .ok (ns, a') =>
          .ok (.node a.id alt args outer (startOf a.pos ns) (stopOf a.pos ns) ns [], a')
        | .error e => .error e
/-- `node` for the children from number `i` on. Function code, which `code` marks, is strict when
`inner` is set, and other children when `outer` is. -/
def nodes (outer inner : Bool) (c : Option Cover) (i : Nat) (code : List Bool) :
    List Raw → At → Except ParseFailure (List ParseNode × At)
  | [], a => .ok ([], a)
  | k :: ks, a =>
    let strict := match code with
      | true :: _ => inner
      | _ => outer
    match node strict k a with
    | .error e => .error e
    | .ok (n, a') =>
      let r := match need c i k with
        | some (c, mask) => cover P covered c mask strict k n a a'.id
        | none => .ok (n, a'.id)
      match r with
      | .error e => .error e
      | .ok (n, id) =>
        match nodes outer inner c (i + 1) code.tail ks { a' with id } with
        | .ok (ns, a'') => .ok (n :: ns, a'')
        | .error e => .error e
end
end

/-- `node`, for covers nested at most `f` deep. -/
def nodeTo (P : Parser) (R : Roles) : (f : Nat) → (strict : Bool) → Raw → At →
    Except ParseFailure (ParseNode × At)
  | 0 => fun _ _ _ => .error .limit
  | f + 1 => node P R (nodeTo P R f)

end Finish

/-- How deep nodes that cover others may be nested in one another. -/
def coverDepth : Nat := 1000

/-- The Parse Node of the source `src`, as an instance of `nt` with the parameters `mask`, inside
strict mode code or not. -/
def Parser.parse (P : Parser) (R : Roles) (nt : Name) (mask : Nat) (strict : Bool) (src : List Ch) :
    Except ParseFailure ParseNode :=
  match P.run nt mask src with
  | none => .error (.unsupported nt)
  | some .ambiguous => .error (.unsupported n%"ambiguous")
  | some .limit => .error .limit
  | some (.syntaxError n) => .error (.syntaxError n)
  | some (.tree ts t) =>
    -- “Module code is always strict mode code.” (§11.2.2)
    let strict := strict || Nat.beq nt n%"Module" || Finish.beginsStrict t
    match Finish.nodeTo P R coverDepth strict t
        { ts, rest := src, first := startsScript nt, pos := 0, id := 0 } with
    | .ok (n, _) => .ok n
    | .error e => .error e

end EcmaParse
