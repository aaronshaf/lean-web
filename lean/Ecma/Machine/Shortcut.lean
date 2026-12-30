import Ecma.Machine.Bind

/-!
# Answers that are known without the steps

Some algorithms are asked the same thing again and again, and take many steps to say it. For each of these a function here has the answer, for the
arguments that it knows of. A call asks it first (`Ecma.Machine.enter`), and goes through the steps of the text when it has none.

What such a function answers is what the steps return, for all arguments. The theorems about that run the steps of the text alone
(`Program.plain`): `EcmaEngine.ShortcutCorrect.answers_are_the_steps`.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-! ## The name that an identifier is

StringValue of an |IdentifierName| (§13.1.2): "the String value whose code units are the UTF-16 encoding of the code points" that IdentifierCodePoints
(§12.7.1.2) gives. A name can have escapes in it: `\u0061` and `\u{61}` are `a`. -/

/-- The alternatives of |HexDigit|, each with its MV (§12.9.3.1). -/
def digits : List (Name × Nat) :=
  [(n%"HexDigit.1", 0), (n%"HexDigit.2", 1), (n%"HexDigit.3", 2), (n%"HexDigit.4", 3), (n%"HexDigit.5", 4), (n%"HexDigit.6", 5),
    (n%"HexDigit.7", 6), (n%"HexDigit.8", 7), (n%"HexDigit.9", 8), (n%"HexDigit.10", 9), (n%"HexDigit.11", 10), (n%"HexDigit.12", 11),
    (n%"HexDigit.13", 12), (n%"HexDigit.14", 13), (n%"HexDigit.15", 14), (n%"HexDigit.16", 15), (n%"HexDigit.17", 10), (n%"HexDigit.18", 11),
    (n%"HexDigit.19", 12), (n%"HexDigit.20", 13), (n%"HexDigit.21", 14), (n%"HexDigit.22", 15)]

/-- MV of a |HexDigit| (§12.9.3.1). -/
def digitOf : ParseNode → Option Nat
  | .node _ alt .. => find? alt digits
  | _ => none

/-- MV of |HexDigits| or |CodePoint| (§12.9.3.1), when the digits behind it are worth `rest`, and `unit` is what one more in front of them counts. The last
digit is the outermost: `\u{61}` has the 1 beside the |HexDigits| that is the 6. -/
def hexOnto : (unit rest : Nat) → ParseNode → Option Nat
  | unit, rest, .node _ alt _ _ _ _ [k] _ => match Nat.beq alt n%"CodePoint.1" with
    | true => hexOnto unit rest k
    | false => match Nat.beq alt n%"HexDigits.1", digitOf k with
      | true, some d => some (d * unit + rest)
      | _, _ => none
  | unit, rest, .node _ alt _ _ _ _ [k, d] _ => match Nat.beq alt n%"HexDigits.2", digitOf d with
    | true, some d => hexOnto (unit * 16) (d * unit + rest) k
    | _, _ => none
  | _, _, _ => none

/-- MV of |Hex4Digits| (§12.9.3.1). -/
def fourOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [a, b, c, d] _ => match Nat.beq alt n%"Hex4Digits.1", digitOf a, digitOf b, digitOf c, digitOf d with
    | true, some a, some b, some c, some d => some (4096 * a + 256 * b + 16 * c + d)
    | _, _, _, _, _ => none
  | _ => none

/-- The one code point that a part of a text is, if it is one. -/
def pointAt (text : M.Str) (start stop : Nat) : Option Nat :=
  match Nat.beq stop (start + 1) with
  | true => M.strUnit text start
  | false => match Prim.codePointsOf (M.strUnits (M.strSub text start stop)) with
    | [cp] => some cp
    | _ => none

/-- IdentifierCodePoint of a |UnicodeEscapeSequence| (§12.7.1.3). -/
def escapeOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs] _ => match Nat.beq alt n%"UnicodeEscapeSequence.1" with
    | true => fourOf (.node i a p s x y ks cs)
    | false => none
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs, .term _ _] _ => match Nat.beq alt n%"UnicodeEscapeSequence.2" with
    | true => hexOnto 1 0 (.node i a p s x y ks cs)
    | false => none
  | _ => none

/-- IdentifierCodePoint of an |IdentifierStart| or |IdentifierPart| (§12.7.1.3). -/
def pointOf (text : M.Str) : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.node _ _ _ _ start stop _ _] _ => match Nat.beq alt n%"IdentifierPart.1" || Nat.beq alt n%"IdentifierStart.1" with
    | true => pointAt text start stop
    | false => none
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs] _ => match Nat.beq alt n%"IdentifierPart.2" || Nat.beq alt n%"IdentifierStart.2" with
    | true => escapeOf (.node i a p s x y ks cs)
    | false => none
  | _ => none

/-- IdentifierCodePoints of an |IdentifierName| (§12.7.1.2), in front of `rest`. -/
def pointsOnto (text : M.Str) : (rest : List Nat) → ParseNode → Option (List Nat)
  | rest, .node _ alt _ _ _ _ [c] _ => match Nat.beq alt n%"IdentifierName.1", pointOf text c with
    | true, some cp => some (cp :: rest)
    | _, _ => none
  | rest, .node _ alt _ _ _ _ [n, c] _ => match Nat.beq alt n%"IdentifierName.2", pointOf text c with
    | true, some cp => pointsOnto text (cp :: rest) n
    | _, _ => none
  | _, _ => none

/-- The String with these code points, if they are some and a String can have so many. One that has not even room for two code units has no names here. -/
def stringOfPoints (cps : List Nat) : Option M.Str :=
  let us := Prim.encode cps
  match Nat.ble 2 M.limits.stringLength && cps.all (Nat.ble · 0x10FFFF), Prim.tooLong M us.length with
  | true, none => some (M.strOfUnits us)
  | _, _ => none

/-- StringValue of an |IdentifierName|. `tree` is the record of the text that it is in. -/
def nameOf (σ : M.Store) (tree : Ref) (n : ParseNode) : Option M.Str :=
  match M.field σ tree n%"Text" with
  | .text s => match pointsOnto s [] n with
    | some cps => stringOfPoints cps
    | none => none
  | _ => none

/-- The same, of a value. -/
def nameOfNode (σ : M.Store) : Value M → Option (Value M)
  | .node t n => match nameOf σ t n with
    | some s => some (.str s)
    | none => none
  | _ => none

/-! ## Whether a call is in tail position

IsInTailPosition (§15.10.1) asks HasCallInTailPosition of the whole body of the function, for each call that runs in strict mode code. The rules of that
operation (§15.10.2) are of a few forms: "Return *false*", "Return HasCallInTailPosition of |Statement|", "If this is _call_, return *true*". So a function
here reads the form of each rule from the program and asks the children, without an activation for each node. It knows no alternative by name: a text that
changes a rule changes what is read, and a rule of another form has no answer. -/

/-- One question of a rule: an operation, the parameter that has the child, whether it is asked with the argument of the operation, and whether only when the
child is there. -/
structure Question where
  op : Name
  child : Nat
  passes : Bool := true
  optional : Bool := false

/-- What the steps of a rule say, for an operation that answers yes or no. -/
inductive Form where
  | says (b : Bool)
  /-- Whether the node is the argument. -/
  | isArgument
  /-- Whether one of these is so: the first one that is ends it. -/
  | any (questions : List Question)
  /-- `first`, or `second` unless `stop` is so of the child of `first`: a list of statements that can have declarations with `using`. -/
  | unless (first : Question) (stop : Name) (second : Question)
  /-- `op` of what the first child covers. -/
  | covered (nt op : Name)

/-- Where the values of a rule are: the node in the first local, `kids` children behind it, then the argument if there is one, then the others up to `size`. -/
structure Places where
  kids : Nat
  hasArgument : Bool
  size : Nat

/-- The local with the argument, or the first one without a value when there is no argument. -/
def Places.argument (p : Places) : Nat := p.kids + 1

/-- Whether a local has no value at the start. -/
def Places.isFree (p : Places) (t : Nat) : Bool :=
  Nat.blt t p.size && match p.hasArgument with
    | true => Nat.blt p.argument t
    | false => Nat.ble p.argument t

/-- The question that a call with these arguments is. -/
def Places.question (p : Places) (op : Name) : List Exp → Option Question
  | [.var x] => match Nat.ble 1 x && Nat.ble x p.kids with
    | true => some { op, child := x, passes := false }
    | false => none
  | [.var x, .var y] => match Nat.ble 1 x && Nat.ble x p.kids && Nat.beq y p.argument && p.hasArgument with
    | true => some { op, child := x }
    | false => none
  | _ => none

/-- The form of some steps. -/
def Places.form (p : Places) (code : List Instr) : Option Form :=
  match code with
  | [.ret (.lit (.bool b))] => some (.says b)
  | [.branch (.is (.var x) (.var y)) one, .ret (.lit (.bool true)), .ret (.lit (.bool false))] =>
    match Nat.beq x 0 && Nat.beq y p.argument && p.hasArgument && Nat.beq one 1 with
    | true => some .isArgument
    | false => none
  | [.call t (.sdo op) args, .ret (.var t')] => match p.question op args, p.isFree t && Nat.beq t' t with
    | some q, true => some (.any [q])
    | _, _ => none
  | [.branch (.isPresent (.var x)) two, .call t (.sdo op) args, .ret (.var t'), .ret (.lit (.bool false))] =>
    match p.question op args with
    | some q => match p.isFree t && Nat.beq t' t && Nat.beq x q.child && Nat.beq two 2 with
      | true => some (.any [{ q with optional := true }])
      | false => none
    | none => none
  | [.eval c (.prim .covered [.lit (.nonterminal nt), .var x]), .call t (.sdo op) [.var c', .var y], .ret (.var t')] =>
    match p.isFree c && p.isFree t && Nat.beq x 1 && Nat.ble 1 p.kids && Nat.beq c' c && Nat.beq y p.argument && p.hasArgument && Nat.beq t' t with
    | true => some (.covered nt op)
    | false => none
  | [.call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one, .ret (.lit (.bool true)), .call u (.sdo op') args', .ret (.var u')] =>
    match p.question op args, p.question op' args', p.isFree t && p.isFree u && Nat.beq t' t && Nat.beq one 1 && Nat.beq u' u with
    | some q, some r, true => some (.any [q, r])
    | _, _, _ => none
  | [.call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one, .ret (.lit (.bool true)), .call u (.sdo op') args',
      .branch (.is (.var u') (.lit (.bool true))) one', .ret (.lit (.bool true)), .ret (.lit (.bool false))] =>
    match p.question op args, p.question op' args', p.isFree t && p.isFree u && Nat.beq t' t && Nat.beq one 1 && Nat.beq u' u && Nat.beq one' 1 with
    | some q, some r, true => some (.any [q, r])
    | _, _, _ => none
  | [.call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one, .ret (.lit (.bool true)), .call u (.sdo stop) [.var x],
      .branch (.is (.var u') (.lit (.bool true))) one', .ret (.lit (.bool false)), .call w (.sdo op') args', .ret (.var w')] =>
    match p.question op args, p.question op' args' with
    | some q, some r =>
      match p.isFree t && p.isFree u && p.isFree w && Nat.beq t' t && Nat.beq one 1 && Nat.beq u' u && Nat.beq one' 1 && Nat.beq w' w && Nat.beq x q.child with
      | true => some (.unless q stop r)
      | false => none
    | _, _ => none
  | [.eval s (.lit (.bool false)), .branch (.isPresent (.var x)) one₁, .call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one₂,
      .ret (.lit (.bool true)), .call u (.sdo op') args', .branch (.is (.var u') (.lit (.bool true))) one₃, .ret (.lit (.bool true)),
      .branch (.isPresent (.var y)) one₄, .call w (.sdo op'') args'', .ret (.var w')] =>
    match p.question op args, p.question op' args', p.question op'' args'' with
    | some q, some r, some v =>
      match p.isFree s && Nat.beq t s && Nat.beq u s && Nat.beq w s && Nat.beq t' s && Nat.beq u' s && Nat.beq w' s && Nat.beq one₁ 1 && Nat.beq one₂ 1 &&
          Nat.beq one₃ 1 && Nat.beq one₄ 1 && Nat.beq x q.child && Nat.beq y v.child with
      | true => some (.any [{ q with optional := true }, r, { v with optional := true }])
      | false => none
    | _, _, _ => none
  | _ => none

/-- What the parameters of a rule with these places are. -/
def Places.params (p : Places) : List ParamMode :=
  .required :: (List.replicate p.kids .optional ++ match p.hasArgument with
    | true => [.required]
    | false => [])

/-- The form of the steps of a rule, when the machine would take them one by one. -/
def formOf (P : Program) (r : Rule) (hasArgument : Bool) : Option Form :=
  match P.def? r.proc with
  | some (.proc q) =>
    let p : Places := ⟨r.kids.length, hasArgument, q.size⟩
    match q.shortcut.isNone && q.params == p.params && Nat.beq q.id r.proc with
    | true => p.form (q.code.toList.map (·.instr))
    | false => none
  | _ => none

/-- The child that a question is about. -/
def Question.childOf (q : Question) (r : Rule) (kids : List ParseNode) : ParseNode := nth .absent kids (nth 0 r.kids (q.child - 1))

/-- The answer to a question about a node: no, when it is about a child that isn't there and may be missing. -/
def Question.answer (asks : Name → Bool → ParseNode → Option Bool) (r : Rule) (kids : List ParseNode) (q : Question) : Option Bool :=
  let n := q.childOf r kids
  match q.optional && !n.present with
  | true => some false
  | false => asks q.op q.passes n

/-- Whether one of some questions is answered with yes. -/
def anyIsSo (ask : Question → Option Bool) : List Question → Option Bool
  | [] => some false
  | q :: qs => match ask q with
    | some true => some true
    | some false => anyIsSo ask qs
    | none => none

/-- What is known of a list of statements: `op` is so of it, or it is not and `stop` is, or neither. -/
inductive OfList where
  | yes
  | stops
  | no

/-- `op` and `stop` of a node, one after the other. -/
def bothApart (asks : Name → Bool → ParseNode → Option Bool) (op stop : Name) (n : ParseNode) : Option OfList :=
  match asks op true n with
  | some true => some .yes
  | some false => match asks stop false n with
    | some true => some .stops
    | some false => some .no
    | none => none
  | none => none

/-- The two questions of a node whose rules go over the same list: that of `op` asks `stop` of the list in front of the last item, and that of `stop` asks it, too.
The first two are for `op`, the other one is about the last item for `stop`. -/
def sameList (P : Program) (op stop : Name) (a : Name) (kids : List ParseNode) : Option (Rule × Question × Question × Rule × Question) :=
  match P.sdos.find? op, P.sdos.find? stop with
  | some table, some table' => match ruleOf table a kids, ruleOf table' a kids with
    | some r, some r' => match formOf P r true, formOf P r' false with
      | some (.unless q stop' q'), some (.any [s, s']) =>
        match Nat.beq q.op op && q.passes && !q.optional && Nat.beq stop' stop && q'.passes && !q'.optional && Nat.beq s.op stop && !s.passes && !s.optional &&
            !s'.passes && !s'.optional && Nat.beq (nth 0 r.kids (q.child - 1)) (nth 0 r'.kids (s.child - 1)) with
        | true => some (r, q, q', r', s')
        | false => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- `op` and `stop` of a list of statements, in one go. Each of the two rules goes over the list in front of the last item, so it would take the square of the length to
ask one after the other for each part of the list. -/
def bothOfList (P : Program) (asks : Name → Bool → ParseNode → Option Bool) (op stop : Name) : (fuel : Nat) → ParseNode → Option OfList
  | 0, _ => none
  | fuel + 1, .node i a p s x y ks cs => match sameList P op stop a ks with
    | some (r, q, q', r', s') => match bothOfList P asks op stop fuel (q.childOf r ks) with
      | some .no => match asks q'.op true (q'.childOf r ks) with
        | some true => some .yes
        | some false => match asks s'.op false (s'.childOf r' ks) with
          | some true => some .stops
          | some false => some .no
          | none => none
        | none => none
      | some .stops => some .stops
      | some .yes => some .yes
      | none => none
    | none => bothApart asks op stop (.node i a p s x y ks cs)
  | _ + 1, _ => none

/-- What an operation that answers yes or no says of a node, if its rules have a form that is known. `is` is the number of the node that is the argument. -/
def saysOf (P : Program) (is : Nat) : (fuel : Nat) → (op : Name) → (hasArgument : Bool) → ParseNode → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, op, hasArgument, n => match Nat.beq op n%"Evaluation", P.sdos.find? op with
    | false, some table => match findRule table n with
      | some (r, n) => match formOf P r hasArgument with
        | some (.says b) => some b
        | some .isArgument => some (Nat.beq n.id is)
        | some (.any qs) => anyIsSo (Question.answer (saysOf P is fuel) r n.kids) qs
        | some (.unless q stop q') => match q.passes && !q.optional with
          | true => match bothOfList P (saysOf P is fuel) q.op stop fuel (q.childOf r n.kids) with
            | some .yes => some true
            | some .stops => some false
            | some .no => q'.answer (saysOf P is fuel) r n.kids
            | none => none
          | false => none
        | some (.covered nt op) => match (nth .absent n.kids (nth 0 r.kids 0)).covered? nt with
          | some m => saysOf P is fuel op true m
          | none => none
        | none => none
      | none => none
    | _, _ => none

/-- How far down a tree is asked: further than any goes. -/
def deepest : Nat := 0x3FFFFFFFFFFFFFFF

/-- What a call in tail position is in. -/
def bodies : List Name := [n%"FunctionBody", n%"ConciseBody", n%"AsyncConciseBody"]

/-- Whether the closest node around is an instance of a nonterminal. -/
def isBodyOf (outer : List ParseNode) (nt : Name) : Bool :=
  match outer with
  | [] => false
  | m :: _ => m.isInstance nt

/-- IsInTailPosition of a call (§15.10.1). `t` is the record of the text that it is in. -/
def isInTailPosition (P : Program) (σ : M.Store) (t : Ref) (n : ParseNode) : Option Bool :=
  match n.strict with
  | false => some false
  | true => match Prim.around σ t n with
    | none => none
    | some ns => match ns.find? (·.isInstanceOfAny bodies) with
      | none => some false
      | some body => match Prim.around σ t body with
        | none => none
        | some outer =>
          match isBodyOf outer n%"GeneratorBody" || isBodyOf outer n%"AsyncFunctionBody" || isBodyOf outer n%"AsyncGeneratorBody" ||
              (body.as? n%"AsyncConciseBody").isSome with
          | true => some false
          | false => saysOf P n.id deepest n%"HasCallInTailPosition" true body

/-! ## Asking -/

/-- What an algorithm with these arguments returns when the execution context stack is `cx`, if that is known, and the store after it. Without an answer
the store is as it was. -/
def Shortcut.answer (s : Shortcut) (P : Program) (_cx : List Ref) (args : List (Value M)) (σ : M.Store) : Option (Value M) × M.Store :=
  match s with
  -- The rule for |Identifier| has the |IdentifierName| behind its own node.
  | .identifierName => match args with
    | [n] | [_, n] => (nameOfNode σ n, σ)
    | _ => (none, σ)
  | .tailPosition => match args with
    | [.node t n] => match isInTailPosition P σ t n with
      | some b => (some (.bool b), σ)
      | none => (none, σ)
    | _ => (none, σ)

end Ecma.Machine
