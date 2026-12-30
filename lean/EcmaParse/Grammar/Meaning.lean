import Ecma.Notation.Program
import EcmaParse.Engine.Grammar

/-!
# What the standard's grammars derive (§5.1)

The transcription keeps productions as the standard writes them. This file says what they mean:
`readSymbol` gives the meaning of one symbol, and `Derives` what a nonterminal derives. The parser
is proved against `Derives`; these definitions, together with the transcribed productions, are what
a reader has to agree with.

There are two levels (§5.1.2, §5.1.4). In the lexical, RegExp and numeric string grammars an input
element is a code point. In the syntactic grammar it is a token.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- What a grammar's terminals are. -/
inductive Level where
  | codePoints
  | tokens
deriving DecidableEq, Repr, Inhabited

/-- Where a `;` of the syntactic grammar stands, which decides whether automatic semicolon insertion
may put one there (§12.10.1). -/
inductive Semi where
  /-- Anywhere else. -/
  | free
  /-- “the terminating semicolon of a do-while statement” -/
  | doWhile
  /-- “a semicolon is never inserted automatically if the semicolon would then be parsed as an empty
  statement or if that semicolon would become one of the two semicolons in the header of a `for`
  statement” -/
  | never
deriving DecidableEq, Repr, Inhabited

/-- What one input element has to be. -/
inductive Elem where
  /-- This code point. -/
  | char (c : Nat)
  /-- A code point of this set. -/
  | cls (d : Descriptive)
  /-- The token with this text. “All terminal symbol code points [are] to appear in a source text
  exactly as written” (§5.1.5.1). -/
  | word (text : List Nat)
  /-- The token `;`. -/
  | semi (s : Semi)
  /-- A token that the lexical grammar derives from `nt`, but not one with a text in `excluded`. -/
  | token (nt : Name) (excluded : List (List Nat))
deriving DecidableEq, Repr, Inhabited

/-- What a sequence in a lookahead restriction holds. -/
inductive Ahead where
  | elem (e : Elem)
  /-- `[no LineTerminator here]` -/
  | noLineTerminator
deriving DecidableEq, Repr, Inhabited

/-- A restriction, checked at one position. -/
inductive Check where
  /-- `[no LineTerminator here]` (§5.1.5.8) -/
  | noLineTerminator
  /-- One of the sequences comes next (`mustMatch`), or none of them does (§5.1.5.7). -/
  | lookahead (mustMatch : Bool) (sequences : List (List Ahead))
  /-- The last symbol does not have one of these texts (`but not`, §5.1.5.9), each given as what
  its code points have to be. -/
  | butNot (excluded : List (List Elem))
  /-- `[but only if …]`, about the last symbol. -/
  | onlyIf (c : OnlyIf)
  /-- No instance of this nonterminal comes next, with these parameters: `[lookahead ∉ N]` for an |N| with more
  texts than can be listed. -/
  | notAhead (nt : Name) (mask : Nat)
deriving DecidableEq, Repr, Inhabited

/-- What a symbol of a right-hand side means. -/
inductive Part where
  /-- One input element. -/
  | elem (e : Elem)
  /-- “A contiguous run of multiple fixed-width code points … is a simple shorthand for the same
  sequence of code points” (§5.1.5.1). -/
  | text (cs : List Nat)
  /-- An instance of a nonterminal. -/
  | inst (nt : Name) (args : List Arg)
  /-- A restriction. -/
  | check (c : Check)
  /-- An optional symbol (§5.1.5.3). -/
  | opt (p : Part)
deriving Repr, Inhabited

/-- The productions of a grammar. -/
abbrev Prods := NameMap Production

/-- The texts of one symbol, each as what its code points have to be; `texts` gives those of a
nonterminal. `none` when the symbol is not of a simple form. -/
def symbolTexts (texts : Name → Option (List (List Elem))) : Symbol → Option (List (List Elem))
  | .terminal cs => some [cs.map .char]
  | .descriptive d => some [[.cls d]]
  | .nonterminal nt [] => texts nt
  | _ => none

/-- The texts of a sequence of symbols. -/
def sequenceTexts (texts : Name → Option (List (List Elem))) :
    List Symbol → Option (List (List Elem))
  | [] => some [[]]
  | s :: ss =>
    match symbolTexts texts s, sequenceTexts texts ss with
    | some xs, some ys => some (xs.flatMap fun x => ys.map (x ++ ·))
    | _, _ => none

/-- The texts of a list of alternatives. -/
def alternativeTexts (texts : Name → Option (List (List Elem))) :
    List Alternative → Option (List (List Elem))
  | [] => some []
  | a :: as =>
    match a.guards, sequenceTexts texts a.symbols, alternativeTexts texts as with
    | [], some xs, some ys => some (xs ++ ys)
    | _, _, _ => none

/-- The texts that `nt` can expand to. For nonterminals that stand for a set in a restriction: “it
represents the set of all token sequences to which that nonterminal could expand. It is considered
an editorial error if the nonterminal could expand to infinitely many distinct token sequences”
(§5.1.5.7). `none` when it is not of that simple form, or nested deeper than the first argument. -/
def textsOf (G : Prods) : Nat → Name → Option (List (List Elem))
  | 0, _ => none
  | f + 1, nt =>
    match G.find? nt with
    | none => none
    | some p => alternativeTexts (textsOf G f) p.alternatives

/-- How deep a nonterminal that stands for a set may be nested. -/
def textsDepth : Nat := 8

/-- The texts of the symbols after `but not`. -/
def excludedTexts (G : Prods) : List Symbol → Option (List (List Elem))
  | [] => some []
  | s :: ss =>
    match symbolTexts (textsOf G textsDepth) s, excludedTexts G ss with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

/-- A text of fixed code points. -/
def fixedText : List Elem → Option (List Nat)
  | [] => some []
  | .char c :: es => (fixedText es).map (c :: ·)
  | _ :: _ => none

/-- `f` on every element, when it is defined on all of them. -/
def allSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, allSome f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- An element of a sequence in a lookahead restriction. At the level of code points, a run of code
points is one element for each. -/
def readAhead (lv : Level) : Symbol → Option (List Ahead)
  | .noLineTerminator => some [.noLineTerminator]
  | .terminal cs =>
    match lv with
    | .codePoints => some (cs.map fun c => .elem (.char c))
    | .tokens => some [.elem (.word cs)]
  | _ => none

/-- The meaning of one symbol, as a sequence of parts. `none` for what these grammars do not use. -/
def readSymbol (G : Prods) (lv : Level) : Symbol → Option (List Part)
  | .terminal cs =>
    match lv, cs with
    | .tokens, _ => some [.elem (.word cs)]
    | .codePoints, [c] => some [.elem (.char c)]
    | .codePoints, [] => none
    | .codePoints, cs => some [.text cs]
  | .nonterminal nt args =>
    match G.find? nt with
    | none => some [.inst nt args]
    | some p =>
      match lv, p.kind with
      -- “In the syntactic grammar, certain terminal symbols … refer to the nonterminals of the
      -- same name in the lexical grammar” (§5.1.5.1)
      | .tokens, .lexical => some [.elem (.token nt [])]
      | _, _ => some [.inst nt args]
  | .opt s =>
    match readSymbol G lv s with
    | some [p] => some [.opt p]
    | _ => none
  | .butNot s excluded =>
    match readSymbol G lv s, excludedTexts G excluded with
    | some [p], some texts =>
      match lv, p with
      | .tokens, .elem (.token nt []) => (allSome fixedText texts).map fun ws => [.elem (.token nt ws)]
      | .codePoints, .inst _ _ | .codePoints, .elem _ => some [p, .check (.butNot texts)]
      | _, _ => none
    | _, _ => none
  | .descriptive d => some [.elem (.cls d)]
  | .noLineTerminator => some [.check .noLineTerminator]
  | .lookahead must seqs =>
    (allSome (fun ss => (allSome (readAhead lv) ss).map List.flatten) seqs).map fun seqs =>
      [.check (.lookahead must seqs)]
  | .lookaheadNonterminal must nt =>
    match textsOf G textsDepth nt, lv, must with
    | some texts, _, _ => some [.check (.lookahead must (texts.map (·.map .elem)))]
    -- `readAlternative` gives it its parameters
    | none, .codePoints, false => some [.check (.notAhead nt 0)]
    | none, _, _ => none
  | .onlyIf c => some [.check (.onlyIf c)]

/-- The meaning of a right-hand side. -/
def readSymbols (G : Prods) (lv : Level) (ss : List Symbol) : Option (List Part) :=
  (allSome (readSymbol G lv) ss).map List.flatten

/-- Is the parameter `p` set, in an instance whose set parameters are the bits of `mask`, the first
parameter being the lowest bit? -/
def isSet : List Name → Nat → Name → Bool
  | [], _, _ => false
  | q :: qs, mask, p => if Nat.beq p q then Nat.beq (mask % 2) 1 else isSet qs (mask / 2) p

/-- The value of the parameter `p` in a reference with arguments `args` (§5.1.5.4); `env` is the
instance the reference is in. A parameter without an argument is not set. -/
def argValue (env : Name → Bool) (p : Name) : List Arg → Bool
  | [] => false
  | a :: as =>
    if Nat.beq p a.param then
      match a.mode with
      | .set => true
      | .unset => false
      | .same => env p
    else argValue env p as

/-- The set parameters of an instance referred to with `args`, as the bits of a number. -/
def argMask (env : Name → Bool) (args : List Arg) : List Name → Nat
  | [] => 0
  | p :: ps => (if argValue env p args then 1 else 0) + 2 * argMask env args ps

/-- Is an alternative available? `[+P]` asks for `P` to be set and `[~P]` for it not to be
(§5.1.5.4). -/
def available (env : Name → Bool) (guards : List (Bool × Name)) : Bool :=
  guards.all fun (b, p) => env p == b

/-- The declarations that the header of a `for` statement can start with. Those with `using` are of the draft after ES2026. -/
def headDeclarations : List Name := [n%"LexicalDeclaration", n%"UsingDeclaration", n%"AwaitUsingDeclaration"]

/-- Where the semicolons of a production stand. The first semicolon in the header of
`for (let x = 1; ; )` ends such a declaration without the parameter `In`; the grammar has such
an instance only there (`semicolons_never_inserted` checks it on the transcription). -/
def semiOf (nt : Name) (env : Name → Bool) : Semi :=
  if Nat.beq nt n%"EmptyStatement" || Nat.beq nt n%"ForStatement" then .never
  else if headDeclarations.any (Nat.beq nt) && !env n%"In" then .never
  else if Nat.beq nt n%"DoWhileStatement" then .doWhile
  else .free

/-- A part, with its place when it is a semicolon. -/
def Part.mark (s : Semi) : Part → Part
  | .elem (.word [0x3B]) => .elem (.semi s)
  | .opt p => .opt (p.mark s)
  | p => p

/-- A part, with the parameters `mask` of the instance it is in when it looks for a nonterminal ahead. Only
grammars of code points have such restrictions. -/
def Part.at : (lv : Level) → (mask : Nat) → Part → Part
  | .codePoints, mask, .check (.notAhead nt _) => .check (.notAhead nt mask)
  | _, _, p => p

theorem Part.at_tokens (mask : Nat) (p : Part) : p.at .tokens mask = p := by
  cases p <;> rfl

/-- The meaning of an alternative of `p`, in an instance whose parameters are the bits of `mask`:
`none` when the alternative is not available there or has a form these grammars do not use. -/
def readAlternative (G : Prods) (lv : Level) (p : Production) (mask : Nat) (a : Alternative) :
    Option (List Part) :=
  let env := isSet p.params mask
  if available env a.guards then
    (readSymbols G lv a.symbols).map (·.map fun q => (q.mark (semiOf p.nt env)).at lv mask)
  else none

/-- How the input answers: with which trees each element is an instance of a terminal, and whether a
restriction holds at a boundary, given the children matched before it (latest first). -/
structure Reading where
  elem : Nat → Elem → Raw → Prop
  holds : Nat → Check → List Raw → Prop

/-- The tree of a run of code points: `Raw.node 0 0` marks one terminal made of several elements. -/
def textTree (kids : List Raw) : Raw := .node 0 0 kids

/-- The elements from `j` on are the code points `cs`, with these trees. -/
def ReadsText (R : Reading) : List Nat → Nat → List Raw → Prop
  | [], _, rs => rs = []
  | c :: cs, j, rs => ∃ r rs', R.elem j (.char c) r ∧ ReadsText R cs (j + 1) rs' ∧ rs = r :: rs'

/-- `Parts G lv R env ps j i ks ks'`: in an instance whose parameters are `env`, the parts `ps`
derive the input from boundary `j` to `i`, after the children `ks`, leaving `ks'` (latest first). -/
inductive Parts (G : Prods) (lv : Level) (R : Reading) :
    (Name → Bool) → List Part → Nat → Nat → List Raw → List Raw → Prop where
  | nil {env i ks} : Parts G lv R env [] i i ks ks
  | elem {env e ps j i r ks ks'} : R.elem j e r → Parts G lv R env ps (j + 1) i (r :: ks) ks' →
      Parts G lv R env (.elem e :: ps) j i ks ks'
  | text {env cs ps j i rs ks ks'} : ReadsText R cs j rs →
      Parts G lv R env ps (j + cs.length) i (textTree rs :: ks) ks' →
      Parts G lv R env (.text cs :: ps) j i ks ks'
  /-- An instance of `nt`: one of its available alternatives, with the parameters the reference
  gives it. -/
  | inst {env nt args p a qs ps j m i ks ks₁ ks'} : G.find? nt = some p → a ∈ p.alternatives →
      readAlternative G lv p (argMask env args p.params) a = some qs →
      Parts G lv R (isSet p.params (argMask env args p.params)) qs j m [] ks₁ →
      Parts G lv R env ps m i (.node a.id (argMask env args p.params) ks₁.reverse :: ks) ks' →
      Parts G lv R env (.inst nt args :: ps) j i ks ks'
  | check {env c ps j i ks ks'} : R.holds j c ks → Parts G lv R env ps j i ks ks' →
      Parts G lv R env (.check c :: ps) j i ks ks'
  /-- The production without the optional symbol. -/
  | absent {env p ps j i ks ks'} : Parts G lv R env ps j i (.absent :: ks) ks' →
      Parts G lv R env (.opt p :: ps) j i ks ks'
  /-- The production with it. -/
  | present {env p ps j i ks ks'} : Parts G lv R env (p :: ps) j i ks ks' →
      Parts G lv R env (.opt p :: ps) j i ks ks'

/-- `Derives G lv R nt mask j i t`: `t` is a parse tree of the input from boundary `j` to `i` as an
instance of `nt`, with the parameters whose bits are set in `mask`. -/
def Derives (G : Prods) (lv : Level) (R : Reading) (nt : Name) (mask j i : Nat) (t : Raw) : Prop :=
  ∃ p a qs ks, G.find? nt = some p ∧ a ∈ p.alternatives ∧ readAlternative G lv p mask a = some qs ∧
    Parts G lv R (isSet p.params mask) qs j i [] ks ∧ t = .node a.id mask ks.reverse

/-- `Inside G lv R nt mask i env ps ks`: after the input up to boundary `i`, some way of parsing an
instance of `nt` from boundary 0 is inside an alternative with the parts `ps` still to match, in an
instance with parameters `env`, after the children `ks`. -/
inductive Inside (G : Prods) (lv : Level) (R : Reading) (nt : Name) (mask : Nat) :
    Nat → (Name → Bool) → List Part → List Raw → Prop where
  /-- Any alternative of the goal may be the one. -/
  | goal {p a qs} : G.find? nt = some p → a ∈ p.alternatives →
      readAlternative G lv p mask a = some qs → Inside G lv R nt mask 0 (isSet p.params mask) qs []
  /-- Where a nonterminal comes next, any of its alternatives may. -/
  | inst {i env nt' args ps ks p a qs} : Inside G lv R nt mask i env (.inst nt' args :: ps) ks →
      G.find? nt' = some p → a ∈ p.alternatives →
      readAlternative G lv p (argMask env args p.params) a = some qs →
      Inside G lv R nt mask i (isSet p.params (argMask env args p.params)) qs []
  /-- Where an optional symbol comes next, the symbol may. -/
  | opt {i env p ps ks} : Inside G lv R nt mask i env (.opt p :: ps) ks →
      Inside G lv R nt mask i env (p :: ps) ks
  /-- Past a part that matched. -/
  | step {j i env p ps ks ks'} : Inside G lv R nt mask j env (p :: ps) ks →
      Parts G lv R env [p] j i ks ks' → Inside G lv R nt mask i env ps ks'

/-- The input element `e` may come next, after the input up to boundary `i`: some production,
reached from the goal by that input, has it next. This is what the standard calls “allowed by” a
production (§12.10.1) and “permitted” in “syntactic grammar contexts” (§12). -/
def Permitted (G : Prods) (lv : Level) (R : Reading) (nt : Name) (mask i : Nat) (e : Elem) : Prop :=
  ∃ env ps ks, Inside G lv R nt mask i env (.elem e :: ps) ks

end EcmaParse
