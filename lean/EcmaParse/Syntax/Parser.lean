import EcmaParse.Lex.Lexer
import EcmaParse.Syntax.Meaning

/-!
# The parser

`Parser.run` reads source text as tokens and parses them as it goes: the engine's state says which
lexical goal symbol comes next and whether a token is allowed, and one procedure inserts semicolons.
`Correct.lean` proves it against `Meaning.lean`.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- A key for the text of a token. Two texts may have the same. -/
def textKey (cs : List Nat) : Nat := cs.foldl mix 3 % 1024

/-- The key of an element that is fixed text. -/
def Elem.word? : Nat × Elem → Option Nat
  | (_, .word w) => some (textKey w)
  | _ => none

/-- An element that is a token of the lexical grammar: its number, the texts it excludes, and the
number of its nonterminal in the lexer. -/
structure TokElem where
  id : Nat
  excluded : List (List Nat)
  nt : Nat
deriving Repr, Inhabited

/-- The numbers, in the lexer, of the nonterminals that the parser asks for. -/
structure LexIds where
  div : Nat
  regExp : Nat
  regExpOrTail : Nat
  tail : Nat
  hashbang : Nat
  trivia : List Nat
  /-- |NumericLiteral|, and what must not come right after one. -/
  numeric : Nat
  afterNumber : List Nat
deriving Repr, Inhabited

/-- The compiled grammars, with the elements of the syntactic one sorted for lookup. -/
structure Parser where
  L : Lexer
  X : Tables
  C : CG
  words : Tab (List (Nat × Elem))
  semis : List (Nat × Semi)
  toks : List TokElem
  ids : LexIds
  /-- The elements |RegularExpressionLiteral|, and |TemplateMiddle| and |TemplateTail|. -/
  regExp : List Nat
  tail : List Nat
  /-- The restrictions, with their numbers. -/
  checks : List (Nat × Check)

/-- The next input element that matters: the end of the source, a token, or neither. -/
inductive Next where
  /-- No token is left. -/
  | fin (nl : Bool)
  /-- A token at the start of `src`, after a line terminator or not. -/
  | tok (nl : Bool) (src : List Ch) (m : Lexer.Match)
  /-- The source goes on with something that is no input element, or no token where it stands. -/
  | bad (src : List Ch)

/-- How a parse ends. -/
inductive Outcome where
  | tree (ts : List Token) (t : Raw)
  /-- The source is not in the language; `at` is the offset of what is not allowed. -/
  | syntaxError (at_ : Nat)
  | ambiguous
  | limit

/-- The parse so far. -/
structure Work where
  st : St
  /-- The tokens, latest first. -/
  ts : List Token
  /-- The source after them. -/
  rest : List Ch
  /-- What `rest` goes on with under the goal symbol |InputElementDiv| (and that of the first input
  element of a |Script| or |Module|), for the restrictions; its match also answers for the tokens that
  this goal symbol can read. -/
  ahead : Next

/-- Where the last token ends. -/
def Work.lastStop (w : Work) : Nat :=
  match w.ts with
  | [] => 0
  | k :: _ => k.stop

namespace Parser

/-- The elements of a list that are semicolons, with their numbers. -/
def semiElems : List (Nat × Elem) → List (Nat × Semi)
  | [] => []
  | (a, .semi s) :: es => (a, s) :: semiElems es
  | _ :: es => semiElems es

/-- The elements of a list that are tokens of the lexical grammar. -/
def tokElems (L : Lexer) : List (Nat × Elem) → Option (List TokElem)
  | [] => some []
  | (a, .token nt excluded) :: es =>
    match L.X.instId nt 0, tokElems L es with
    | some A, some ts => some (⟨a, excluded, A⟩ :: ts)
    | _, _ => none
  | _ :: es => tokElems L es

/-- The numbers of the elements that are the nonterminal `nt` of the lexical grammar. -/
def elemsOf (nt : Name) (es : List (Nat × Elem)) : List Nat :=
  (es.filter fun e => decide (e.2 = .token nt [])).map (·.1)

/-- The numbers of the lexer's nonterminals. -/
def lexIds (L : Lexer) : Option LexIds :=
  match L.X.instId n%"InputElementDiv" 0, L.X.instId n%"InputElementRegExp" 0,
    L.X.instId n%"InputElementRegExpOrTemplateTail" 0, L.X.instId n%"InputElementTemplateTail" 0,
    L.X.instId n%"InputElementHashbangOrRegExp" 0,
    allSome (fun nt => L.X.instId nt 0) triviaNames, L.X.instId n%"NumericLiteral" 0,
    allSome (fun nt => L.X.instId nt 0) EcmaParse.afterNumber with
  | some div, some regExp, some regExpOrTail, some tail, some hashbang, some trivia, some numeric,
    some afterNumber =>
    some { div, regExp, regExpOrTail, tail, hashbang, trivia, numeric, afterNumber }
  | _, _, _, _, _, _, _, _ => none

/-- The parser of the compiled grammars: a lexer, and the tables and productions of a syntactic
grammar. -/
def ofTables (L : Lexer) (X : Tables) (C : CG) : Option Parser :=
  let es := number 0 X.elems
  match lexIds L, tokElems L es with
  | some ids, some toks =>
    some {
      L, X, C, ids, toks
      words := .file Elem.word? es
      semis := semiElems es
      regExp := elemsOf n%"RegularExpressionLiteral" es
      tail := elemsOf n%"TemplateMiddle" es ++ elemsOf n%"TemplateTail" es
      checks := number 0 X.checks }
  | _, _ => none

variable (P : Parser)

/-- Does the source start with an instance of one of these nonterminals of the lexer? -/
def startsAny (L : Lexer) : List Nat → List Ch → Res Bool
  | [], _ => .ok false
  | g :: gs, cs =>
    match L.longest g [] cs with
    | .ok (some _) => .ok true
    | .ok none => startsAny L gs cs
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- Go to the next token. The goal symbol is `c` for the first input element and `g` for the ones
after it; the state of the token's match also answers for the nonterminals `others`. -/
def next (g : Nat) (others : List Nat) : Nat → Nat → List Ch → Bool → Res Next
  | 0, _, _, _ => .limit
  | _ + 1, _, [], nl => .ok (.fin nl)
  | f + 1, c, x :: cs, nl =>
    match P.L.longest c (P.ids.trivia ++ P.ids.numeric :: others) (x :: cs) with
    | .ok none => .ok (.bad (x :: cs))
    | .ok (some m) =>
      if P.ids.trivia.any m.st.has then
        next g others f g m.rest (nl || hasLineTerminator (x :: cs) m.st.i)
      else if m.st.has P.ids.numeric then
        match startsAny P.L P.ids.afterNumber m.rest with
        | .ok true => .ok (.bad (x :: cs))
        | .ok false => .ok (.tok nl (x :: cs) m)
        | .ambiguous => .ambiguous
        | .limit => .limit
      else .ok (.tok nl (x :: cs) m)
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- Fuel for going to the next token. -/
def nextFuel : Nat := 2 ^ 30

/-- Does the source go on with a sequence of tokens, the first of which is `x`? -/
def goesOn : List Ahead → Next → Res Bool
  | [], _ => .ok true
  | .noLineTerminator :: s, x =>
    match x with
    | .tok true _ _ => .ok false
    | _ => goesOn s x
  | .elem (.word w) :: s, x =>
    match x with
    | .tok _ src m =>
      if (Token.source src m.st.i).text = w then
        if s.isEmpty then .ok true
        else
          match P.next P.ids.div [] nextFuel P.ids.div m.rest false with
          | .ok x => goesOn s x
          | .ambiguous => .ambiguous
          | .limit => .limit
      else .ok false
    | _ => .ok false
  | .elem _ :: _, _ => .ok false

/-- Does the source go on with one of these sequences? -/
def goesOnAny : List (List Ahead) → Next → Res Bool
  | [], _ => .ok false
  | s :: ss, x =>
    match P.goesOn s x with
    | .ok true => .ok true
    | .ok false => goesOnAny ss x
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- The numbers, among the restrictions `cs`, of those that hold where the next token is `x`. -/
def holding (x : Next) : List (Nat × Check) → Res (List Nat)
  | [] => .ok []
  | (c, k) :: cs =>
    match holding x cs with
    | .ok held =>
      match k with
      | .noLineTerminator =>
        match P.goesOn [.noLineTerminator] x with
        | .ok b => .ok (if b then c :: held else held)
        | .ambiguous => .ambiguous
        | .limit => .limit
      | .lookahead must seqs =>
        match P.goesOnAny seqs x with
        | .ok b => .ok (if b == must then c :: held else held)
        | .ambiguous => .ambiguous
        | .limit => .limit
      | _ => .ok held
    | r => r

/-- The lexer's nonterminals for the tokens that |InputElementDiv| can read. -/
def divTokens : List Nat :=
  (P.toks.filter fun e => !(P.regExp.contains e.id || P.tail.contains e.id)).map (·.nt)

/-- What the source goes on with where it is `rest`, and the numbers of the restrictions that hold
there. `c` is the goal symbol of the first input element. -/
def look (c : Nat) (rest : List Ch) : Res (Next × List Nat) :=
  match P.next P.ids.div P.divTokens nextFuel c rest false with
  | .ok x =>
    match P.holding x P.checks with
    | .ok held => .ok (x, held)
    | .ambiguous => .ambiguous
    | .limit => .limit
  | .ambiguous => .ambiguous
  | .limit => .limit

/-- The elements of the grammar that the token at the start of `src` is, with their trees. `s` is the
lexer's state after it, which answers for the nonterminals of the elements `toks`. -/
def tokenTerms (toks : List TokElem) (src : List Ch) (s : St) : Tok :=
  let k := Token.source src s.i
  let text := k.text
  let leaf := .leaf k.start k.stop 0
  ⟨((P.words.list (textKey text)).filter fun e => decide (e.2 = .word text)).map (fun e => (e.1, leaf)) ++
    ((if text = [0x3B] then P.semis.map fun e => (e.1, leaf) else []) ++
      toks.filterMap fun e =>
        if text ∈ e.excluded then none
        else (s.result e.nt).map fun t => (e.id, Token.tokenTree t))⟩

/-- The elements that a semicolon inserted at `pos` is. -/
def semiTerms (doWhile : Bool) (pos : Nat) : Tok :=
  ⟨(P.semis.filter fun e => decide (e.2 = .doWhile) || (decide (e.2 = .free) && !doWhile)).map
    fun e => (e.1, .leaf pos pos 0)⟩

/-- Read one more token: `none` when it is not allowed. -/
def push (w : Work) (k : Token) (terms : Tok) : Option (Res Work) :=
  match P.look P.ids.div k.rest with
  | .ok (ahead, held) =>
    match w.st.feed P.C terms fun c _ => held.contains c with
    | none => none
    | some (.ok st) => some (.ok { st, ts := k :: w.ts, rest := k.rest, ahead })
    | some .ambiguous => some .ambiguous
    | some .limit => some .limit
  | .ambiguous => some .ambiguous
  | .limit => some .limit

/-- The tree of all the tokens as an instance of `A`. -/
def finish (A : Nat) (w : Work) : Option Raw :=
  match w.ts with
  | [] => P.X.empties.get? A
  | _ => w.st.result A

/-- The goal symbol of the first input element after the tokens so far, where `g` is that of the ones
after it. `start` tells whether the parse is for a |Script| or |Module|. -/
def firstGoalId (start : Bool) (w : Work) (g : Nat) : Nat :=
  if w.ts.isEmpty && start then P.ids.hashbang else g

/-- The next token of the source, under the goal symbol that the grammar asks for, with the elements
that its match answers for. -/
def nextToken (start : Bool) (w : Work) : Res Next × List TokElem :=
  let toks := P.toks.filter fun e => w.st.permits P.C e.id
  let read g := P.next g (toks.map (·.nt)) nextFuel (P.firstGoalId start w g) w.rest false
  (match P.regExp.any (w.st.permits P.C), P.tail.any (w.st.permits P.C) with
    | true, true => read P.ids.regExpOrTail
    | true, false => read P.ids.regExp
    | false, true => read P.ids.tail
    | false, false => .ok w.ahead, toks)

/-- Read the rest of the source, as an instance of `A`. -/
def loop (A : Nat) (start : Bool) : Nat → Work → Outcome
  | 0, _ => .limit
  | f + 1, w =>
    let r := P.nextToken start w
    match r.1 with
    | .ambiguous => .ambiguous
    | .limit => .limit
    | .ok (.bad src) => .syntaxError (Token.source src 0).start
    | .ok (.fin _) =>
      match P.finish A w with
      | some t => .tree w.ts.reverse t
      | none =>
        let pos := w.lastStop
        match P.push w (.semicolon false pos []) (P.semiTerms false pos) with
        | some (.ok w') =>
          match P.finish A w' with
          | some t => .tree w'.ts.reverse t
          | none => .syntaxError pos
        | some .ambiguous => .ambiguous
        | some .limit => .limit
        | none => .syntaxError pos
    | .ok (.tok nl src m) =>
      let k := Token.source src m.st.i
      match P.push w k (P.tokenTerms r.2 src m.st) with
      | some (.ok w') => loop A start f w'
      | some .ambiguous => .ambiguous
      | some .limit => .limit
      | none =>
        let anywhere := nl || decide (k.text = [0x7D])
        if anywhere || decide (w.ts.head?.map Token.text = some [0x29]) then
          let pos := w.lastStop
          match P.push w (.semicolon (!anywhere) pos src) (P.semiTerms (!anywhere) pos) with
          | some (.ok w') => loop A start f w'
          | some .ambiguous => .ambiguous
          | some .limit => .limit
          | none => .syntaxError k.start
        else .syntaxError k.start

/-- Is a parse for `nt` one of a whole |Script| or |Module|? -/
def startsScript (nt : Name) : Bool := Nat.beq nt n%"Script" || Nat.beq nt n%"Module"

/-- The start of a parse of `src` as an instance of `A`. `c` is the goal symbol of the first input
element, for the restrictions there. -/
def start? (A c : Nat) (src : List Ch) : Res Work :=
  match P.look c src with
  | .ambiguous => .ambiguous
  | .limit => .limit
  | .ok (ahead, held) =>
    match St.init P.C [A] fun c _ => held.contains c with
    | .ambiguous => .ambiguous
    | .limit => .limit
    | .ok st => .ok { st, ts := [], rest := src, ahead }

/-- Parse the source `src` as an instance of `nt` with the parameters `mask`. `none` when the
grammar has no such goal. -/
def run (nt : Name) (mask : Nat) (src : List Ch) : Option Outcome :=
  match P.X.instId nt mask with
  | none => none
  | some A =>
    some <| match P.start? A (if startsScript nt then P.ids.hashbang else P.ids.div) src with
      | .ambiguous => .ambiguous
      | .limit => .limit
      | .ok w => P.loop A (startsScript nt) (2 * src.length + 2) w

end Parser
end EcmaParse
