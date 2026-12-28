import EcmaParse.Syntax.Parser

/-!
# Parsing tokens again

For a cover grammar, “the sequence of tokens originally matched by _P_ is parsed again using _N_ as
the goal symbol” (§5.1.4). The tokens are fixed, inserted semicolons included, so there are no goal
symbols to choose and nothing to insert; restrictions look at the source around the tokens, as they
did the first time.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Parser
variable (P : Parser)

/-- What the token `k` is, among the elements that may come next in the state `s`; `none` when it is
none of them. -/
def termsOf (s : St) : Token → Res (Option Tok)
  | .semicolon doWhile pos _ => .ok (some (P.semiTerms doWhile pos))
  | .source src n =>
    let toks := P.toks.filter fun e => s.permits P.C e.id
    match P.L.exactly (toks.map (·.nt)) src n with
    -- no token of the lexical grammar is expected here: it can only be a fixed text
    | .ok none => .ok (some (P.tokenTerms [] src { s with i := n }))
    | .ok (some m) => .ok (some (P.tokenTerms toks src m))
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- Read the tokens `ts` from the state `s`: the state after them, or `none` when one of them is not
allowed. -/
def readTokens : List Token → St → Res (Option St)
  | [], s => .ok (some s)
  | k :: ts, s =>
    match P.termsOf s k with
    | .ok none => .ok none
    | .ok (some terms) =>
      match P.look P.ids.div k.rest with
      | .ok (_, held) =>
        match s.feed P.C terms fun c _ => held.contains c with
        | none => .ok none
        | some (.ok s') => readTokens ts s'
        | some .ambiguous => .ambiguous
        | some .limit => .limit
      | .ambiguous => .ambiguous
      | .limit => .limit
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- The parse tree of the tokens `ts` as an instance of `nt` with the parameters `mask`. `src` is the
source after the token before them, and `c` the goal symbol of its first input element. The outer
`none` when the compiled grammar has no such goal. -/
def again (nt : Name) (mask c : Nat) (src : List Ch) (ts : List Token) :
    Option (Res (Option Raw)) :=
  match P.X.instId nt mask with
  | none => none
  | some A =>
    some <| match ts with
    | [] => .ok (P.X.empties.get? A)
    | ts =>
      match P.look c src with
      | .ok (_, held) =>
        match St.init P.C [A] fun c _ => held.contains c with
        | .ok s =>
          match P.readTokens ts s with
          | .ok none => .ok none
          | .ok (some s) => .ok (s.result A)
          | .ambiguous => .ambiguous
          | .limit => .limit
        | .ambiguous => .ambiguous
        | .limit => .limit
      | .ambiguous => .ambiguous
      | .limit => .limit

end Parser
end EcmaParse
