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

/-- What the token `k` is, among the elements that may come next in the state `s`. -/
def termsOf (s : St) : Token → Res Tok
  | .semicolon doWhile pos _ => .ok (P.semiTerms doWhile pos)
  | .source src n =>
    let toks := P.toks.filter fun e => s.permits P.C e.id
    match P.L.exactly (toks.map (·.nt)) src n with
    -- no token of the lexical grammar that is expected here: it can only be a fixed text
    | .ok none => .ok (P.tokenTerms [] src { s with i := n })
    | .ok (some m) => .ok (P.tokenTerms toks src m)
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- Read the tokens `ks`: the parse after them, or `none` when one of them is not allowed. -/
def readTokens : (ks : List Token) → Work → Res (Option Work)
  | [], w => .ok (some w)
  | k :: ks, w =>
    match P.termsOf w.st k with
    | .ok terms =>
      match P.push w k terms with
      | none => .ok none
      | some (.ok w') => readTokens ks w'
      | some .ambiguous => .ambiguous
      | some .limit => .limit
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- The parse tree of the tokens `ts` as an instance of `nt` with the parameters `mask`, or that there is
none. `src` is the source after the token before them, and `c` the goal symbol of its first input
element, for restrictions. The outer `none` when the compiled grammar has no such goal. -/
def again (nt : Name) (mask : Nat) (c : Lexer.Goal) (src : List Ch) (ts : List Token) :
    Option (Res (Option Raw)) :=
  match P.X.instId nt mask with
  | none => none
  | some A =>
    some <| match P.start? A c src with
      | .ambiguous => .ambiguous
      | .limit => .limit
      | .ok w =>
        match P.readTokens ts w with
        | .ambiguous => .ambiguous
        | .limit => .limit
        | .ok none => .ok none
        | .ok (some w) => .ok (P.finish A w)

end Parser
end EcmaParse
