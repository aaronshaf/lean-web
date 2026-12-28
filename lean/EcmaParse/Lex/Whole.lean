import EcmaParse.Lex.Lexer

/-!
# A whole text as an instance of a nonterminal

Algorithms also parse texts that are not source text: a numeric string (§7.1.4.1.1), a time zone
offset (§21.4.1.33.1), a pattern (§22.2.3.4). The whole text has to be an instance of the goal symbol.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Lexer

/-- The parse tree of the text `cs` as an instance of `nt` with the parameters `mask`, or that there is
none. The outer `none` when the compiled grammar has no such goal. -/
def whole (L : Lexer) (nt : Name) (mask : Nat) (cs : List Ch) : Option (Res (Option Raw)) :=
  match L.X.instId nt mask with
  | none => none
  | some A =>
    some <| match cs with
      | [] => .ok (L.X.empties.get? A)
      | cs =>
        match L.exactly [A] cs cs.length with
        | .ok (some s) => .ok (s.result A)
        | .ok none => .ok none
        | .ambiguous => .ambiguous
        | .limit => .limit

end Lexer
end EcmaParse
