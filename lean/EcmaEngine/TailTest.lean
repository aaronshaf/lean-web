import EcmaEngine.ShortcutCorrect

/-!
# Calls in tail position, both ways

The kernel asks about calls in function bodies of each form that a rule has (§15.10.2): once with `Ecma.Machine.isInTailPosition`, and once with the steps of ES2026 alone.
-/

namespace EcmaEngine.TailTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect

abbrev N : Model := model .v8

/-- A node with a number, an alternative and children, in strict mode code. -/
def node (i : Nat) (alt : Name) (kids : List ParseNode) (covers : List ParseNode := []) : ParseNode := .node i alt 0 true 0 0 kids covers

def term : ParseNode := .term 0 0

/-- The call with a number: `f()`. -/
def call (i : Nat) : ParseNode := node i n%"CallExpression.1" [node 0 n%"CoverCallExpressionAndAsyncArrowHead.1" []]

/-- An expression as an |Expression|. -/
def expression (e : ParseNode) : ParseNode := node 0 n%"Expression.1" [e]

/-- `e;` -/
def alone (e : ParseNode) : ParseNode := node 0 n%"StatementListItem.1" [node 0 n%"Statement.4" [node 0 n%"ExpressionStatement.1" [expression e, term]]]

/-- `return e;` -/
def returns (e : ParseNode) : ParseNode := node 0 n%"Statement.9" [node 0 n%"ReturnStatement.2" [term, expression e, term]]

def item (s : ParseNode) : ParseNode := node 0 n%"StatementListItem.1" [s]

/-- Some statements, the last one first. -/
def list : ParseNode → List ParseNode → ParseNode
  | first, [] => node 0 n%"StatementList.1" [first]
  | last, s :: ss => node 0 n%"StatementList.2" [list s ss, last]

/-- A function body with a list of statements. Its number is its own, for the steps ask what it is in. -/
def body (l : ParseNode) : ParseNode := node 100 n%"FunctionBody.1" [node 0 n%"FunctionStatementList.1" [l]]

/-- The bodies, each with its calls and whether they are in tail position. -/
def bodies : List (ParseNode × List (Nat × Bool)) :=
  [ -- `f(); return g();`
    (body (list (item (returns (call 2))) [alone (call 1)]), [(1, false), (2, true)]),
    -- `if (f()) return g(); h();`
    (body (list (alone (call 3)) [item (node 0 n%"Statement.5" [node 0 n%"IfStatement.2" [term, term, expression (call 1), term, returns (call 2)]])]),
      [(1, false), (2, true), (3, false)]),
    -- `return f() ? g() : (h());`
    (body (list (item (returns (node 0 n%"ConditionalExpression.2" [call 1, term, call 2, term,
      node 0 n%"PrimaryExpression.13" [node 0 n%"CoverParenthesizedExpressionAndArrowParameterList.1" [term, expression (call 3), term]
        [node 0 n%"ParenthesizedExpression.1" [term, expression (call 3), term]]]]))) []), [(1, false), (2, true), (3, true)]),
    -- `try { return f(); } catch { return g(); }`
    (body (list (item (node 0 n%"Statement.13" [node 0 n%"TryStatement.1" [term, node 0 n%"Block.1" [term, list (item (returns (call 1))) [], term],
      node 0 n%"Catch.2" [term, node 0 n%"Block.1" [term, list (item (returns (call 2))) [], term]]]])) []), [(1, false), (2, true)]),
    -- `switch (f()) { default: return g(); case h(): }`
    (body (list (item (node 0 n%"Statement.6" [node 0 n%"BreakableStatement.2" [node 0 n%"SwitchStatement.1" [term, term, expression (call 1), term,
      node 0 n%"CaseBlock.2" [term, .absent, node 0 n%"DefaultClause.1" [term, term, list (item (returns (call 2))) []],
        node 0 n%"CaseClauses.1" [node 0 n%"CaseClause.1" [term, expression (call 3), term, .absent]], term]]]])) []), [(1, false), (2, true), (3, false)]),
    -- `return f();` in a generator
    (node 0 n%"GeneratorBody.1" [body (list (item (returns (call 1))) [])], [(1, false)]) ]

/-- What is asked about a call in a body, with the function and with the steps: the two answers, and how many steps the second takes. -/
def ask (P : Machine.Program) (whole : ParseNode) (i : Nat) : Option (Bool × Bool × Nat) :=
  match N.alloc N.empty n%"Source Text" [(n%"Root", .node 0 whole)] with
  | (t, σ) => match isInTailPosition P σ t (call i),
      run 4000 P.plain KernelTest.host ⟨[.alg n%"IsInTailPosition" 0 (initialLocals [.node t (call i)] 3) 0], [], 0, σ, (), 0⟩ [] with
    | some b, .done (.bool c) d _ => some (b, c, d.steps)
    | _, _ => none

/-- spec 011 FR4, FR14 (§15.10.1, §15.10.2): the kernel gets the same answers both ways. -/
theorem tails_both_ways : bodies.all (fun (whole, calls) => calls.all fun (i, b) => match ask Es2026 whole i with
    | some (c, d, steps) => b == c && b == d && Nat.ble 8 steps
    | none => false) = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13 (§15.10.2): a function that asks the last statement of a list alone has another answer than the steps, for `if (f()) return g(); h();`. -/
theorem not_the_last_statement_alone : ∃ first last i, (ask Es2026 (body (list last [first])) i).map (·.2.1) = some true ∧
    saysOf Es2026 i 100 n%"HasCallInTailPosition" true last = some false :=
  ⟨item (node 0 n%"Statement.5" [node 0 n%"IfStatement.2" [term, term, expression (call 1), term, returns (call 2)]]), alone (call 3), 2,
    by decide +kernel, by decide +kernel⟩

end EcmaEngine.TailTest
