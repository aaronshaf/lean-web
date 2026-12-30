import Shaders.Wgsl.Abstract
import Shaders.Wgsl.Check.Names
import Shaders.Wgsl.Gen.ExamplesTest

/-!
# Tests of what a tree is read as

A module is written out again from its parts, and has to have the tokens that it had, each at its place, but for those that say nothing: a comma behind the last one of
a list, a colon behind the selectors of a `case`, the `case` before a `default` that is alone, and a semicolon that ends nothing.
-/

namespace Shaders.Test.Wgsl.Abstract

open Shaders.Wgsl Shaders.Syntax

/-! ## Writing a module out -/

/-- A token, with its place if the module still knows it. -/
abbrev Written := String × Option Place

instance : Coe String Written := ⟨(·, none)⟩

def at_ (text : String) (place : Place) : Written := (text, some place)
def ofName (n : Name) : Written := (n.text, some n.place)

/-- Tokens, with a sign between each two of some. -/
def separated (sign : String) : List (List Written) → List Written
  | [] => []
  | [one] => one
  | one :: rest => one ++ (sign : Written) :: separated sign rest

def between (first last : Written) (all : List Written) : List Written := [first] ++ all ++ [last]

mutual
def ofExpr : Expr → List Written
  | .literal place _ text => [at_ text place]
  | .name is template => ofName is :: ofTemplate template
  | .call callee template arguments => ofName callee :: ofTemplate template ++ between "(" ")" (separated "," (ofExprs arguments))
  | .paren place inside => between (at_ "(" place) ")" (ofExpr inside)
  | .unary place operator operand => at_ operator place :: ofExpr operand
  | .binary place operator left right => ofExpr left ++ at_ operator place :: ofExpr right
  | .dot base name => ofExpr base ++ [("." : Written), ofName name]
  | .index place base index => ofExpr base ++ between (at_ "[" place) "]" (ofExpr index)
termination_by e => sizeOf e

def ofTemplate : Option (List Expr) → List Written
  | none => []
  | some all => between "<" ">" (separated "," (ofExprs all))
termination_by t => sizeOf t

def ofExprs : List Expr → List (List Written)
  | [] => []
  | e :: rest => ofExpr e :: ofExprs rest
termination_by all => sizeOf all
end

def ofNames (sign : String) (all : List Name) : List Written := separated sign (all.map ([ofName ·]))

/-- An attribute: the names of a rule for diagnostics have points between them. -/
def ofAttribute (a : Attribute) : List Written :=
  let (name, names) : Written × List Name := match a.name, a.names with
    | some n, names => (n.name, names)
    | none, n :: names => (ofName n, names)
    | none, [] => ("", [])
  let parts := match a.name, names with
    | some .diagnostic, severity :: rule => [[ofName severity], ofNames "." rule]
    | _, names => names.map ([ofName ·]) ++ ofExprs a.arguments
  at_ "@" a.place :: name :: if a.hasParens then between "(" ")" (separated "," parts) else []

def ofAttributes (all : List Attribute) : List Written := all.flatMap ofAttribute

/-- `: T`, if there is one. -/
def ofType (type : Option Expr) : List Written := match type with
  | some t => (":" : Written) :: ofExpr t
  | none => []

def ofBinding (b : Binding) : List Written :=
  let keyword : List Written := match b.keyword with
    | .const => ["const"]
    | .override => ["override"]
    | .«let» => ["let"]
    | .var template => ("var" : Written) :: ofTemplate template
  ofAttributes b.attributes ++ keyword ++ ofName b.name :: ofType b.type ++ match b.initializer with
    | some e => ("=" : Written) :: ofExpr e
    | none => []

mutual
/-- A statement without the semicolon at its end, and whether it has one. -/
def ofStmt : Stmt → List Written × Bool
  | .empty => ([], false)
  | .«return» place none => ([at_ "return" place], true)
  | .«return» place (some e) => (at_ "return" place :: ofExpr e, true)
  | .«if» attributes place condition body otherwise =>
    (ofAttributes attributes ++ at_ "if" place :: ofExpr condition ++ ofBlock body ++ ofElse otherwise, false)
  | .switch attributes place selector bodyAttributes clauses =>
    (ofAttributes attributes ++ at_ "switch" place :: ofExpr selector ++ ofAttributes bodyAttributes ++ between "{" "}" (ofClauses clauses), false)
  | .loop attributes place (.mk bodyAttributes start statements) continuing =>
    (ofAttributes attributes ++ at_ "loop" place :: ofAttributes bodyAttributes ++ between (at_ "{" start) "}" (ofStmts statements ++ ofContinuing continuing), false)
  | .«for» attributes place initializer condition update body =>
    let header := ofPart initializer ++ (";" : Written) :: (condition.map ofExpr).getD [] ++ (";" : Written) :: ofPart update
    (ofAttributes attributes ++ at_ "for" place :: between "(" ")" header ++ ofBlock body, false)
  | .«while» attributes place condition body => (ofAttributes attributes ++ at_ "while" place :: ofExpr condition ++ ofBlock body, false)
  | .call e => (ofExpr e, true)
  | .declare b => (ofBinding b, true)
  | .«break» place => ([at_ "break" place], true)
  | .«continue» place => ([at_ "continue" place], true)
  | .discard place => ([at_ "discard" place], true)
  | .assign place left operator right => (ofExpr left ++ at_ operator place :: ofExpr right, true)
  | .phony place right => (("_" : Written) :: at_ "=" place :: ofExpr right, true)
  | .increment place left => (ofExpr left ++ [at_ "++" place], true)
  | .decrement place left => (ofExpr left ++ [at_ "--" place], true)
  | .compound body => (ofBlock body, false)
  | .assert place condition => (at_ "const_assert" place :: ofExpr condition, true)

/-- What stands in the header of a `for`. -/
def ofPart : Option Stmt → List Written
  | none => []
  | some s => (ofStmt s).1

def ofElse : Option Stmt → List Written
  | none => []
  | some s => ("else" : Written) :: (ofStmt s).1

def ofStmts : List Stmt → List Written
  | [] => []
  | s :: rest => (ofStmt s).1 ++ (if (ofStmt s).2 then [(";" : Written)] else []) ++ ofStmts rest

def ofBlock : Block → List Written
  | .mk attributes place statements => ofAttributes attributes ++ between (at_ "{" place) "}" (ofStmts statements)

/-- A clause; one that is only `default` can stand there without `case`. -/
def ofClauses : List Clause → List Written
  | [] => []
  | .mk place selectors body :: rest =>
    let head := match selectors with
      | [none] => [at_ "default" place]
      | all => at_ "case" place :: separated "," (all.map fun | some e => ofExpr e | none => [("default" : Written)])
    head ++ ofBlock body ++ ofClauses rest

def ofContinuing : Option Continuing → List Written
  | none => []
  | some (.mk place (.mk attributes _ statements) breakIf) =>
    let last := match breakIf with
      | some e => ("break" : Written) :: ("if" : Written) :: ofExpr e ++ [(";" : Written)]
      | none => []
    ("continuing" : Written) :: ofAttributes attributes ++ between (at_ "{" place) "}" (ofStmts statements ++ last)
end

def ofField (f : Field) : List Written := ofAttributes f.attributes ++ ofName f.name :: (":" : Written) :: ofExpr f.type

def ofDeclaration : Declaration → List Written
  | .binding is => ofBinding is ++ [(";" : Written)]
  | .alias name type => ("alias" : Written) :: ofName name :: ("=" : Written) :: ofExpr type ++ [(";" : Written)]
  | .struct name members => ("struct" : Written) :: ofName name :: between "{" "}" (separated "," (members.map ofField))
  | .function f =>
    let returns := match f.returns with
      | some t => ("->" : Written) :: ofAttributes f.returnAttributes ++ ofExpr t
      | none => []
    ofAttributes f.attributes ++ ("fn" : Written) :: ofName f.name :: between "(" ")" (separated "," (f.parameters.map ofField)) ++ returns ++ ofBlock f.body
  | .assert place condition => at_ "const_assert" place :: ofExpr condition ++ [(";" : Written)]

def ofDirective : Directive → List Written
  | .enable place names => between (at_ "enable" place) ";" (ofNames "," names)
  | .requires place names => between (at_ "requires" place) ";" (ofNames "," names)
  | .diagnostic place severity rule =>
    between (at_ "diagnostic" place) ";" (between "(" ")" (ofName severity :: ("," : Written) :: ofNames "." rule))

def ofModule (m : Module) : List Written := m.directives.flatMap ofDirective ++ m.declarations.flatMap ofDeclaration

/-! ## What a module had -/

/-- The tokens of a text without those that say nothing. `parens` is how many parentheses are open, for in the header of a `for` every semicolon counts, `isSelector` says
that the token is behind a `case`, and `last` is what stands before. Where a `case` says nothing, the `default` behind it has its place, which is that of the clause. -/
def withoutSilent (parens : Nat) (isSelector : Bool) (last : String) : List (String × Place) → List (String × Place)
  | [] => []
  | ("case", place) :: ("default", place') :: rest =>
    if (rest.head?.map (·.1)).getD "" ∈ ["{", ":", "@"] then ("default", place) :: withoutSilent parens true "default" rest
    else ("case", place) :: ("default", place') :: withoutSilent parens true "default" rest
  | (text, place) :: rest =>
    let next := (rest.head?.map (·.1)).getD ""
    let isSilent : Bool := match text with
      | "," => next ∈ [")", ">", "}", ";", "{"] ∨ isSelector ∧ next ∈ [":", "@"]
      | ":" => next = "{" ∨ next = "@"
      | ";" => parens = 0 ∧ last ∈ ["", "{", "}", ";"]
      | _ => false
    let parens := if text = "(" then parens + 1 else if text = ")" then parens - 1 else parens
    let rest := withoutSilent parens (text = "case" ∨ isSelector ∧ text ∉ ["{", "@"]) (if isSilent then last else text) rest
    if isSilent then rest else (text, place) :: rest

/-- Whether a module has its own tokens at their own places when it is written out from its parts, and `none` if it is none. -/
def goesAround (text : String) : Option Bool := match parse text with
  | .error _ => none
  | .ok tree => some ((abstract tree).any fun m =>
      let own := withoutSilent 0 false "" (tree.leaves.map fun (_, text, place) => (text, place))
      let written := ofModule m
      written.map (·.1) = own.map (·.1) ∧ (written.zip own).all fun ((_, found), (_, place)) => found.all (· = place))

/-- An example of the text as a module: statements are put into a function, and a type behind an `alias`. -/
def asModule (e : Gen.Example) : String :=
  let inFunction := "fn f() {\n" ++ e.code ++ "\n}"
  match e.scope with
  | some "function" => inFunction
  | some "type" => "alias T = " ++ e.code ++ "\n;"
  | some _ => e.code
  | none => if (parse e.code).isOk then e.code else inFunction

/-- Every form that the grammar has, in as few modules as it takes. -/
def forms : List String := [
    "enable f16, subgroups,; requires a, b; diagnostic(off, a.b); diagnostic(error, a,);; const a = 1;; const_assert a == 1; override b: i32; @id(3) override c = 2u;",
    "alias T = array<vec2<f32>, 3,>; struct S { @align(16) @size(32) a: T, b: i32, }; struct R { a: i32 } var<private> x: S; @group(0) @binding(1) var t: sampler;",
    "@must_use fn f(@location(0) @interpolate(flat, first) a: i32, @builtin(position) b: vec4f,) -> @location(1) @invariant vec4<f32> { return b; } fn g() {}",
    "fn f() @diagnostic(off, a.b) { ; { ; } let a = -b.c[1][2].d * !e + (~f / *g) - &h; let i: T = f(1, 2,); var<function> j: i32; var k = array<i32, 2>(1, 2); const l = 3; }",
    "fn f() { a = 1; *b.c += 2; (d)[1] <<= 3; _ = e; f++; g[0]--; h(); i<j>(k); return; discard; const_assert a < b; const_assert a < b && c > d; }",
    "fn f() { if a {} if b {} else {} if c {} else if d {} else if e { return 1; } else { f(); } @diagnostic(off, x) if g { let a = 1; } }",
    "fn f() { switch a { case 1: {} case 2, 3, {} case 4, default { break; } } switch (b) @diagnostic(off, x) { default: {} } @diagnostic(off, y) switch c { default {} } switch d { case default {} case default: @diagnostic(off, x) {} case 1, default, @diagnostic(off, x) {} } }",
    "fn f() { loop {} loop { a(); continuing {} } loop @diagnostic(off, x) { continue; continuing @diagnostic(off, y) { b(); break if c; } } @diagnostic(off, z) loop { break; } }",
    "fn f() { for (;;) {} for (a = 1; ; ) {} for (; b; ) {} for (;; c++) {} for (var d = 1; d < 2; d++) {} for (e(); ; f()) {} @diagnostic(off, x) for (;;) @diagnostic(off, y) {} }",
    "fn f() { while a {} @diagnostic(off, x) while a < b @diagnostic(off, y) { continue; } } @fragment fn g() {} @compute @workgroup_size(1, 2, 3) fn h() {} @vertex fn i() {} @foo@foo(1, 2) @foo() @foo fn j() {}",
    "fn f() { let a = b | c | d; let e = f & g; let h = i ^ j; let k = l << m; let n = o >> p; let q = r <= s; let t = u != v; let w = x || y || z; let aa = b % c; let d = e == f; let h = 0x1p3 + 1.5h; }"
  ]

/-- spec 067 FR1: nothing of a module is lost, and everything has its place: every form of the grammar and every example of the text goes around. -/
def modules_go_around : Bool :=
  forms.all (goesAround · = some true) ∧ Gen.examples.all fun e => goesAround (asModule e) ≠ some false

#guard modules_go_around

/-- spec 067 FR1: what a sign belongs to is what the grammar says, not the order in which it is read. -/
def signs_bind_as_the_grammar_says : Bool :=
  let shape (text : String) : Option String := match parse s!"const a = {text};" with
    | .ok tree => match abstract tree with
      | some ⟨[], [.binding { initializer := some e, .. }]⟩ => some (shapeOf e)
      | _ => none
    | .error _ => none
  [ ("a - b - c", "((a - b) - c)"), ("a + b * c", "(a + (b * c))"), ("a * b + c", "((a * b) + c)"), ("-a.b[c]", "(- ((a . b) [ c))"), ("*a.b", "(* (a . b))"),
    ("- -a", "(- (- a))"), ("a--b", "(a - (- b))"), ("a < b + c", "(a < (b + c))"), ("a || b < c || d", "((a || (b < c)) || d)"), ("a | b | c", "((a | b) | c)"),
    ("a - (b - c)", "(a - (b - c))"), ("a / b % c * d", "(((a / b) % c) * d)") ].all fun (text, is) => shape text = some is
where
  shapeOf : Expr → String
    | .name is _ => is.text
    | .paren _ e => shapeOf e
    | .unary _ op e => s!"({op} {shapeOf e})"
    | .binary _ op a b => s!"({shapeOf a} {op} {shapeOf b})"
    | .dot e name => s!"({shapeOf e} . {name.text})"
    | .index _ a b => s!"({shapeOf a} [ {shapeOf b})"
    | _ => "?"

#guard signs_bind_as_the_grammar_says

/-! ## Names (§5) -/

/-- Declarations, and the names in them that they do not declare themselves around the place. -/
def mentions : List (String × List String) := [
    ("const a: T = b + c.d;", ["T", "b", "c"]), ("@id(n) override a = b;", ["n", "b"]), ("var<private> a: array<i32, n>;", ["private", "array", "i32", "n"]),
    ("alias A = vec2<B>;", ["vec2", "B"]), ("struct S { @size(n) a: T, b: U }", ["n", "T", "U"]), ("const_assert a < b;", ["a", "b"]),
    ("fn f(a: T) -> U { return a + b; }", ["T", "U", "b"]), ("@compute @workgroup_size(x, y) fn f() {}", ["x", "y"]), ("fn f() { f(); }", ["f"]),
    -- A declaration is in scope behind itself, to the end of its block.
    ("fn f() { let a = a; _ = a; }", ["a"]), ("fn f() { let a = b; let b = a; }", ["b"]), ("fn f() { { let a = 1; _ = a; } _ = a; }", ["a"]),
    ("fn f() { for (var i = n; i < m; i++) { i += k; } }", ["n", "m", "k"]), ("fn f() { for (var i = 1; ; ) {} _ = i; }", ["i"]),
    ("fn f() { for (var i = 1; ; g(i)) { let g = 1; } }", ["g"]), ("fn f() { while a { let a = 1; _ = a; } }", ["a"]),
    ("fn f() { loop { let a = 1; continuing { let b = a; break if b > c; } } }", ["c"]), ("fn f() { loop { continuing { let b = 1; } } _ = b; }", ["b"]),
    ("fn f() { switch x { case y: { let z = 1; _ = z; } default { _ = z; } } }", ["x", "y", "z"]),
    ("fn f() { if a { let b = 1; } else if b {} else { _ = c; } }", ["a", "b", "c"]), ("fn f() { @diagnostic(off, q) if true {} }", []), ("fn f() { @size(a) if true { @size(b) loop { break; } } }", ["a", "b"]),
    ("fn f() @size(a) { @size(b) for (;;) @size(c) {} @size(d) while x {} @size(e) switch y @size(g) { default {} } }", ["a", "b", "c", "d", "x", "e", "y", "g"]),
    ("fn f() { var<function> a = array<T, n>(b); a[c].d += e; g(h, *i); }", ["function", "array", "T", "n", "b", "c", "e", "g", "h", "i"])
  ]

/-- spec 067 FR1: the names that a declaration needs are those that nothing in it declares where they stand, for “module scope declarations” can be in any order. -/
def names_are_found : Bool := mentions.all fun (text, names) => match parse text with
  | .ok tree => match abstract tree with
    | some ⟨[], [d]⟩ => d.mentions.all names.contains ∧ names.all d.mentions.contains
    | _ => false
  | .error _ => false

#guard names_are_found

end Shaders.Test.Wgsl.Abstract
