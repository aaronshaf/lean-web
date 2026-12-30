import Shaders.Wgsl.Gen.Grammar
import Shaders.Wgsl.Gen.Names

/-!
# A module as it is written

What the tree of a module says without its signs and its abbreviations (WGSL §2 to §13): directives, declarations, statements, attributes
and expressions, each with its place. Nothing is resolved here: `a.b` and `f(x)` are what they are written as.
-/

namespace Shaders.Wgsl

/-- Where something begins: how many code points of the text are before it. -/
abbrev Place := Nat

/-- A name at its place. -/
structure Name where
  text : String
  place : Place
deriving DecidableEq, Repr, Inhabited

/-- An expression (§8). -/
inductive Expr where
  /-- A literal, with the token that it is (§3.5). -/
  | literal (place : Place) (token : Token) (text : String)
  /-- An identifier, with its template list if there is one: `x`, `vec2<f32>`. -/
  | name (is : Name) (template : Option (List Expr))
  /-- `f(e1, e2)`, `vec2<f32>(e)`. -/
  | call (callee : Name) (template : Option (List Expr)) (arguments : List Expr)
  | paren (place : Place) (inside : Expr)
  | unary (place : Place) (operator : String) (operand : Expr)
  /-- The place is that of the operator. -/
  | binary (place : Place) (operator : String) (left right : Expr)
  /-- `e.x`, where `x` is the name of a member or a swizzle name. -/
  | dot (base : Expr) (name : Name)
  | index (place : Place) (base index : Expr)
deriving Repr, Inhabited

/-- Where an expression is. -/
def Expr.place : Expr → Place
  | literal place _ _ | paren place _ | unary place _ _ | binary place _ _ _ | index place _ _ => place
  | name is _ | call is _ _ => is.place
  | dot base _ => base.place

/-- An attribute (§12). Its parameters are expressions, or names that mean something in this place only. -/
structure Attribute where
  /-- None if the text has no attribute of this name. -/
  name : Option AttributeName
  place : Place
  arguments : List Expr
  names : List Name
  /-- Whether it has parentheses, which can be empty behind a name that the text does not know. -/
  hasParens : Bool := false
deriving Repr, Inhabited

/-- What a declaration of a variable or a value begins with (§7). -/
inductive Keyword where
  | const
  | override
  | «let»
  /-- `var<storage, read_write>`, with what is in its template list. -/
  | var (template : Option (List Expr))
deriving Repr, Inhabited

/-- A declaration of a variable or a value (§7). -/
structure Binding where
  attributes : List Attribute
  keyword : Keyword
  name : Name
  type : Option Expr
  initializer : Option Expr
deriving Repr, Inhabited

mutual
/-- A statement (§9). -/
inductive Stmt where
  | empty
  | «return» (place : Place) (value : Option Expr)
  /-- An `if` with what follows its `else`: another `if`, or a compound statement. -/
  | «if» (attributes : List Attribute) (place : Place) (condition : Expr) (body : Block) (otherwise : Option Stmt)
  | switch (attributes : List Attribute) (place : Place) (selector : Expr) (bodyAttributes : List Attribute) (clauses : List Clause)
  | loop (attributes : List Attribute) (place : Place) (body : Block) (continuing : Option Continuing)
  | «for» (attributes : List Attribute) (place : Place) (initializer : Option Stmt) (condition : Option Expr) (update : Option Stmt)
    (body : Block)
  | «while» (attributes : List Attribute) (place : Place) (condition : Expr) (body : Block)
  /-- `f(x);`, as the expression `f(x)`. -/
  | call (is : Expr)
  | declare (is : Binding)
  | «break» (place : Place)
  | «continue» (place : Place)
  | discard (place : Place)
  /-- `x = e;`, and `x += e;` with the operator `+=`. -/
  | assign (place : Place) (left : Expr) (operator : String) (right : Expr)
  /-- `_ = e;` -/
  | phony (place : Place) (right : Expr)
  | increment (place : Place) (left : Expr)
  | decrement (place : Place) (left : Expr)
  | compound (is : Block)
  | assert (place : Place) (condition : Expr)

/-- Statements in braces, with the attributes in front of them. -/
inductive Block where
  | mk (attributes : List Attribute) (place : Place) (statements : List Stmt)

/-- A clause of a `switch`, with its selectors: `none` is `default`. -/
inductive Clause where
  | mk (place : Place) (selectors : List (Option Expr)) (body : Block)

/-- What a loop does at the end of each iteration, with the condition of its `break if`. -/
inductive Continuing where
  | mk (place : Place) (body : Block) (breakIf : Option Expr)
end

instance : Inhabited Stmt := ⟨.empty⟩
instance : Inhabited Block := ⟨.mk [] 0 []⟩

/-- A parameter of a function, or a member of a structure. -/
structure Field where
  attributes : List Attribute
  name : Name
  type : Expr
deriving Repr, Inhabited

structure FunctionDeclaration where
  attributes : List Attribute
  name : Name
  parameters : List Field
  returnAttributes : List Attribute
  returns : Option Expr
  body : Block

/-- A declaration at module scope (§5), or an assertion there. -/
inductive Declaration where
  | binding (is : Binding)
  | alias (name : Name) (type : Expr)
  | struct (name : Name) (members : List Field)
  | function (is : FunctionDeclaration)
  | assert (place : Place) (condition : Expr)

/-- A directive (§4). -/
inductive Directive where
  | enable (place : Place) (extensions : List Name)
  | requires (place : Place) (extensions : List Name)
  /-- With the severity, and the parts of the rule's name: `derivative_uniformity`, `a.b`. -/
  | diagnostic (place : Place) (severity : Name) (rule : List Name)

/-- A module (§2). -/
structure Module where
  directives : List Directive
  declarations : List Declaration

end Shaders.Wgsl
