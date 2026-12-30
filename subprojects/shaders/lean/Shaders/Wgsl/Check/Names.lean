import Shaders.Wgsl.Module

/-!
# Which names something mentions

The identifiers in a part of a module that its own declarations do not resolve (WGSL §5). They say which declarations at module scope one needs, and
which declarations of a loop its `continuing` uses.
-/

namespace Shaders.Wgsl

mutual
/-- The identifiers of an expression. Names of members and swizzle names are none. -/
def Expr.mentions : Expr → List String
  | .literal .. => []
  | .name is none => [is.text]
  | .name is (some all) => is.text :: mentionsAll all
  | .call callee none arguments => callee.text :: mentionsAll arguments
  | .call callee (some all) arguments => callee.text :: (mentionsAll all ++ mentionsAll arguments)
  | .paren _ e | .unary _ _ e | .dot e _ => e.mentions
  | .binary _ _ a b | .index _ a b => a.mentions ++ b.mentions

def mentionsAll : List Expr → List String
  | [] => []
  | e :: rest => e.mentions ++ mentionsAll rest
end

def Attribute.mentions (a : Attribute) : List String := mentionsAll a.arguments

private def ofAttributes (all : List Attribute) : List String := all.flatMap Attribute.mentions

private def ofOption (e : Option Expr) : List String := (e.map Expr.mentions).getD []

/-- The names in a declaration of a variable or a value, whose own name is not in scope in it. -/
def Binding.mentions (b : Binding) : List String :=
  let template := match b.keyword with
    | .var (some all) => mentionsAll all
    | _ => []
  ofAttributes b.attributes ++ template ++ ofOption b.type ++ ofOption b.initializer

/-- The names that are not declared around a place. -/
private def free (bound names : List String) : List String := names.filter fun n => !bound.contains n

mutual
/-- The names in a statement that nothing around it in the function declares, where `bound` is what is declared there. -/
def Stmt.mentions (bound : List String) : Stmt → List String
  | .empty | .«break» _ | .«continue» _ | .discard _ | .«return» _ none => []
  | .«return» _ (some e) | .call e | .phony _ e | .increment _ e | .decrement _ e | .assert _ e => free bound e.mentions
  | .assign _ a _ b => free bound (a.mentions ++ b.mentions)
  | .«if» all _ e body none => free bound (ofAttributes all ++ e.mentions) ++ body.mentions bound
  | .«if» all _ e body (some rest) => free bound (ofAttributes all ++ e.mentions) ++ body.mentions bound ++ rest.mentions bound
  | .switch all _ e own clauses => free bound (ofAttributes (all ++ own) ++ e.mentions) ++ ofClauses bound clauses
  | .loop all _ (.mk own _ statements) none => free bound (ofAttributes (all ++ own)) ++ ofStatements bound statements []
  | .loop all _ (.mk own _ statements) (some (.mk _ body breakIf)) =>
    let inside := declaredBy statements ++ bound
    free bound (ofAttributes (all ++ own)) ++ ofStatements bound statements [] ++ body.mentions inside ++
      -- What the last block declares is in scope for the condition behind it.
      free (body.declares ++ inside) (ofOption breakIf)
  | .«for» all _ none condition none body => free bound (ofAttributes all ++ ofOption condition) ++ body.mentions bound
  | .«for» all _ none condition (some update) body => free bound (ofAttributes all ++ ofOption condition) ++ update.mentions bound ++ body.mentions bound
  | .«for» all _ (some first) condition none body =>
    let inside := first.declares ++ bound
    free bound (ofAttributes all) ++ first.mentions bound ++ free inside (ofOption condition) ++ body.mentions inside
  | .«for» all _ (some first) condition (some update) body =>
    let inside := first.declares ++ bound
    free bound (ofAttributes all) ++ first.mentions bound ++ free inside (ofOption condition) ++ update.mentions inside ++ body.mentions inside
  | .«while» all _ e body => free bound (ofAttributes all ++ e.mentions) ++ body.mentions bound
  | .declare b => free bound b.mentions
  | .compound body => body.mentions bound

def Block.mentions (bound : List String) : Block → List String
  | .mk all _ statements => free bound (ofAttributes all) ++ ofStatements bound statements []

def ofStatements (bound : List String) : List Stmt → List String → List String
  | [], sum => sum
  | s :: rest, sum => ofStatements (s.declares ++ bound) rest (s.mentions bound ++ sum)

def ofClauses (bound : List String) : List Clause → List String
  | [] => []
  | .mk _ selectors body :: rest => free bound (selectors.flatMap ofOption) ++ body.mentions bound ++ ofClauses bound rest

/-- The name that a statement puts into the scope around it. -/
def Stmt.declares : Stmt → List String
  | .declare b => [b.name.text]
  | _ => []

def Block.declares : Block → List String
  | .mk _ _ statements => declaredBy statements

def declaredBy : List Stmt → List String
  | [] => []
  | s :: rest => s.declares ++ declaredBy rest
end

private def ofFields (all : List Field) : List String := all.flatMap fun f => ofAttributes f.attributes ++ f.type.mentions

/-- The name of a declaration at module scope. An assertion has none. -/
def Declaration.name? : Declaration → Option Name
  | .binding is => some is.name
  | .alias name _ | .struct name _ => some name
  | .function is => some is.name
  | .assert _ _ => none

/-- “There is an edge from declaration D to declaration T when the definition for D mentions an identifier which resolves to T.” -/
def Declaration.mentions : Declaration → List String
  | .binding is => is.mentions
  | .alias _ type => type.mentions
  | .struct _ members => ofFields members
  | .function is =>
    let parameters := is.parameters.map (·.name.text)
    ofAttributes is.attributes ++ ofFields is.parameters ++ ofAttributes is.returnAttributes ++ ofOption is.returns ++ is.body.mentions parameters
  | .assert _ condition => condition.mentions

end Shaders.Wgsl
