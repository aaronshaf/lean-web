import Shaders.Wgsl.Module
import Shaders.Wgsl.Parse

/-!
# From a tree to a module

What every rule of the grammar makes of its parts. A list of the text's notation (`x *`, `x ?`, a group) gives its parts to the rule that it
stands in, and a rule with one part is that part, so only the rules that say something are here. Nothing goes on from a tree that is none of
the grammar.
-/

namespace Shaders.Wgsl

open Shaders.Syntax

/-- What comes after an expression: `[e]` or `.x` (§8.5). -/
inductive Access where
  | index (place : Place) (index : Expr)
  | dot (name : Name)

/-- What a part of a tree is. -/
inductive Part where
  | token (is : Token) (text : String) (place : Place)
  /-- The parts of a list of the notation. -/
  | several (parts : List Part)
  | expr (is : Expr)
  /-- Expressions with commas between them. -/
  | exprs (are : List Expr)
  | accesses (are : List Access)
  | attr (is : Attribute)
  | binding (is : Binding)
  /-- `x : T`, or `x`. -/
  | typed (name : Name) (type : Option Expr)
  | stmt (is : Stmt)
  | block (is : Block)
  | clause (is : Clause)
  | clauses (attributes : List Attribute) (are : List Clause)
  /-- Selectors of a clause; `none` is `default`. -/
  | selectors (are : List (Option Expr))
  | continuing (is : Continuing)
  | breakIf (condition : Expr)
  /-- What is in the parentheses of a `for`. -/
  | header (initializer : Option Stmt) (condition : Option Expr) (update : Option Stmt)
  | field (is : Field)
  | fields (are : List Field)
  | function (name : Name) (parameters : List Field) (returnAttributes : List Attribute) (returns : Option Expr)
  | declaration (is : Declaration)
  | directive (is : Directive)
  /-- Names with commas or points between them. -/
  | names (are : List Name)
  | module (is : Module)
  /-- The parts are none that the rule has. -/
  | broken

namespace Part

/-- The parts of a list where it stands. -/
def flat : List Part → List Part
  | [] => []
  | several parts :: rest => parts ++ flat rest
  | part :: rest => part :: flat rest

def expr? : Part → Option Expr
  | expr is => some is
  | _ => none

def attribute? : Part → Option Attribute
  | attr is => some is
  | _ => none

def stmt? : Part → Option Stmt
  | stmt is => some is
  | _ => none

def clause? : Part → Option Clause
  | clause is => some is
  | _ => none

def field? : Part → Option Field
  | field is => some is
  | _ => none

def declaration? : Part → Option Declaration
  | declaration is => some is
  | _ => none

def directive? : Part → Option Directive
  | directive is => some is
  | _ => none

/-- The names among some parts, whatever signs are between them. -/
def name? : Part → Option Name
  | token .ident_pattern_token text place => some ⟨text, place⟩
  | _ => none

/-- Whether a part is a sign that only separates. -/
def separates : Part → Bool
  | token .comma _ _ | token .semicolon _ _ => true
  | _ => false

/-- What each part but the signs between them is, if all are what is asked for. -/
def all {α : Type} (what : Part → Option α) (parts : List Part) : Option (List α) :=
  (parts.filter (!·.separates)).mapM what

/-- The attributes that some parts begin with, and the parts behind them. -/
def afterAttributes : List Part → List Attribute × List Part
  | attr is :: rest => let (more, rest) := afterAttributes rest; (is :: more, rest)
  | parts => ([], parts)

/-- What a part would be if it is there. -/
def orBroken {α : Type} (f : α → Part) : Option α → Part
  | some a => f a
  | none => broken

end Part

open Part

/-- An expression with what follows it. -/
def Expr.access (base : Expr) : List Access → Expr
  | [] => base
  | .index place i :: rest => (Expr.index place base i).access rest
  | .dot member :: rest => (Expr.dot base member).access rest

/-- The attribute of a rule. -/
def attributeOf : Nonterminal → Option AttributeName
  | .align_attr => some .align
  | .binding_attr => some .binding
  | .blend_src_attr => some .blend_src
  | .builtin_attr => some .builtin
  | .const_attr => some .const
  | .diagnostic_attr => some .diagnostic
  | .group_attr => some .group
  | .id_attr => some .id
  | .interpolate_attr => some .interpolate
  | .invariant_attr => some .invariant
  | .location_attr => some .location
  | .must_use_attr => some .must_use
  | .size_attr => some .size
  | .workgroup_size_attr => some .workgroup_size
  | .subgroup_size_attr => some .subgroup_size
  | .vertex_attr => some .vertex
  | .fragment_attr => some .fragment
  | .compute_attr => some .compute
  | _ => none

/-- What stands in the parentheses of an attribute: signs, names and expressions. -/
def attributeParts (parts : List Part) : List Expr × List Name :=
  (parts.filterMap expr? ++ parts.flatMap (fun | exprs are => are | _ => []),
    parts.filterMap name? ++ parts.flatMap (fun | names are => are | _ => []))

/-- What the expressions of the grammar are, by their rules and parts. -/
def buildExpr : Nonterminal → List Part → Option Part
  | .literal, [token is text place] => some (expr (.literal place is text))
  | .template_elaborated_ident, [token .ident_pattern_token text place] => some (expr (.name ⟨text, place⟩ none))
  | .template_elaborated_ident, [token .ident_pattern_token text place, exprs are] => some (expr (.name ⟨text, place⟩ (some are)))
  | .core_lhs_expression, [token .ident_pattern_token text place] => some (expr (.name ⟨text, place⟩ none))
  | .template_list, [token .template_args_start _ _, exprs are, token .template_args_end _ _] => some (exprs are)
  | .template_arg_comma_list, parts | .expression_comma_list, parts => some (orBroken exprs (all expr? parts))
  | .argument_expression_list, [token .paren_left _ _, token .paren_right _ _] => some (exprs [])
  | .argument_expression_list, [token .paren_left _ _, exprs are, token .paren_right _ _] => some (exprs are)
  | .call_phrase, [expr (.name callee template), exprs are] => some (expr (.call callee template are))
  | .paren_expression, [token .paren_left _ place, expr inside, token .paren_right _ _]
  | .core_lhs_expression, [token .paren_left _ place, expr inside, token .paren_right _ _] => some (expr (.paren place inside))
  | .component_or_swizzle_specifier, token .bracket_left _ place :: expr index :: token .bracket_right _ _ :: rest =>
    match rest with
    | [] => some (accesses [.index place index])
    | [accesses more] => some (accesses (.index place index :: more))
    | _ => some broken
  | .component_or_swizzle_specifier, token .period _ _ :: token _ text place :: rest => match rest with
    | [] => some (accesses [.dot ⟨text, place⟩])
    | [accesses more] => some (accesses (.dot ⟨text, place⟩ :: more))
    | _ => some broken
  | _, [expr base, accesses are] => some (expr (base.access are))
  | _, [token _ operator place, expr operand] => some (expr (.unary place operator operand))
  | _, [expr left, token _ operator place, expr right] => some (expr (.binary place operator left right))
  | _, _ => none

/-- The nonterminals of expressions. -/
def isExpression : Nonterminal → Bool
  | .literal | .template_elaborated_ident | .core_lhs_expression | .template_list | .template_arg_comma_list | .expression_comma_list
  | .argument_expression_list | .call_phrase | .paren_expression | .component_or_swizzle_specifier | .unary_expression
  | .singular_expression | .lhs_expression | .multiplicative_expression | .additive_expression | .shift_expression
  | .relational_expression | .short_circuit_and_expression | .short_circuit_or_expression | .binary_or_expression
  | .binary_and_expression | .binary_xor_expression | .bitwise_expression | .expression => true
  | _ => false

/-- An `if` with its clauses, which are statements of their own in the list. The last one can be what an `else` has. -/
def ifOf (attributes : List Attribute) (all : List Stmt) : Option Stmt :=
  let chain := all.foldr (init := (none : Option Stmt)) fun one rest => match one with
    | .«if» _ place condition body _ => some (.«if» [] place condition body rest)
    | other => some other
  match chain with
  | some (.«if» _ place condition body rest) => some (.«if» attributes place condition body rest)
  | _ => none

/-- What the statements of the grammar are, behind the attributes that they begin with. -/
def buildStmt (attributes : List Attribute) : Nonterminal → List Part → Option Part
  | .optionally_typed_ident, [token _ text place] => some (typed ⟨text, place⟩ none)
  | .optionally_typed_ident, [token _ text place, token .colon _ _, expr type] => some (typed ⟨text, place⟩ (some type))
  | .variable_decl, [token .var _ _, typed name type] => some (binding ⟨[], .var none, name, type, none⟩)
  | .variable_decl, [token .var _ _, exprs template, typed name type] => some (binding ⟨[], .var (some template), name, type, none⟩)
  | .variable_or_value_statement, [binding is] => some (stmt (.declare is))
  | .variable_or_value_statement, [binding is, token .equal _ _, expr value] => some (stmt (.declare { is with initializer := some value }))
  | .variable_or_value_statement, [token .«let» _ _, typed name type, token .equal _ _, expr value] =>
    some (stmt (.declare ⟨[], .«let», name, type, some value⟩))
  | .variable_or_value_statement, [token .const _ _, typed name type, token .equal _ _, expr value] =>
    some (stmt (.declare ⟨[], .const, name, type, some value⟩))
  | .compound_statement, token .brace_left _ place :: rest => match rest.reverse with
    | token .brace_right _ _ :: body => some (orBroken (fun all => block (.mk attributes place all)) (body.reverse.mapM stmt?))
    | _ => some broken
  | .assignment_statement, [expr left, token _ operator place, expr right] => some (stmt (.assign place left operator right))
  | .assignment_statement, [token .underscore _ _, token .equal _ place, expr right] => some (stmt (.phony place right))
  | .increment_statement, [expr left, token _ _ place] => some (stmt (.increment place left))
  | .decrement_statement, [expr left, token _ _ place] => some (stmt (.decrement place left))
  -- An `else` is a statement of its own here; the clauses of an `if` are put together from the last one on.
  | .if_clause, [token .«if» _ place, expr condition, block body]
  | .else_if_clause, [token .«else» _ _, token .«if» _ place, expr condition, block body] =>
    some (stmt (.«if» [] place condition body none))
  | .else_clause, [token .«else» _ _, block body] => some (stmt (.compound body))
  | .if_statement, parts => some (orBroken stmt (ifOf attributes =<< parts.mapM stmt?))
  | .switch_statement, [token .switch _ place, expr selector, clauses bodyAttributes are] =>
    some (stmt (.switch attributes place selector bodyAttributes are))
  | .switch_body, token .brace_left _ _ :: rest => match rest.reverse with
    | token .brace_right _ _ :: body => some (orBroken (clauses attributes) (body.reverse.mapM clause?))
    | _ => some broken
  | .case_selector, [token .default _ _] => some (selectors [none])
  | .case_selector, [expr is] => some (selectors [some is])
  | .case_selectors, parts => some (selectors (parts.flatMap fun | selectors are => are | _ => []))
  | .case_clause, [token .case _ place, selectors are, block body]
  | .case_clause, [token .case _ place, selectors are, token .colon _ _, block body] => some (clause (.mk place are body))
  | .default_alone_clause, [token .default _ place, block body]
  | .default_alone_clause, [token .default _ place, token .colon _ _, block body] => some (clause (.mk place [none] body))
  | .loop_statement, token .loop _ place :: rest => match afterAttributes rest with
    | (bodyAttributes, token .brace_left _ start :: rest) => match rest.reverse with
      | token .brace_right _ _ :: continuing last :: body =>
        some (orBroken (fun all => stmt (.loop attributes place (.mk bodyAttributes start all) (some last))) (body.reverse.mapM stmt?))
      | token .brace_right _ _ :: body =>
        some (orBroken (fun all => stmt (.loop attributes place (.mk bodyAttributes start all) none)) (body.reverse.mapM stmt?))
      | _ => some broken
    | _ => some broken
  | .continuing_statement, [token .continuing _ _, continuing is] => some (continuing is)
  | .continuing_compound_statement, token .brace_left _ place :: rest => match rest.reverse with
    | token .brace_right _ _ :: breakIf condition :: body =>
      some (orBroken (fun all => continuing (.mk place (.mk attributes place all) (some condition))) (body.reverse.mapM stmt?))
    | token .brace_right _ _ :: body =>
      some (orBroken (fun all => continuing (.mk place (.mk attributes place all) none)) (body.reverse.mapM stmt?))
    | _ => some broken
  | .break_if_statement, [token .«break» _ _, token .«if» _ _, expr condition, token .semicolon _ _] => some (breakIf condition)
  | .for_header, parts =>
    let (first, rest) := parts.span fun | token .semicolon _ _ => false | _ => true
    let (second, rest) := rest.tail.span fun | token .semicolon _ _ => false | _ => true
    match first, second, rest.tail with
    | [], [], [] => some (header none none none)
    | [stmt a], [], [] => some (header (some a) none none)
    | [], [expr b], [] => some (header none (some b) none)
    | [], [], [stmt c] => some (header none none (some c))
    | [stmt a], [expr b], [] => some (header (some a) (some b) none)
    | [stmt a], [], [stmt c] => some (header (some a) none (some c))
    | [], [expr b], [stmt c] => some (header none (some b) (some c))
    | [stmt a], [expr b], [stmt c] => some (header (some a) (some b) (some c))
    | _, _, _ => some broken
  | .for_statement, [token .«for» _ place, token .paren_left _ _, header a b c, token .paren_right _ _, block body] =>
    some (stmt (.«for» attributes place a b c body))
  | .while_statement, [token .«while» _ place, expr condition, block body] => some (stmt (.«while» attributes place condition body))
  | .break_statement, [token _ _ place] => some (stmt (.«break» place))
  | .continue_statement, [token _ _ place] => some (stmt (.«continue» place))
  | .return_statement, [token _ _ place] => some (stmt (.«return» place none))
  | .return_statement, [token _ _ place, expr value] => some (stmt (.«return» place (some value)))
  | .func_call_statement, [expr is] => some (stmt (.call is))
  | .statement, [token .semicolon _ _] => some (stmt .empty)
  | .statement, [token .discard _ place, token .semicolon _ _] => some (stmt (.discard place))
  | .statement, [stmt is] | .statement, [stmt is, token .semicolon _ _] => some (stmt is)
  | .statement, [block is] => some (stmt (.compound is))
  | .const_assert, [token .const_assert _ place, expr condition] => some (stmt (.assert place condition))
  | _, _ => none

/-- What the declarations and directives of the grammar are, behind the attributes that they begin with. -/
def buildDeclaration (attributes : List Attribute) : Nonterminal → List Part → Option Part
  | .global_variable_decl, [binding is] => some (declaration (.binding { is with attributes }))
  | .global_variable_decl, [binding is, token .equal _ _, expr value] =>
    some (declaration (.binding { is with attributes, initializer := some value }))
  | .global_value_decl, [token .const _ _, typed name type, token .equal _ _, expr value] =>
    some (declaration (.binding ⟨[], .const, name, type, some value⟩))
  | .global_value_decl, [token .override _ _, typed name type] => some (declaration (.binding ⟨attributes, .override, name, type, none⟩))
  | .global_value_decl, [token .override _ _, typed name type, token .equal _ _, expr value] =>
    some (declaration (.binding ⟨attributes, .override, name, type, some value⟩))
  | .type_alias_decl, [token .alias _ _, token _ text place, token .equal _ _, expr type] =>
    some (declaration (.alias ⟨text, place⟩ type))
  | .struct_member, [token _ text place, token .colon _ _, expr type] | .param, [token _ text place, token .colon _ _, expr type] =>
    some (field ⟨attributes, ⟨text, place⟩, type⟩)
  | .struct_body_decl, token .brace_left _ _ :: rest => match rest.reverse with
    | token .brace_right _ _ :: body => some (orBroken fields (all field? body.reverse))
    | _ => some broken
  | .param_list, parts => some (orBroken fields (all field? parts))
  | .struct_decl, [token .struct _ _, token _ text place, fields are] => some (declaration (.struct ⟨text, place⟩ are))
  | .function_header, token .fn _ _ :: token _ text place :: token .paren_left _ _ :: rest =>
    let (parameters, rest) := match rest with
      | fields are :: rest => (are, rest)
      | rest => ([], rest)
    match rest with
    | [token .paren_right _ _] => some (function ⟨text, place⟩ parameters [] none)
    | token .paren_right _ _ :: token .arrow _ _ :: rest => match afterAttributes rest with
      | (returnAttributes, [expr type]) => some (function ⟨text, place⟩ parameters returnAttributes (some type))
      | _ => some broken
    | _ => some broken
  | .function_decl, [function name parameters returnAttributes returns, block body] =>
    some (declaration (.function ⟨attributes, name, parameters, returnAttributes, returns, body⟩))
  | .global_assert, [stmt (.assert place condition), token .semicolon _ _] => some (declaration (.assert place condition))
  | .global_decl, [declaration is] | .global_decl, [declaration is, token .semicolon _ _] => some (declaration is)
  | .enable_extension_list, parts | .language_extension_list, parts => some (orBroken names (all name? parts))
  | .enable_directive, [token _ _ place, names are, token .semicolon _ _] => some (directive (.enable place are))
  | .requires_directive, [token _ _ place, names are, token .semicolon _ _] => some (directive (.requires place are))
  | .diagnostic_rule_name, [token _ text place] => some (names [⟨text, place⟩])
  | .diagnostic_rule_name, [token _ a place, token .period _ _, token _ b place'] => some (names [⟨a, place⟩, ⟨b, place'⟩])
  | .diagnostic_control, token .paren_left _ _ :: token _ text place :: token .comma _ _ :: names rule :: _ =>
    some (names (⟨text, place⟩ :: rule))
  | .diagnostic_directive, [token _ _ place, names (severity :: rule), token .semicolon _ _] =>
    some (directive (.diagnostic place severity rule))
  | .translation_unit, parts =>
    some (orBroken module do
      let directives ← (parts.filter fun | directive _ => true | _ => false).mapM directive?
      let declarations ← all declaration? (parts.filter fun | directive _ => false | _ => true)
      return ⟨directives, declarations⟩)
  | _, _ => none

/-- What a rule of the grammar makes of its parts. -/
def build (n : Nonterminal) (parts : List Part) : Part :=
  match attributeOf n, parts with
  | some name, token .attr _ place :: rest =>
    let own := attributeParts rest
    attr ⟨some name, place, own.1, own.2, !own.1.isEmpty || !own.2.isEmpty⟩
  | some _, _ => broken
  | none, parts =>
    if n = .attribute then match parts with
      | [attr is] => attr is
      | token .attr _ place :: token _ text place' :: rest => attr ⟨none, place, (attributeParts rest).1, [⟨text, place'⟩], !rest.isEmpty⟩
      | _ => broken
    else if isExpression n then match buildExpr n parts, parts with
      | some part, _ => part
      | none, [part] => part
      | none, _ => broken
    else
      let (attributes, rest) := afterAttributes parts
      match buildStmt attributes n rest, buildDeclaration attributes n rest, parts with
      | some part, _, _ | none, some part, _ => part
      -- A rule with one part is that part.
      | none, none, [part] => part
      | none, none, _ => broken

mutual
/-- What a tree is. -/
def partOf : SyntaxTree → Part
  | .token is text place => token is text place
  | .node p parts => match p.left.role with
    | .rule => build p.left (flat (partsOf parts))
    | _ => several (flat (partsOf parts))

def partsOf : List SyntaxTree → List Part
  | [] => []
  | tree :: trees => partOf tree :: partsOf trees
end

/-- The module that a tree is, if it is one of the grammar. -/
def abstract (tree : SyntaxTree) : Option Module := match partOf tree with
  | .module is => some is
  | _ => none

end Shaders.Wgsl
