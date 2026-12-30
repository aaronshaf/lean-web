import Shaders.Wgsl.Check.Behavior
import Shaders.Wgsl.Check.Desugar
import Shaders.Wgsl.Gen.Modules

/-!
# Uniformity

WGSL §15.2: “a WGSL implementation will perform a static uniformity analysis, attempting to prove that each collective operation executes in uniform control
flow.” Each function becomes a graph. An edge from one node to another says that the first is uniform only if the second is; what has to be uniform is
reached from the nodes `RequiredToBeUniform.S`, and what may not be reaches `MayBeNonUniform`.

What each statement and each expression adds to the graph is said by the rules of the text's tables: those of §15.2.6 and §15.2.8, and for the values of
variables those of §15.2.5. Here the rules are followed, by the names that they give to parts and to nodes.
-/

namespace Shaders.Wgsl.Uniformity

/-- For which invocations something has to be the same (§15.2.1). “If the subgroup_uniformity feature is supported then there are multiple uniformity scopes.
This analysis is performed once for each scope.” -/
inductive Scope where
  /-- “all invocations in the same workgroup”, or “all invocations for that entry point in the same draw command.” -/
  | whole
  | subgroup
deriving DecidableEq, Repr

/-- An element of a potential-trigger-set, with the place that the diagnostic is about. A rule without a name cannot be filtered. -/
structure Trigger where
  rule : Option TriggeringRule
  place : Place
deriving DecidableEq, Repr

/-- A diagnostic that the analysis triggers. -/
structure Diagnostic where
  severity : Severity
  trigger : Trigger
deriving DecidableEq, Repr

/-- `S`, and a potential-trigger-set. -/
abbrev Requirement := Option (Severity × List Trigger)

/-- The tags of a formal parameter (§15.2.3). -/
structure ParameterTags where
  /-- `ParameterRequiredToBeUniform.S` -/
  required : Requirement := none
  /-- `ParameterContentsRequiredToBeUniform.S` -/
  contentsRequired : Requirement := none
  /-- `ParameterReturnContentsRequiredToBeUniform`, for the parameter and for what it points to. -/
  affectsReturn : Bool := false
  contentsAffectReturn : Bool := false
  /-- `PointerParameterMayBeNonUniform` -/
  mayBeNonUniform : Bool := false
  /-- “the reachable parameters recorded previously”: those that what this one points to depends on after the call, and whether it is their contents. -/
  sources : List (Nat × Bool) := []
  /-- Whether what this one points to after the call depends on the control flow where the function begins. -/
  isWrittenInFlow : Bool := false
deriving Repr, Inhabited

/-- The tags of a function. -/
structure Tags where
  /-- `CallSiteRequiredToBeUniform.S` -/
  callSite : Requirement := none
  /-- `ReturnValueMayBeNonUniform` -/
  returnsNonUniform : Bool := false
  parameters : List ParameterTags := []
deriving Repr, Inhabited

/-! ## The graph -/

/-- `RequiredToBeUniform.error`, `RequiredToBeUniform.warning` and `RequiredToBeUniform.info`. -/
def required : Severity → Nat
  | .error => 0
  | .warning => 1
  | _ => 2

/-- `MayBeNonUniform` -/
def mayBeNonUniform : Nat := 3
/-- `CF_start` -/
def start : Nat := 4
/-- `Value_return` -/
def returned : Nat := 5
/-- `param_i`, `param_i_contents` and `Value_return_i_contents`. -/
def parameter (i : Nat) : Nat := 6 + 3 * i
def contents (i : Nat) : Nat := 7 + 3 * i
def returnedContents (i : Nat) : Nat := 8 + 3 * i

/-- The value of each function-scope variable, and of each parameter that points into the address space `function`. -/
abbrev Values := List (RootIdentifier × Nat)

structure Walk where
  /-- The nodes that each node has an edge to. -/
  edges : Array (List Nat)
  triggers : List (Severity × Trigger) := []
  values : Values := []
  /-- The nodes of what let-declarations declare. -/
  lets : List (Nat × Nat) := []
  /-- The values at each `break` and `continue` that leaves the statements which have been walked over. -/
  exits : List (Behavior × Values) := []
  /-- The values at the end of each part of the statement that is walked over. -/
  outs : List (String × Values) := []

abbrev Build := StateM Walk

def node (targets : List Nat) : Build Nat := do
  let w ← get
  set { w with edges := w.edges.push targets }
  return w.edges.size

def edge (source target : Nat) : Build Unit := modify fun w => { w with edges := w.edges.modify source (target :: ·) }

/-- Something has to be uniform: “Add an edge from RequiredToBeUniform.S”, “Add the members of the potential-trigger-set of the call site tag to the
potential-trigger-set associated with RequiredToBeUniform.S.” -/
def require (r : Requirement) (target : Nat) : Build Unit := match r with
  | none => pure ()
  | some (severity, triggers) => do
    edge (required severity) target
    modify fun w => { w with triggers := triggers.map (severity, ·) ++ w.triggers }

def valueOf (root : RootIdentifier) : Build Nat := return ((← get).values.lookup root).getD start

def setValue (root : RootIdentifier) (n : Nat) : Build Unit :=
  modify fun w => { w with values := (root, n) :: w.values.filter (·.1 ≠ root) }

/-! ## Following a rule -/

/-- The nodes that the names in a rule stand for. -/
abbrev Nodes := List (String × Nat)

/-- How the parts of a statement or an expression are analyzed, by the names that the rules give them, from a node for the control flow. -/
structure Parts where
  /-- `(CF, e) => V` and `(CF, s) => CF'` -/
  of : String → Nat → Build Nat := fun _ => pure
  /-- `LHSValue: (CF, e) => L` -/
  left : String → Nat → Build Nat := fun _ => pure
  /-- The clauses of a `switch`. -/
  each : List (Nat → Build Nat) := []
  /-- The analysis of a call. -/
  call : Nat → Build Nat := pure
  /-- What the nodes of the variable or of the declaration are that the expression is about. -/
  nodes : Nodes := []

/-- Do what a rule says, and give the node that it results in. “When several edges have to be created we use X -> {Y, Z} as a short-hand for X -> Y, X -> Z.” -/
def follow {α : Type} (rule : UniformityRule α) (q : BehaviorQuery) (cf : Nat) (parts : Parts) : Build Nat := do
  let mut names : Nodes := ("CF", cf) :: ("MayBeNonUniform", mayBeNonUniform) :: ("Value_return", returned) :: parts.nodes
  let mut each : List Nat := []
  for name in rule.nodes do
    names := (name, ← node []) :: names
  let node? (names : Nodes) (name : String) : Nat := (names.lookup name).getD cf
  for analysis in rule.analyses do
    match analysis with
    | .of flow part result => names := (result, ← parts.of part (node? names flow)) :: names
    | .ofLeft flow part result => names := (result, ← parts.left part (node? names flow)) :: names
    | .ofEach flow _ _ => each ← parts.each.mapM fun part => part (node? names flow)
    | .ofCall _ => names := ("Result", ← parts.call cf) :: names
    -- The nodes of variables and declarations are among the names already.
    | .valueBefore _ | .valueAfter _ | .nodeOf _ => pure ()
  for e in rule.edges do
    if q.holds e.when then
      -- An edge for each part, or for each pointer parameter, is one that `each` or the caller makes.
      if e.each then
        if (names.lookup e.source).isSome then for n in each do edge (node? names e.source) n
      else for target in e.targets do edge (node? names e.source) (node? names target)
  return node? names rule.result.1

/-! ## The tags of built-in functions (§15.2.7) -/

/-- “If S is the severity off, the call site tag is CallSiteNoRestriction. Otherwise the call site tag is CallSiteRequiredToBeUniform.S”. -/
private def filtered (site : Site) (rule : TriggeringRule) (place : Place := site.place) : Requirement :=
  let severity := (site.filters.lookup rule).getD .error
  if severity = .off then none else some (severity, [⟨some rule, place⟩])

/-- The tags of a built-in function at a call. “Most built-in functions have tags of: A call site tag of CallSiteNoRestriction. A function tag of
NoRestriction. For each parameter: a parameter tag of ParameterNoRestriction. a parameter return tag of ParameterReturnContentsRequiredToBeUniform.” -/
def builtinTags (hasSubgroupScope : Bool) (scope : Scope) (site : Site) (name : String) (types : List (Option Ty)) : Tags :=
  let isDerivative : Bool := name.startsWith "dpd" ∨ name.startsWith "fwidth" ∨ name ∈ ["textureSample", "textureSampleBias", "textureSampleCompare"]
  let isWhole := scope = .whole
  let unnamed : Requirement := some (.error, [⟨none, site.place⟩])
  if name ∈ ["storageBarrier", "textureBarrier", "workgroupBarrier"] then { callSite := if isWhole then unnamed else none }
  else if name = "workgroupUniformLoad" then
    { callSite := if isWhole then unnamed else none, parameters := [{ required := if isWhole then unnamed else none }] }
  else if isDerivative then { callSite := if isWhole then filtered site .derivative_uniformity else none, returnsNonUniform := true }
  -- “ReturnValueMayBeNonUniform if the argument corresponding to the t parameter is a read-write storage texture”.
  else if name = "textureLoad" then
    { returnsNonUniform := match types.head? with
        | some (some (.texture (.storage _ _ _ (.is .read_write)))) => true
        | _ => false }
  else if name.startsWith "subgroup" ∨ name.startsWith "quad" then
    let isSame := scope = .subgroup ∧ name ∈ ["subgroupAdd", "subgroupAll", "subgroupAnd", "subgroupAny", "subgroupBallot", "subgroupBroadcast",
      "subgroupBroadcastFirst", "subgroupMax", "subgroupMin", "subgroupMul", "subgroupOr", "subgroupXor"]
    let own (place : Place) := if !hasSubgroupScope ∨ scope = .subgroup then filtered site .subgroup_uniformity place else none
    -- “for the case of a call to subgroupShuffleUp or subgroupShuffleDown, the parameter delta has a parameter tag of”, “for the case of a call to
    -- subgroupShuffleXor, the parameter mask has a parameter tag of”.
    -- “The diagnostic’s triggering location is the location of the call site of that builtin or the location of the parameter required to be uniform in the case of
    -- subgroupShuffleUp, subgroupShuffleDown, or subgroupShuffleXor”
    let hasUniformParameter := name ∈ ["subgroupShuffleUp", "subgroupShuffleDown", "subgroupShuffleXor"]
    { callSite := own site.place, returnsNonUniform := !isSame
      parameters := if hasUniformParameter then [{}, { required := own (site.arguments[1]?.getD site.place) }] else [] }
  -- Reading (`docs/spec-issues/wgsl-uniformity.md`): the text has no rule for them.
  else if name.startsWith "atomic" then { returnsNonUniform := true }
  else {}

/-! ## Expressions (§15.2.8) -/

/-- What an input of an entry point is. -/
inductive Input where
  /-- A formal parameter of another function. -/
  | plain
  | builtin (isUniform : Bool)
  | user
deriving DecidableEq, Repr

/-- What the analysis of a function knows of the module. -/
structure Around where
  scope : Scope
  hasSubgroupScope : Bool
  tags : List (String × Tags)
  parameters : List Ty
  inputs : List Input

/-- What an identifier is, for the rules, and the nodes that they ask for. A pointer to the address space `function` is a variable: “function address space
pointers are viewed as aliases to a local variable declaration.” -/
def identifier (a : Around) (root : Root) : Term → Build (Option (Used × Nodes))
  | .variable (.«local» n) _ => do
    return some (.variable .function (some root), [("X", ← valueOf (.variable (.«local» n)))])
  | .variable (.global _) (.ref _ _ (.is mode)) => return some (if mode = .read then .readOnlyVariable else .variable .module (some root), [])
  | .value n (.ptr (.is space) _ (.is mode)) => do
    let isLoaded := match root with | .memoryView isLoaded | .swizzleView isLoaded => isLoaded
    if space = .function then
      if isLoaded then return some (.variable .function (some root), [("X", ← valueOf (.parameter n))])
      else return some (.pointerParameter root, [("param_i", parameter n)])
    else return some (if mode = .read then .readOnlyPointer else .sharedPointer root, [])
  | .value n _ => do
    match (← get).lets.lookup n with
    | some x => return some (.value, [("X", x)])
    | none => match a.inputs[n]?.getD .plain with
      | .plain => return some (.value, [("X", parameter n)])
      | .builtin isUniform => return some (.builtinValue isUniform, [])
      -- Reading (`docs/spec-issues/wgsl-uniformity.md`): no rule is about them, and §15.2 has them among the sources of values that are not uniform.
      | .user => return some (.builtinValue false, [])
  | .override _ _ => do return some (.value, [("X", ← node [])])
  | .constant _ _ => return some (.literal, [])
  | _ => return none

/-- The rule for an expression as an RHSValue, and as an LHSValue. -/
def byValue (form : Used) (parts : Parts) (cf : Nat) : Build Nat := match Gen.uniformityOfValues.find? (·.form = form) with
  | some rule => follow rule { parts := [] } cf parts
  | none => return cf

def byTarget (form : Used) (parts : Parts) (cf : Nat) : Build Nat := match Gen.uniformityOfTargets.find? (·.form = form) with
  | some rule => follow rule { parts := [] } cf parts
  | none => return cf

/-- An argument of a call: its node, and the variable that it points to if it is a pointer. -/
structure Argument where
  node : Nat
  target : Option (RootIdentifier × Bool) := none

/-- “A full reference is an expression of reference type that is one of: an identifier x that resolves to a variable, or (r) where r is a full reference, or
*p where p is a full pointer. A full pointer is an expression of pointer type that is one of: &r where r is a full reference”. “A full swizzle view is an
expression evaluating to a swizzle view sv = (p, IndexList) where: p is a full pointer to a vector of N elements. IndexList is a permutation of {0, ...,
N-1}.” -/
def isFull : Term → Bool
  | .variable _ _ | .value _ _ => true
  | .address e _ | .content e _ => isFull e
  | .swizzle e indices _ =>
    let count := match e.type? with
      | some (.ref _ (.vec (.is n) _) _) | some (.ptr _ (.vec (.is n) _) _) | some (.swizzle _ _ _ (.is n)) => n
      | _ => 0
    isFull e && (List.range count).all indices.contains
  | _ => false

/-- The function-scope variable that a view is of. -/
def localRoot (a : Around) (e : Term) : Option RootIdentifier := match e.root [] with
  | some (.variable (.«local» n)) => some (.variable (.«local» n))
  | some (.parameter i) => match a.parameters[i]? with
    | some (.ptr (.is .function) _ _) => some (.parameter i)
    | _ => none
  | _ => none

/-- The analysis of a call (§15.2.7), whose arguments have been analyzed: “Let CF be the control flow at the beginning of the function call expression.” -/
def callNode (cf : Nat) (tags : Tags) (arguments : List Argument) (isBuiltin : Bool) : Build Nat := do
  -- “Create a new node named Result. Add an edge from Result to CF.”
  let result ← node [cf]
  require tags.callSite cf
  if tags.returnsNonUniform then edge result mayBeNonUniform
  -- The value of what each argument points to, before the call.
  let before ← arguments.mapM fun x => match x.target with
    | some (root, _) => valueOf root
    | none => pure cf
  for (x, i) in arguments.zipIdx do
    let own := (tags.parameters[i]?).getD {}
    require own.required x.node
    -- “If the parameter return tag is ParameterReturnContentsRequiredToBeUniform, then add an edge from Result to arg_i”.
    if isBuiltin ∨ own.affectsReturn then edge result x.node
    if let some (root, isFull) := x.target then
      if isBuiltin then continue
      let old := (before[i]?).getD cf
      -- `Vout(call)`: “add an edge from Vout(call) to each corresponding arg_i for the reachable parameters recorded previously”.
      let after ← node (own.sources.map fun (j, isContents) => if isContents then (before[j]?).getD cf else (arguments[j]?.map (·.node)).getD cf)
      -- “If the corresponding parameter has a pointer parameter tag of PointerParameterMayBeNonUniform, then add an edge from Vout(call) to MayBeNonUniform”.
      if own.mayBeNonUniform then edge after mayBeNonUniform
      -- Reading (`docs/spec-issues/wgsl-uniformity.md`): what a function writes is only written where it is called.
      if own.isWrittenInFlow then edge after cf
      if !isFull then edge after old
      -- “If the parameter tag is ParameterContentsRequiredToBeUniform.S, add an edge from RequiredToBeUniform.S to Vout(call)”.
      require own.contentsRequired after
      -- Reading (`docs/spec-issues/wgsl-uniformity.md`): what a function needs of the memory that it is given, it needs where it begins.
      require own.contentsRequired old
      if own.contentsAffectReturn then edge result old
      setValue root after
  return result

private def isShortCircuit (operator : String) : Bool := operator = "&&" ∨ operator = "||"

mutual
/-- “(CF, E) => V”, where `root` says whether the load rule is invoked on the view that the expression is a part of. -/
def value (a : Around) (root : Root) (cf : Nat) : Term → Build Nat
  | .load e _ => value a (match e.type? with | some (.swizzle ..) => .swizzleView true | _ => .memoryView true) cf e
  -- A conversion is no expression of the module.
  | .convert e _ => value a root cf e
  | .unary _ e _ | .address e _ | .content e _ => byValue .unary { of := fun _ cf => value a root cf e } cf
  | .binary op x y _ =>
    byValue (if isShortCircuit op then .shortCircuit op else .binary)
      { of := fun name cf => if name = "e1" then value a (.memoryView false) cf x else value a (.memoryView false) cf y } cf
  | .component e _ _ | .swizzle e _ _ => byValue .swizzle { of := fun _ cf => value a root cf e } cf
  | .member e _ _ => byValue .member { of := fun _ cf => value a root cf e } cf
  -- `e2[e1]`
  | .index e i _ => byValue .index { of := fun name cf => if name = "e1" then value a (.memoryView false) cf i else value a root cf e } cf
  | .call site callee arguments _ => byValue .call { call := fun cf => call a cf site callee arguments } cf
  | .constant t v => leaf a root cf (.constant t v)
  | .override n t => leaf a root cf (.override n t)
  | .variable v t => leaf a root cf (.variable v t)
  | .value n t => leaf a root cf (.value n t)
where
  leaf (a : Around) (root : Root) (cf : Nat) (e : Term) : Build Nat := do
    match ← identifier a root e with
    | some (form, nodes) => byValue form { nodes } cf
    | none => return cf

/-- The analysis of a call. -/
def call (a : Around) (cf : Nat) (site : Site) (callee : Callee) (arguments : List Term) : Build Nat := do
  let all ← argumentsOf a cf arguments
  match callee with
  | .function name => callNode cf ((a.tags.lookup name).getD {}) all false
  | .builtin name _ => callNode cf (builtinTags a.hasSubgroupScope a.scope site name (arguments.map (·.type?))) all true
  | _ => callNode cf {} all true

/-- “For each argument, apply the corresponding expression rule with CF. Name the corresponding value nodes arg_i”. -/
def argumentsOf (a : Around) (cf : Nat) : List Term → Build (List Argument)
  | [] => return []
  | e :: rest => do
    let n ← value a (.memoryView false) cf e
    let target := if Desugar.isPointer e then (localRoot a e).map fun root => (root, isFull e) else none
    return { node := n, target } :: (← argumentsOf a cf rest)
end

/-- “LHSValue: (CF, E) => L”: “it computes the node which corresponds to the uniformity of the variable being assigned to.” `after` is the node for the value of
that variable after the statement. -/
def target (a : Around) (after : Nat) (cf : Nat) : Term → Build Nat
  | .component e _ _ | .swizzle e _ _ => byTarget .swizzle { left := fun _ cf => target a after cf e } cf
  | .member e _ _ => byTarget .member { left := fun _ cf => target a after cf e } cf
  | .content e _ => byTarget .indirection { left := fun _ cf => target a after cf e } cf
  | .address e _ => byTarget .addressOf { left := fun _ cf => target a after cf e } cf
  | .index e i _ => byTarget .index { of := fun _ cf => value a (.memoryView false) cf i, left := fun _ cf => target a after cf e } cf
  | .call site callee arguments _ => byTarget .call { call := fun cf => call a cf site callee arguments } cf
  | .variable (.«local» _) _ => byTarget (.variable .function none) { nodes := [("X", after)] } cf
  | .variable (.global _) _ => byTarget (.variable .module none) {} cf
  | .value _ (.ptr (.is .function) _ _) => byTarget (.variable .function none) { nodes := [("X", after)] } cf
  | .value n _ => byTarget .valueOrParameter { nodes := [("X", parameter n)] } cf
  | _ => return cf

/-! ## Statements (§15.2.5, §15.2.6) -/

/-- The rules of §15.2.5 for a statement. -/
def assigned (form : Statement) (kind : Option Target) (q : BehaviorQuery) : List AssignedValue :=
  Gen.assignedValues.filter fun row => row.statement.1 = form ∧ row.statement.2.1 = kind ∧ q.holds row.statement.2.2

/-- Follow the rule of §15.2.6 for a statement. -/
def byStatement (form : Statement) (q : BehaviorQuery) (parts : Parts) (cf : Nat) : Build Nat :=
  match Gen.uniformityOfStatements.find? fun rule => rule.form.1 = form ∧ q.holds rule.form.2 ∧ q.holds rule.result.2 with
  | some rule => follow rule q cf parts
  | none => return cf

/-- `Value_return_i_contents -> Vin(prev)`: “For each function address space pointer parameter i”, where a function returns. -/
def leave (a : Around) : Build Unit := do
  for (t, i) in a.parameters.zipIdx do
    match t with
    | .ptr (.is .function) _ _ => edge (returnedContents i) (← valueOf (.parameter i))
    | _ => pure ()

/-- `x = e;` The new value of the variable is a node of its own, whose edges the rules of §15.2.5 give; `right` is the node of what is assigned. -/
def assign (a : Around) (cf : Nat) (left : Term) (right : Nat → Build Nat) : Build Nat := do
  let after ← node []
  let kind : Target := match left.type? with
    | some (.swizzle ..) => if isFull left then .fullSwizzle else .partialSwizzle
    | _ => if isFull left then .fullReference else .partialReference
  let q : BehaviorQuery := { parts := [] }
  let onLeft (cf : Nat) : Build Nat := do
    let n ← target a after cf left
    -- “Note: LV is the result value from the value analysis.”: the value of the variable depends on all that the left side does.
    if (localRoot a left).isSome then edge after n
    return n
  let onRight (cf : Nat) : Build Nat := do
    let n ← right cf
    for row in assigned .assign (some kind) q do
      for (source, _) in row.sources do
        match source with
        | .of _ => edge after n
        -- “Partial assignments include the previous value.”
        | .out _ => if let some root := localRoot a left then edge after (← valueOf root)
        | .into _ => pure ()
    return n
  let next ← byStatement .assign q { left := fun _ => onLeft, of := fun _ => onRight } cf
  if let some root := localRoot a left then setValue root after
  return next

/-- A statement with other statements in it. `walk` has a walk over each part by its name, and `clauses` those of a `switch`. The values of variables go into the
parts and out of them as the rules of §15.2.5 say; where there is no rule, “Vin(next) is equivalent to Vout(prev).” -/
def nested (form : Statement) (q : BehaviorQuery) (cf : Nat) (condition : Nat → Build Nat) (walk : String → Nat → Build Nat)
    (clauses : List (Nat → Build Nat) := []) : Build Nat := do
  let outer ← get
  let before := outer.values
  modify fun w => { w with exits := [], outs := [] }
  let rows := assigned form none q
  -- `Vin(s1)` and `Vin(s2)` of a loop are nodes of their own, for what flows into them can come from a part that is walked over later.
  let entries : List (AssignedValue × String × Values) ← rows.filterMapM fun row => match row.result with
    | .into name => if name = "next" ∨ form ≠ .loop then return none else
      return some (row, name, ← before.mapM fun (root, _) => return (root, ← node []))
    | _ => return none
  let inside (name : String) (go : Nat → Build Nat) (cf : Nat) : Build Nat := do
    modify fun w => { w with values := (entries.findSome? fun (_, own, values) => if own = name then some values else none).getD before }
    let n ← go cf
    modify fun w => { w with outs := (name, w.values) :: w.outs, values := before }
    return n
  let result ← byStatement form q
    { of := fun name cf => if name = "e" then condition cf else inside name (walk name) cf, each := clauses.map (inside "s_i") } cf
  let w ← get
  -- “Edges from the Result”: the values of a variable at the places that a rule names.
  let sources (row : AssignedValue) (root : RootIdentifier) : List Nat := row.sources.flatMap fun (source, premise) =>
    let own : List Values := match source with
      | .out "prev" => [before]
      | .out name => (w.outs.filter (·.1 = name)).map (·.2)
      | _ => []
    let all : List Values := match premise with
      | .always => own
      | .when p => if q.holds [p] then own else []
      -- “for all s_i in s1 whose behavior is {Break} and transfer control to next”
      | .leaving b _ _ => (w.exits.filter (·.1 = b)).map (·.2)
      -- “for all s_i whose behavior includes Next or Break”
      | .ending behaviors => ((own.reverse.zip q.each).filter fun (_, b) => b.any behaviors.contains).map (·.1)
    all.filterMap (·.lookup root)
  for (row, _, values) in entries do
    for (root, n) in values do
      for source in sources row root do edge n source
  let values ← match rows.find? (·.result = .into "next") with
    | none => pure before
    | some row => before.mapM fun (root, old) => match (sources row root).eraseDups with
      -- Nothing gets there.
      | [] => return (root, old)
      | [n] => return (root, n)
      | all => return (root, ← node all)
  let ends := rows.flatMap fun row => row.sources.filterMap fun (_, premise) => match premise with
    | .leaving b _ _ => some b
    | _ => none
  modify fun w => { w with values, outs := outer.outs, exits := w.exits.filter (fun (b, _) => !ends.contains b) ++ outer.exits }
  return result

private def behaviors (all : Option (List Behavior)) : List Behavior := all.getD []

/-- A `break` or a `continue`, with the values that it takes along. -/
def exit (form : Statement) (b : Behavior) (cf : Nat) : Build Nat := do
  modify fun w => { w with exits := (b, w.values) :: w.exits }
  byStatement form { parts := [] } {} cf

mutual
/-- “(CF1, S) => CF2”: “run the analysis on S starting with control flow CF1, apply the required changes to the graph, and name the resulting control flow node
CF2”. -/
def walk (a : Around) (cf : Nat) : Command → Build Nat
  -- “If x is a function address space variable, CF is used as the zero value initializer in the value analysis.”
  | .declare n _ none => do setValue (.variable (.«local» n)) cf; byStatement .declare { parts := [] } {} cf
  -- “If x is a function address space variable, V is used as the result value in the value analysis.”
  | .declare n _ (some e) => byStatement .declareWith { parts := [] } { of := fun _ cf => do
      let v ← value a (.memoryView false) cf e
      setValue (.variable (.«local» n)) v
      return v } cf
  | .bind n e => byStatement .declareLet { parts := [] } { of := fun _ cf => do
      let v ← value a (.memoryView false) cf e
      modify fun w => { w with lets := (n, v) :: w.lets }
      return v } cf
  | .assign left right => assign a cf left fun cf => value a (.memoryView false) cf right
  -- §9.2.4: `e1 = e1 + (e2)`
  | .update left op right t => assign a cf left fun cf => value a (.memoryView false) cf (.binary op (.load left t) right t)
  | .phony e => byStatement .phony { parts := [] } { of := fun _ cf => value a (.memoryView false) cf e } cf
  | .call e => byStatement .call { parts := [] } { call := fun cf => value a (.memoryView false) cf e } cf
  -- There is no rule for it, and control flow goes on.
  | .discard => return cf
  | .«break» => exit .«break» .«break» cf
  | .«continue» => exit .«continue» .«continue» cf
  | .«return» e => do
    let next ← match e with
      | none => byStatement .«return» { parts := [] } {} cf
      | some e => byStatement .returnValue { parts := [] } { of := fun _ cf => value a (.memoryView false) cf e } cf
    leave a
    return next
  | .block body => byStatement .compound { parts := [] } { of := fun _ cf => walkAll a cf body } cf
  | .«if» condition yes no =>
    let q : BehaviorQuery :=
      { parts := [("s1", behaviors (behaviorOfAll yes)), ("s2", behaviors (behaviorOfAll no))], whole := behaviors (Command.behavior (.«if» condition yes no)) }
    nested .«if» q cf (value a (.memoryView false) · condition) fun name cf => if name = "s1" then walkAll a cf yes else walkAll a cf no
  | .switch selector cases =>
    let q : BehaviorQuery :=
      { parts := [], each := (behaviorsOfCases cases).getD [], whole := behaviors (Command.behavior (.switch selector cases)) }
    nested .switch q cf (value a (.memoryView false) · selector) (fun _ => pure) (clauses a cases)
  | .loop body continuing breakIf =>
    let q : BehaviorQuery :=
      { parts := [("s1", behaviors (behaviorOfAll body)), ("s2", behaviors (behaviorOfContinuing (behaviorOfAll continuing) breakIf))]
        whole := behaviors (Command.behavior (.loop body continuing breakIf)) }
    nested .loop q cf pure fun name cf => if name = "s1" then walkAll a cf body else do
      let next ← walkAll a cf continuing
      match breakIf with
      | none => return next
      | some e => byStatement .breakIf { parts := [] } { of := fun _ cf => value a (.memoryView false) cf e } next

/-- Statements in their order: “s2 is statically unreachable and not recursively analyzed” if `s1` does not go on with it. -/
def walkAll (a : Around) (cf : Nat) : List Command → Build Nat
  | [] => byStatement .empty { parts := [] } {} cf
  | c :: rest => byStatement .sequence { parts := [("s1", behaviors c.behavior)] }
      { of := fun name cf => if name = "s1" then walk a cf c else walkAll a cf rest } cf

def clauses (a : Around) : List Case → List (Nat → Build Nat)
  | [] => []
  | .mk _ body :: rest => (fun cf => walkAll a cf body) :: clauses a rest
end

/-! ## A function (§15.2.3) -/

/-- The nodes that some nodes reach, with those in `seen`. `fuel` is more than there are nodes and edges. -/
def reach (edges : Array (List Nat)) : (fuel : Nat) → List Nat → (seen : Array Bool) → Array Bool
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, n :: rest, seen =>
    if seen.getD n true then reach edges fuel rest seen
    else reach edges fuel ((edges.getD n []) ++ rest) (seen.setIfInBounds n true)

/-- “The following built-in input variables are considered uniform: workgroup_id; num_workgroups; subgroup_size when used in a compute shader stage;
num_subgroups. At subgroup uniformity scope, the following built-in input variables are also considered uniform: subgroup_id”. -/
def isUniformInput (scope : Scope) (stage : Stage) : BuiltinValue → Bool
  | .workgroup_id | .num_workgroups | .num_subgroups => true
  | .subgroup_size => stage = .compute
  | .subgroup_id => scope = .subgroup
  | _ => false

/-- What a parameter of an entry point is. “the analysis does not analyze the components of a composite type separately.” -/
def inputOf (scope : Scope) (Γ : Types) (stage : Option Stage) (p : Parameter) : Input := match stage with
  | none => .plain
  | some stage =>
    let of (io : IoAttributes) : Input := match io.builtin with
      | some b => .builtin (isUniformInput scope stage b)
      | none => .user
    match p.type with
    | .struct s => match Γ.structure? s with
      | some s => if s.members.all fun m => of m.io = .builtin true then .builtin true else .builtin false
      | none => .user
    | _ => of p.io

/-- The tags of a function, and the diagnostics that it triggers. -/
def analyze (scope : Scope) (hasSubgroupScope : Bool) (tags : List (String × Tags)) (Γ : Types) (f : Routine) : Tags × List Diagnostic :=
  let count := f.parameters.length
  let a : Around := { scope, hasSubgroupScope, tags, parameters := f.parameters.map (·.type), inputs := f.parameters.map (inputOf scope Γ f.stage) }
  let values : Values := f.parameters.zipIdx.filterMap fun (p, i) => match p.type with
    -- “The initial value assignment produces an edge to param_i_contents for i’th parameter”.
    | .ptr (.is .function) _ _ => some (.parameter i, contents i)
    | _ => none
  let build : Build Unit := do
    let _ ← walkAll a start (Desugar.body f)
    -- A function returns “when execution reaches the end of its function body” as well.
    if (behaviors (behaviorOfAll f.body)).contains .next then leave a
  let (_, w) := build.run { edges := Array.replicate (6 + 3 * count) [], values }
  let size := w.edges.size
  let fuel := size + w.edges.foldl (fun n all => n + all.length) 0 + 1
  let from_ (n : Nat) (seen : Array Bool) : Array Bool := reach w.edges fuel [n] seen
  let nothing := Array.replicate size false
  -- “The nodes added in this step are called interior nodes.”
  let interior (seen : Array Bool) : Array Bool := seen.mapIdx fun n isSeen => isSeen && n ≥ 6 + 3 * count
  -- “For each severity S in the order {error, warning, info}, perform the following: Let R.S be the set of unvisited nodes reachable from
  -- RequiredToBeUniform.S. Mark the interior nodes in R.S as visited. Let PTS be the potential-trigger-set associated with RequiredToBeUniform.S.”
  let first : Tags := { parameters := List.replicate count {} }
  let (tags, _, diagnostics) := [Severity.error, .warning, .info].foldl (init := (first, nothing, ([] : List Diagnostic))) fun (tags, visited, found) severity =>
    let seen := from_ (required severity) visited
    let isIn (n : Nat) : Bool := seen.getD n false && !visited.getD n false
    let triggers := ((w.triggers.filter (·.1 = severity)).map (·.2)).eraseDups
    -- “If R.S includes the node MayBeNonUniform, then trigger a uniformity failure: Trigger a diagnostic with severity S and triggering rule t, for each t in
    -- PTS.”
    if isIn mayBeNonUniform then (tags, interior seen, found ++ triggers.map (⟨severity, ·⟩))
    else
      let requirement : Requirement := some (severity, triggers)
      let parameters := tags.parameters.zipIdx.map fun (t, i) =>
        { t with
          required := if t.required.isNone ∧ isIn (parameter i) then requirement else t.required
          contentsRequired := if t.contentsRequired.isNone ∧ isIn (contents i) then requirement else t.contentsRequired }
      ({ tags with callSite := if tags.callSite.isNone ∧ isIn start then requirement else tags.callSite, parameters }, interior seen, found)
  -- “If Value_return exists, let VR be the set of nodes reachable from Value_return.”
  let fromReturn := from_ returned nothing
  let parameters := tags.parameters.zipIdx.map fun (t, i) =>
    -- “For each Value_return_i_contents node, let VRi be the set of nodes reachable from Value_return_i_contents.”
    let after := from_ (returnedContents i) nothing
    { t with
      affectsReturn := fromReturn.getD (parameter i) false
      contentsAffectReturn := fromReturn.getD (contents i) false
      mayBeNonUniform := after.getD mayBeNonUniform false
      isWrittenInFlow := after.getD start false
      sources := (List.range count).flatMap fun j =>
        (if after.getD (parameter j) false then [(j, false)] else []) ++ if after.getD (contents j) false then [(j, true)] else [] }
  ({ tags with returnsNonUniform := fromReturn.getD mayBeNonUniform false, parameters }, diagnostics)

/-- The diagnostics of all functions, each of which comes after those that it calls: “functions must be analyzed from the leaves upwards”. -/
def diagnose (p : Program) : List Diagnostic :=
  let hasSubgroupScope := p.types.features.supported.contains .subgroup_uniformity
  let of (scope : Scope) : List Diagnostic :=
    (p.functions.foldl (init := (([] : List (String × Tags)), ([] : List Diagnostic))) fun (tags, found) f =>
      let (own, more) := analyze scope hasSubgroupScope tags p.types f
      ((f.name, own) :: tags, found ++ more)).2
  (of .whole ++ if hasSubgroupScope then of .subgroup else []).eraseDups

end Shaders.Wgsl.Uniformity
