import Shaders.Wgsl.Check.Access

/-!
# Pointers without their names

WGSL §15.2.4: “This desugaring simplifies the subsequent analyses by exposing the root identifier of the pointer directly at each of its uses.” What is loaded for
a pointer that a `let` declares gets a name of its own, and the pointer's initializer stands where the pointer is used.
-/

namespace Shaders.Wgsl.Desugar

mutual
/-- “Substitute each identifier that resolves to L with the recorded initializer expression”. -/
def replace (names : List (Nat × Term)) : Term → Term
  | .value n t => (names.lookup n).getD (.value n t)
  | .constant t v => .constant t v
  | .override n t => .override n t
  | .variable v t => .variable v t
  | .load e t => .load (replace names e) t
  | .convert e t => .convert (replace names e) t
  | .unary op e t => .unary op (replace names e) t
  | .binary op a b t => .binary op (replace names a) (replace names b) t
  | .component e i t => .component (replace names e) i t
  | .swizzle e i t => .swizzle (replace names e) i t
  | .member e m t => .member (replace names e) m t
  | .index e i t => .index (replace names e) (replace names i) t
  | .address e t => .address (replace names e) t
  | .content e t => .content (replace names e) t
  | .call site f arguments t => .call site f (replaceAll names arguments) t

def replaceAll (names : List (Nat × Term)) : List Term → List Term
  | [] => []
  | e :: rest => replace names e :: replaceAll names rest
end

/-- The next number, and the new let-declarations, the last one first. -/
abbrev Extract := StateM (Nat × List (Nat × Term))

/-- Whether an expression is a view of memory that can change: its root is “a mutable variable”. -/
private def isMutable (e : Term) : Bool := match e.type? with
  | some (.ref _ _ (.is mode)) => mode ≠ .read
  | some (.swizzle ..) => true
  | _ => false

mutual
/-- “Visit each subexpression, SE, of the initializer expression of L in a postorder depth-first traversal: If SE invokes the load rule or the swizzle view load
rule during type checking, and the root identifier for the memory view or swizzle view is a mutable variable then: Create a new let-declaration, LSE,
immediately prior to L initialized with SE. Replace SE in L with a value identifier expression composed of LSE.” -/
def extract : Term → Extract Term
  | .load e t => do
    let e ← extract e
    if isMutable e then
      let (n, all) ← get
      set (n + 1, (n, Term.load e t) :: all)
      return .value n t
    else return .load e t
  | .convert e t => return .convert (← extract e) t
  | .unary op e t => return .unary op (← extract e) t
  | .binary op a b t => return .binary op (← extract a) (← extract b) t
  | .component e i t => return .component (← extract e) i t
  | .swizzle e i t => return .swizzle (← extract e) i t
  | .member e m t => return .member (← extract e) m t
  | .index e i t => return .index (← extract e) (← extract i) t
  | .address e t => return .address (← extract e) t
  | .content e t => return .content (← extract e) t
  | .call site f arguments t => return .call site f (← extractAll arguments) t
  | e => return e

def extractAll : List Term → Extract (List Term)
  | [] => return []
  | e :: rest => return (← extract e) :: (← extractAll rest)
end

/-- Whether an expression is a pointer. -/
def isPointer (e : Term) : Bool := match e.type? with
  | some (.ptr _ _ _) => true
  | _ => false

mutual
/-- A statement without uses of pointers that a `let` declares, and the pointers that are declared behind it. A number is used in one function only once, so no
scope ends for them. -/
def command (names : List (Nat × Term)) (next : Nat) : Command → List Command × List (Nat × Term) × Nat
  | .bind n e =>
    let e := replace names e
    if isPointer e then
      let (e, next, lets) := (extract e).run (next, [])
      ((lets.reverse.map fun (n, e) => .bind n e) ++ [.phony e], (n, e) :: names, next)
    else ([.bind n e], names, next)
  | .declare n t e => ([.declare n t (e.map (replace names))], names, next)
  | .assign a b => ([.assign (replace names a) (replace names b)], names, next)
  | .update a op b t => ([.update (replace names a) op (replace names b) t], names, next)
  | .phony e => ([.phony (replace names e)], names, next)
  | .call e => ([.call (replace names e)], names, next)
  | .«if» e yes no =>
    let (yes, names, next) := commands names next yes
    let (no, names, next) := commands names next no
    ([.«if» (replace names e) yes no], names, next)
  | .switch e all =>
    let (all, names, next) := cases names next all
    ([.switch (replace names e) all], names, next)
  | .loop body continuing breakIf =>
    let (body, names, next) := commands names next body
    let (continuing, names, next) := commands names next continuing
    ([.loop body continuing (breakIf.map (replace names))], names, next)
  | .block body =>
    let (body, names, next) := commands names next body
    ([.block body], names, next)
  | .«return» e => ([.«return» (e.map (replace names))], names, next)
  | .«break» => ([.«break»], names, next)
  | .«continue» => ([.«continue»], names, next)
  | .discard => ([.discard], names, next)

def commands (names : List (Nat × Term)) (next : Nat) : List Command → List Command × List (Nat × Term) × Nat
  | [] => ([], names, next)
  | c :: rest =>
    let (first, names, next) := command names next c
    let (others, names, next) := commands names next rest
    (first ++ others, names, next)

def cases (names : List (Nat × Term)) (next : Nat) : List Case → List Case × List (Nat × Term) × Nat
  | [] => ([], names, next)
  | .mk selectors body :: rest =>
    let (body, names, next) := commands names next body
    let (others, names, next) := cases names next rest
    (.mk selectors body :: others, names, next)
end

/-- The body of a function without names for pointers but its parameters. -/
def body (f : Routine) : List Command := (commands [] f.count f.body).1

end Shaders.Wgsl.Desugar
