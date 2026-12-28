import Ecma.Machine.Act
import Ecma.Machine.Config

/-!
# One step

`Machine.step` runs one instruction of the innermost activation (spec 011 FR5). It is a total function
without loops: an instruction evaluates its expressions (by structural recursion on them) and gives the
next configuration, a request for a choice, a result or a stop.

A call puts a new activation on top; a return takes one off and puts the value in the caller's local.
The machine reaches its host only when it calls an algorithm the program declares without steps
(spec 011 FR12).
-/

namespace Ecma.Machine

open Notation

variable {M : Model} {H : HostOps M}

/-- A fault at a step of an algorithm, as the reason a run stops. -/
def Fault.stop (alg : AlgId) (step : StepPath) : Fault → Stop
  | .stuck why => .stuck alg step why
  | .unsupported what => .unsupported what
  | .limit which => .limit which

/-! ## What a call runs -/

/-- An algorithm to run and its arguments. `lenient` when it is the behaviour of a built-in function:
missing arguments are *undefined* and extra ones are ignored (§18). -/
structure Target (M : Model) where
  alg : AlgId
  args : List (Value M)
  lenient : Bool := false

/-- The algorithm that defines a method for a schema: its own, or that of the closest schema above it
that has one (§5.2.2, §9.1). `fuel` bounds the depth of the hierarchy. -/
def schemaMethod (P : Program) (m : Name) : (fuel : Nat) → (schema : Name) → Option AlgId
  | 0, _ => none
  | fuel + 1, k => match P.schemas.find? k with
    | none => none
    | some s => match Ecma.find? m s.methods with
      | some a => some a
      | none => match s.parent with
        | some p => schemaMethod P m fuel p
        | none => none

/-- The first rule that is for a node with these children. -/
def ruleFor (kids : List ParseNode) : List Rule → Option Rule
  | [] => none
  | r :: rs => match presentAs kids r.optionals with
    | true => some r
    | false => ruleFor kids rs

/-- How many of the children are instances of nonterminals. -/
def countNodes : List ParseNode → Nat
  | [] => 0
  | .node .. :: ks => countNodes ks + 1
  | _ :: ks => countNodes ks

/-- The rule for an alternative and these children, if the operation has one. -/
def ruleOf (op : SdoTable) (alt : Name) (kids : List ParseNode) : Option Rule :=
  match op.rules.find? alt with
  | some rs => ruleFor kids rs
  | none => none

mutual
/-- The rule a syntax-directed operation applies to a Parse Node, and the node it is applied to. Without
a rule for the node's alternative that is the default definition of the operation if it has one, and
otherwise the rule for the only instance of a nonterminal among the children: "all chain productions have
an implicit definition for every operation … The implicit definition simply reapplies the same operation
with the same parameters, if any, to the chain production's sole right-hand side nonterminal and then
returns the result" (§5.2.3). -/
def findRule (op : SdoTable) : ParseNode → Option (Rule × ParseNode)
  | .node i a p s x y ks cs =>
    match ruleOf op a ks with
    | some r => some (r, .node i a p s x y ks cs)
    | none => match op.otherwise with
      | some r => some (r, .node i a p s x y ks cs)
      | none => match Nat.beq (countNodes ks) 1 with
        | true => findOnly op ks
        | false => none
  | _ => none
/-- `findRule` for the only instance of a nonterminal in the list. -/
def findOnly (op : SdoTable) : List ParseNode → Option (Rule × ParseNode)
  | [] => none
  | k :: ks => match findRule op k with
    | some r => some r
    | none => findOnly op ks
end

/-- The children a rule refers to, as arguments. -/
def kidArgs (tree : Ref) (kids : List ParseNode) : List Nat → List (Value M)
  | [] => []
  | i :: is => (match kids.getD i .absent with
    | .absent => .absent
    | k => .node tree k) :: kidArgs tree kids is

/-- The algorithm a call instruction runs, and with which arguments. -/
def resolve (E : Env M) (σ : M.Store) : Callee → List (Value M) → Except Fault (Target M)
  | .alg a, args => .ok ⟨a, args, false⟩
  | .method m, .record r :: args => match M.kind σ r with
    | some k => match schemaMethod E.prog m 8 k with
      | some a => .ok ⟨a, .record r :: args, false⟩
      | none => .error (.unsupported m)
    | none => .error (.stuck m)
  | .internalMethod m, .obj r :: args => match internalMethodOf E σ r m with
    | .alg a => .ok ⟨a, .obj r :: args, false⟩
    | .closure a caps => .ok ⟨a, caps ++ .obj r :: args, false⟩
    | _ => .error (.stuck m)
  | .value, .closure a caps :: args => .ok ⟨a, caps ++ args, false⟩
  | .value, .alg a :: args => .ok ⟨a, args, false⟩
  | .sdo op, .node t n :: args => match E.prog.sdos.find? op with
    | some table => match findRule table n with
      | some (r, n) => .ok ⟨r.proc, .node t n :: kidArgs t n.kids r.kids ++ args, false⟩
      | none => .error (.unsupported op)
    | none => .error (.unsupported op)
  | .builtin, [.obj f, this, .list l, newTarget] => match M.field σ f n%"Behaviour" with
    | .alg a => .ok ⟨a, this :: newTarget :: M.elems σ l, true⟩
    | .closure a caps => .ok ⟨a, caps ++ M.elems σ l, true⟩
    | _ => .error (.stuck n%"Behaviour")
  | _, _ => .error (.stuck n%"callee")

/-- The values of the parameters (§5.2): an optional one that is not given is not present, and a rest
parameter "captures all of the arguments provided following the required and optional parameters into a
List". -/
def bindArgs (lenient : Bool) : List ParamMode → List (Value M) → M.Store → Res M (List (Value M))
  | [], [], σ => .ok [] σ
  | [], _ :: _, σ => match lenient with
    | true => .ok [] σ
    | false => .fail (.stuck n%"too many arguments")
  | .rest :: _, args, σ => match Prim.newList args σ with
    | .ok v σ => .ok [v] σ
    | .fail why => .fail why
  | .required :: ps, [], σ => match lenient with
    | true => match bindArgs lenient ps [] σ with
      | .ok vs σ => .ok (.undefined :: vs) σ
      | .fail why => .fail why
    | false => .fail (.stuck n%"missing argument")
  | .optional :: ps, [], σ => match bindArgs lenient ps [] σ with
    | .ok vs σ => .ok (.absent :: vs) σ
    | .fail why => .fail why
  | _ :: ps, v :: args, σ => match bindArgs lenient ps args σ with
    | .ok vs σ => .ok (v :: vs) σ
    | .fail why => .fail why

/-- The locals of an algorithm when it starts: its parameters, then locals without a value. -/
def initialLocals (vs : List (Value M)) (size : Nat) : Locals M :=
  ⟨vs ++ List.replicate (size - vs.length) .absent⟩

/-! ## Returning -/

/-- The frames after a value is returned to the local `dst` of the innermost activation among them;
`none` when there is none: the main algorithm returned. A `resumed` mark is passed: what the frames above
it computed is what the resumed computation returns (§9.4). -/
def deliver : List (Frame M.toSorts) → (dst : Nat) → Value M → Option (List (Frame M.toSorts))
  | [], _, _ => none
  | .alg id pc L d :: fs, dst, v => some (.alg id pc (L.setIfInBounds dst v) d :: fs)
  | .resumed _ d :: fs, _, v => deliver fs d v

/-- The configuration after a value is returned to `frames`. `c` has the rest of the state. -/
def returnTo (frames : List (Frame M.toSorts)) (dst : Nat) (v : Value M) (c : Config M H) :
    StepResult M H :=
  match deliver frames dst v with
  | some fs => .next { c with frames := fs }
  | none => .done v { c with frames := [] }

/-- `returnTo` for the answer to a choice: the main algorithm is never a host operation, so there is a
caller. -/
def returnChoice (frames : List (Frame M.toSorts)) (dst : Nat) (v : Value M) (c : Config M H) :
    Option (Config M H) :=
  match deliver frames dst v with
  | some fs => some { c with frames := fs }
  | none => none

/-! ## Calling -/

/-- Start an algorithm that has steps, for the caller whose frames are `frames`. -/
def startProc (p : Proc) (args : List (Value M)) (lenient : Bool) (frames : List (Frame M.toSorts))
    (dst : Nat) (c : Config M H) : Except Fault (Config M H) :=
  match bindArgs lenient p.params args c.store with
  | .ok vs σ => .ok { c with frames := .alg p.id 0 (initialLocals vs p.size) dst :: frames, store := σ }
  | .fail why => .error why

/-- Run a call's target for the caller whose frames are `frames`; its result goes to the caller's local
`dst`. `stop` says how a fault ends the run. -/
def enter (P : Program) (H : HostOps M) (t : Target M) (frames : List (Frame M.toSorts)) (dst : Nat)
    (stop : Fault → StepResult M H) (c : Config M H) : StepResult M H :=
  match P.defs.find? t.alg with
  | some (.proc p) => match startProc p t.args t.lenient frames dst c with
    | .ok c => .next c
    | .error why => stop why
  | some .host => match H.op t.alg t.args c.steps c.store c.host with
    | .value v σ s => returnTo frames dst v { c with store := σ, host := s }
    | .call a args σ s => match P.defs.find? a with
      | some (.proc p) => match startProc p args false frames dst { c with store := σ, host := s } with
        | .ok c => .next c
        | .error why => stop why
      | some .host => stop (.stuck a)
      | none => stop (.unsupported a)
    | .choose answer => .needs fun x => match answer x with
      | some (v, σ, s) => returnChoice frames dst v { c with store := σ, host := s }
      | none => none
    | .stop why => .stop why c
  | none => stop (.unsupported t.alg)

/-- Whether a call is one more function call than the implementation allows (spec 011 FR8): the
execution context stack is full, and the callee would add to it. -/
def tooDeep (E : Env M) : Callee → Bool
  | .internalMethod m => match Nat.beq m n%"Call" || Nat.beq m n%"Construct" with
    | true => Nat.ble M.limits.callDepth E.context.length
    | false => false
  | _ => false

/-! ## The step -/

/-- Run one instruction. The innermost activation is `(alg, pc, L, dst)`, above the frames `fs`; `c` is
the whole configuration, with one more step counted. -/
def exec (P : Program) (H : HostOps M) (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat)
    (fs : List (Frame M.toSorts)) (c : Config M H) (step : StepPath) (E : Env M) :
    Instr → StepResult M H
  | .eval d e => match eval E L e c.store with
    | .ok v σ => .next { c with frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ }
    | .fail why => .stop (why.stop alg step) c
  | .setField r f e => match evalAll E L [r, e] c.store with
    | .ok [.record r, v] σ =>
      .next { c with frames := .alg alg (pc + 1) L dst :: fs, store := M.setField σ r f v }
    | .ok [.obj r, v] σ =>
      .next { c with frames := .alg alg (pc + 1) L dst :: fs, store := M.setField σ r f v }
    | .ok _ _ => .stop (.stuck alg step f) c
    | .fail why => .stop (why.stop alg step) c
  | .setElem l i e => match evalAll E L [l, i, e] c.store with
    | .ok [.list r, .math (.int (.ofNat n)), v] σ => match Nat.blt n (M.length σ r) with
      | true => .next { c with
          frames := .alg alg (pc + 1) L dst :: fs, store := M.setElem σ r n v }
      | false => .stop (.stuck alg step n%"List index") c
    | .ok _ _ => .stop (.stuck alg step n%"not a List") c
    | .fail why => .stop (why.stop alg step) c
  | .act a args => match evalArgs E L args c.store with
    | .ok vs σ => match Act.run a vs σ c.context with
      | .ok σ cx => .next { c with
          frames := .alg alg (pc + 1) L dst :: fs, store := σ, context := cx }
      | .fail why => .stop (why.stop alg step) c
    | .fail why => .stop (why.stop alg step) c
  | .call d f args => match evalArgs E L args c.store with
    | .ok vs σ => match tooDeep E f with
      | true => match Prim.newError E [.enum n%"RangeError"] σ with
        | .ok e σ => returnTo (.alg alg (pc + 1) L dst :: fs) d (.throw e) { c with store := σ }
        | .fail why => .stop (why.stop alg step) c
      | false => match resolve E σ f vs with
        | .ok t => enter P H t (.alg alg (pc + 1) L dst :: fs) d
            (fun why => .stop (why.stop alg step) c) { c with store := σ }
        | .error why => .stop (why.stop alg step) c
    | .fail why => .stop (why.stop alg step) c
  | .ret e => match eval E L e c.store with
    | .ok v σ => returnTo fs dst v { c with store := σ }
    | .fail why => .stop (why.stop alg step) c
  | .returnIfAbrupt d e => match eval E L e c.store with
    | .ok (.completion t v w) σ => match Nat.beq t n%"normal" with
      | true => .next { c with
          frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ }
      | false => returnTo fs dst (.completion t v w) { c with store := σ }
    | .ok _ _ => .stop (.stuck alg step n%"not a Completion Record") c
    | .fail why => .stop (why.stop alg step) c
  | .mustBeNormal d e => match eval E L e c.store with
    | .ok (.completion t v _) σ => match Nat.beq t n%"normal" with
      | true => .next { c with
          frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ }
      | false => .stop (.assertionFailed alg step) c
    | .ok _ _ => .stop (.stuck alg step n%"not a Completion Record") c
    | .fail why => .stop (why.stop alg step) c
  | .jump to => .next { c with frames := .alg alg to L dst :: fs }
  | .branch t no => match test E L t c.store with
    | .ok true σ => .next { c with frames := .alg alg (pc + 1) L dst :: fs, store := σ }
    | .ok false σ => .next { c with frames := .alg alg no L dst :: fs, store := σ }
    | .fail why => .stop (why.stop alg step) c
  | .next x r exit => match local? L r with
    | .rest (v :: vs) => .next { c with
        frames := .alg alg (pc + 1) ((L.setIfInBounds r (.rest vs)).setIfInBounds x v) dst :: fs }
    | .rest [] => .next { c with frames := .alg alg exit L dst :: fs }
    | _ => .stop (.stuck alg step n%"not a List") c
  | .assert t => match test E L t c.store with
    | .ok true σ => .next { c with frames := .alg alg (pc + 1) L dst :: fs, store := σ }
    | .ok false _ => .stop (.assertionFailed alg step) c
    | .fail why => .stop (why.stop alg step) c

/-- The instruction at a position of an algorithm. -/
def fetch (P : Program) (alg : AlgId) (pc : Nat) : Option Line :=
  match P.defs.find? alg with
  | some (.proc p) => p.code.toList[pc]?
  | _ => none

/-- One step of the machine (spec 011 FR5). -/
def step (P : Program) (H : HostOps M) (c : Config M H) : StepResult M H :=
  match c.frames with
  | .alg id pc L dst :: fs => match fetch P id pc with
    | some l => exec P H id pc L dst fs { c with steps := c.steps + 1 } l.at
        ⟨P, fs, c.context, c.agent⟩ l.instr
    | none => .stop (.stuck id 0 n%"no instruction") c
  | _ => .stop (.stuck 0 0 n%"nothing to run") c

end Ecma.Machine
