/-!
# Parsers that go from left to right

A parser with states and a stack, for any grammar without abbreviations: what each state does with a token is a table that a generator
writes, LALR(1) for WGSL. The scanner is asked for the next token with what has been read, for in WGSL which tokens there are depends
on the state that this led to (§3.1).

Nothing has to be believed of the table: `run` takes what a production says from the stack only if it is there. So what it gives is a
tree of the grammar (`parse_derives`), and its leaves are the tokens of the text, each of them once and in their order (`parse_scans`),
whatever the table says. -/

namespace Shaders.Syntax

/-- A token, or what stands left of a colon in a grammar. -/
inductive Symbol (T N : Type) where
  | token (is : T)
  | list (is : N)
deriving DecidableEq, Repr

/-- What a nonterminal is in the text: one of its rules, or what an abbreviation in a rule stands for. -/
inductive Role where
  | rule
  /-- `( a | b )` -/
  | group
  /-- `x ?` -/
  | optional
  /-- `x *` or `x +` -/
  | many
deriving DecidableEq, Repr

/-- What a text is read as. `T` are the tokens of the grammar, and `P` its productions. -/
inductive Tree (T P : Type) where
  /-- A token with its characters, and where it begins. -/
  | token (is : T) (text : String) (place : Nat)
  /-- What a production says, with a tree for each of its symbols. -/
  | node (production : P) (parts : List (Tree T P))
deriving Repr, Inhabited

mutual
/-- The tokens of a tree from left to right, each with its characters and its place. -/
def Tree.leaves {T P : Type} : Tree T P → List (T × String × Nat)
  | .token t text place => [(t, text, place)]
  | .node _ parts => Tree.leavesOfAll parts

/-- The tokens of trees that stand one behind the other. -/
def Tree.leavesOfAll {T P : Type} : List (Tree T P) → List (T × String × Nat)
  | [] => []
  | tree :: trees => tree.leaves ++ Tree.leavesOfAll trees
end

theorem Tree.leavesOfAll_append {T P : Type} (a b : List (Tree T P)) :
    Tree.leavesOfAll (a ++ b) = Tree.leavesOfAll a ++ Tree.leavesOfAll b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp only [List.cons_append, Tree.leavesOfAll, ih, List.append_assoc]

/-- What the productions of a grammar say. -/
structure Grammar (T N P : Type) where
  left : P → N
  right : P → List (Symbol T N)

/-! ## The trees of a grammar -/

mutual
/-- A tree that has the form of a symbol. -/
inductive Derives {T N P : Type} (g : Grammar T N P) : Symbol T N → Tree T P → Prop where
  | token (t : T) (text : String) (place : Nat) : Derives g (.token t) (.token t text place)
  | node (p : P) (parts : List (Tree T P)) : DerivesAll g (g.right p) parts → Derives g (.list (g.left p)) (.node p parts)

/-- Trees that have the forms of symbols, one for each. -/
inductive DerivesAll {T N P : Type} (g : Grammar T N P) : List (Symbol T N) → List (Tree T P) → Prop where
  | nil : DerivesAll g [] []
  | cons {s : Symbol T N} {t : Tree T P} {symbols : List (Symbol T N)} {trees : List (Tree T P)} :
    Derives g s t → DerivesAll g symbols trees → DerivesAll g (s :: symbols) (t :: trees)
end

theorem DerivesAll.append {T N P : Type} {g : Grammar T N P} {a b : List (Symbol T N)} {s t : List (Tree T P)}
    (h : DerivesAll g a s) (k : DerivesAll g b t) : DerivesAll g (a ++ b) (s ++ t) := by
  induction a generalizing s with
  | nil => cases h; exact k
  | cons _ _ ih => cases h with | cons first rest => exact .cons first (ih rest)

/-! ## The parser -/

/-- A state of a parser, as a generator writes it. -/
structure State (T N P : Type) where
  /-- The tokens that it takes, each with the state after it. -/
  shifts : List (T × Nat)
  /-- The productions that have been read whole, each with what can follow: whether the end of the text, and which tokens. -/
  reduces : List (P × Bool × List T)
  /-- The state after a nonterminal that was read from here. -/
  after : List (N × Nat)
  /-- Whether the text can be over. -/
  isEnd : Bool

/-- What a state does with a token, or with the end of the text. -/
inductive Action (P : Type) where
  | shift (to : Nat)
  | reduce (production : P)
  | accept
  | refuse
deriving Repr, Inhabited

def State.action {T N P : Type} [DecidableEq T] (s : State T N P) : Option T → Action P
  | none => if s.isEnd then .accept else match s.reduces.find? (·.2.1) with
    | some (p, _) => .reduce p
    | none => .refuse
  | some t => match s.shifts.find? (·.1 = t) with
    | some (_, to) => .shift to
    | none => match s.reduces.find? (·.2.2.contains t) with
      | some (p, _) => .reduce p
      | none => .refuse

/-- What has been read: the states with the trees that led to them, the last one first. -/
abbrev Stack (T N P : Type) := List (Nat × Symbol T N × Tree T P)

/-- The state on top of a stack; the first one is where nothing has been read. -/
def top {T N P : Type} : Stack T N P → Nat
  | [] => 0
  | (state, _) :: _ => state

/-- What drives a parser: the tables of its states, and the scanner. `σ` is what is left of the text, and `ε` why something is no
text of the language. -/
structure Driver (T N P σ ε : Type) where
  grammar : Grammar T N P
  /-- What a whole text is. -/
  start : N
  action : (state : Nat) → Option T → Action P
  after : (state : Nat) → N → Option Nat
  /-- The next token behind what has been read, with its characters and its place, or none at the end. -/
  scan : Stack T N P → σ → Except ε (Option (T × String × Nat) × σ)
  /-- What is wrong when a state takes no such token: its place, and none at the end. -/
  refused : (state : Nat) → σ → Option (T × String × Nat) → ε
  /-- What is wrong when the table is no table of this grammar. -/
  broken : ε

/-- Take the trees for some symbols from the stack, the last symbol first, if they are there. -/
def take {T N P : Type} [DecidableEq T] [DecidableEq N] :
    (symbols : List (Symbol T N)) → Stack T N P → List (Tree T P) → Option (List (Tree T P) × Stack T N P)
  | [], stack, trees => some (trees, stack)
  | s :: symbols, (_, own, tree) :: stack, trees => if s = own then take symbols stack (tree :: trees) else none
  | _ :: _, [], _ => none

variable {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]

omit [DecidableEq T] [DecidableEq N] in
/-- Whether a parser with these tables goes on with a token: whether, of what has been read, it makes what it can with the token as the next one, and
then takes it. A state alone can say yes where this says no, for in LALR(1) it has forgotten how it was reached. `made` has the states that this has made
itself, the last one first, and `stack` is what is left of what has been read below them. -/
def goesOn (action : Nat → Option T → Action P) (after : Nat → N → Option Nat) (g : Grammar T N P) (t : T) :
    (fuel : Nat) → (made : List Nat) → (stack : Stack T N P) → Bool
  | 0, _, _ => false
  | fuel + 1, made, stack => match action (made.head?.getD (top stack)) (some t) with
    | .shift _ => true
    | .reduce p =>
      let count := (g.right p).length
      let stack := stack.drop (count - made.length)
      let made := made.drop count
      match after (made.head?.getD (top stack)) (g.left p) with
      | some to => goesOn action after g t fuel (to :: made) stack
      | none => false
    | _ => false

/-- Go on with a token that has been found. `fuel` is how many more steps it may take. -/
def Driver.run (d : Driver T N P σ ε) :
    (fuel : Nat) → Stack T N P → Option (T × String × Nat) → σ → Except ε (Tree T P)
  | 0, _, _, _ => .error d.broken
  | fuel + 1, stack, next, rest =>
    match d.action (top stack) (next.map (·.1)), next with
    | .shift to, some (t, text, place) => do
      let stack := (to, .token t, .token t text place) :: stack
      let (next, rest) ← d.scan stack rest
      d.run fuel stack next rest
    | .reduce p, next => match take (d.grammar.right p).reverse stack [] with
      | some (parts, stack) => match d.after (top stack) (d.grammar.left p) with
        | some to => d.run fuel ((to, .list (d.grammar.left p), .node p parts) :: stack) next rest
        | none => .error d.broken
      | none => .error d.broken
    | .accept, none => match stack with
      | [(_, s, tree)] => if s = .list d.start then .ok tree else .error d.broken
      | _ => .error d.broken
    | _, next => .error (d.refused (top stack) rest next)

/-- Parse a whole text. -/
def Driver.parse (d : Driver T N P σ ε) (fuel : Nat) (text : σ) : Except ε (Tree T P) := do
  let (next, rest) ← d.scan [] text
  d.run fuel [] next rest

/-! ## What comes out is a tree of the grammar -/

/-- Every tree of a stack has the form of its symbol. -/
def Holds (g : Grammar T N P) (stack : Stack T N P) : Prop := ∀ entry ∈ stack, Derives g entry.2.1 entry.2.2

omit [DecidableEq T] [DecidableEq N] in
theorem Holds.cons {g : Grammar T N P} {entry : Nat × Symbol T N × Tree T P} {stack : Stack T N P}
    (h : Derives g entry.2.1 entry.2.2) (k : Holds g stack) : Holds g (entry :: stack) := by
  intro e he
  cases he with
  | head => exact h
  | tail _ he => exact k e he

theorem take_derives {g : Grammar T N P} {symbols done : List (Symbol T N)} {stack left : Stack T N P}
    {trees parts : List (Tree T P)} (h : take symbols stack trees = some (parts, left)) (k : Holds g stack)
    (l : DerivesAll g done trees) : DerivesAll g (symbols.reverse ++ done) parts ∧ Holds g left := by
  induction symbols generalizing stack trees done with
  | nil =>
    simp only [take, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨l, k⟩
  | cons s symbols ih =>
    match stack with
    | [] => simp [take] at h
    | (_, own, tree) :: stack =>
      simp only [take] at h
      split at h
      · rename_i same
        subst same
        have := ih h (fun e he => k e (.tail _ he)) (.cons (k _ (.head _)) l)
        simpa using this
      · cases h

theorem Driver.run_derives (d : Driver T N P σ ε) {fuel : Nat} {stack : Stack T N P} {next : Option (T × String × Nat)} {rest : σ}
    {tree : Tree T P} (h : d.run fuel stack next rest = .ok tree) (k : Holds d.grammar stack) :
    Derives d.grammar (.list d.start) tree := by
  induction fuel generalizing stack next rest with
  | zero => simp [Driver.run] at h
  | succ fuel ih =>
    unfold Driver.run at h
    split at h
    · rename_i to t text place _
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · exact ih h (k.cons (.token t text place))
    · split at h
      · rename_i parts left ht
        split at h
        · have := take_derives ht k .nil
          rw [List.reverse_reverse, List.append_nil] at this
          exact ih h (this.2.cons (.node _ parts this.1))
        · cases h
      · cases h
    · split at h
      · split at h
        · rename_i s tree' same
          cases h
          exact same ▸ k _ (.head _)
        · cases h
      · cases h
    · cases h

/-- **What a parser gives is a tree of its grammar for a whole text**, whatever its table and its scanner are. -/
theorem Driver.parse_derives (d : Driver T N P σ ε) {fuel : Nat} {text : σ} {tree : Tree T P} (h : d.parse fuel text = .ok tree) :
    Derives d.grammar (.list d.start) tree := by
  simp only [Driver.parse, bind, Except.bind] at h
  split at h
  · cases h
  · exact d.run_derives h (fun _ he => by cases he)

/-! ## Its leaves are the tokens of the text -/

/-- The tokens that a scanner gives from a place of a text on, asked behind anything that has been read, up to the end: `next` is the first one. -/
inductive Scans (d : Driver T N P σ ε) : (next : Option (T × String × Nat)) → σ → List (T × String × Nat) → Prop where
  | done (rest : σ) : Scans d none rest []
  | more {t : T × String × Nat} {rest rest' : σ} {next : Option (T × String × Nat)} {tokens : List (T × String × Nat)} (stack : Stack T N P) :
    d.scan stack rest = .ok (next, rest') → Scans d next rest' tokens → Scans d (some t) rest (t :: tokens)

/-- The leaves of the trees of a stack, from the first one that was read to the last one. -/
def leavesOf (stack : Stack T N P) : List (T × String × Nat) := Tree.leavesOfAll (stack.reverse.map (·.2.2))

omit [DecidableEq T] [DecidableEq N] in
theorem leavesOf_cons (entry : Nat × Symbol T N × Tree T P) (stack : Stack T N P) :
    leavesOf (entry :: stack) = leavesOf stack ++ entry.2.2.leaves := by
  simp [leavesOf, Tree.leavesOfAll_append, Tree.leavesOfAll]

theorem take_leaves {symbols : List (Symbol T N)} {stack left : Stack T N P} {trees parts : List (Tree T P)}
    (h : take symbols stack trees = some (parts, left)) :
    leavesOf stack ++ Tree.leavesOfAll trees = leavesOf left ++ Tree.leavesOfAll parts := by
  induction symbols generalizing stack trees with
  | nil =>
    simp only [take, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons s symbols ih =>
    match stack with
    | [] => simp [take] at h
    | (_, own, tree) :: stack =>
      simp only [take] at h
      split at h
      · rw [← ih h, leavesOf_cons, Tree.leavesOfAll, List.append_assoc]
      · cases h

theorem Driver.run_scans (d : Driver T N P σ ε) {fuel : Nat} {stack : Stack T N P} {next : Option (T × String × Nat)} {rest : σ}
    {tree : Tree T P} (h : d.run fuel stack next rest = .ok tree) :
    ∃ tokens, Scans d next rest tokens ∧ tree.leaves = leavesOf stack ++ tokens := by
  induction fuel generalizing stack next rest with
  | zero => simp [Driver.run] at h
  | succ fuel ih =>
    unfold Driver.run at h
    split at h
    · rename_i to t text place _
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i result found
        obtain ⟨tokens, scans, is⟩ := ih h
        refine ⟨(t, text, place) :: tokens, .more _ found scans, ?_⟩
        rw [is, leavesOf_cons]
        simp [Tree.leaves]
    · split at h
      · rename_i parts left ht
        split at h
        · obtain ⟨tokens, scans, is⟩ := ih h
          refine ⟨tokens, scans, ?_⟩
          have := take_leaves ht
          simp only [Tree.leavesOfAll, List.append_nil] at this
          rw [is, leavesOf_cons, this, Tree.leaves]
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h
          exact ⟨[], .done rest, by simp [leavesOf, Tree.leavesOfAll]⟩
        · cases h
      · cases h
    · cases h

/-- **The leaves of what a parser gives are the tokens of the whole text**, in their order. -/
theorem Driver.parse_scans (d : Driver T N P σ ε) {fuel : Nat} {text : σ} {tree : Tree T P} (h : d.parse fuel text = .ok tree) :
    ∃ next rest, d.scan [] text = .ok (next, rest) ∧ Scans d next rest tree.leaves := by
  simp only [Driver.parse, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result found
    obtain ⟨tokens, scans, is⟩ := d.run_scans h
    exact ⟨_, _, found, by rw [is]; simpa [leavesOf, Tree.leavesOfAll] using scans⟩

end Shaders.Syntax
