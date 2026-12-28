import Ecma.Meta.Decide
import Ecma.Utf16
import EcmaParse.Es2026.Checks

/-!
# Wrong parsers that the theorems refuse (spec 005 FR13)

`Parse.Sound`, `Parse.Refuses`, `Parse.Complete` and `Parse.Answered` say what is asked of a parser, as predicates of it. Here are
parsers that are wrong, each refused by one of them, and what they do not refuse yet.
-/

namespace EcmaParse.Es2026.WrongTest
open Ecma Ecma.Notation

/-- The productions of ES2026. -/
abbrev G : Prods := Ecma.Gen.Es2026.productions

/-- The goal symbols of source text. -/
abbrev goals (nt : Name) (mask : Nat) : Prop := semicolons.isGoal source nt mask = true

/-- Those of every text. -/
abbrev allGoals (goal args : Nat) : Prop := edition.isGoal semicolons semicolons goal args = true

/-- A parser that has the same answer for every source. -/
def always (o : Option Outcome) : Name → Nat → List Ch → Option Outcome := fun _ _ _ => o

/-- The parser with a limit that a program can reach: it stops at every source of more than `n` code points. -/
def upTo (n : Nat) : Name → Nat → List Ch → Option Outcome := fun nt mask src =>
  match Nat.ble src.length n with
  | true => source.run nt mask src
  | false => some .limit

/-- The parser with a pass that goes down only `depth` levels of nodes that cover others. -/
def down (depth : Nat) (goal args : Nat) (strict : Bool) (src : List Nat) : Except ParseFailure ParseNode :=
  match source.run goal args (decode 0 src) with
  | some (.tree ts t) => source.nodes roles depth goal strict (decode 0 src) ts t
  | _ => .error (.syntaxError 0)

/-- Some sources that have a parse, with how many tokens. -/
def parses (src : Utf16) (n : Nat) : Bool :=
  match source.run n%"Script" 0 (decode 0 src.units) with
  | some (.tree ts _) => Nat.beq ts.length n
  | _ => false

theorem isParse {src : Utf16} {n : Nat} (h : parses src n = true) :
    ∃ ts t, ts.length = n ∧ IsParse G source.L.U n%"Script" 0 (decode 0 src.units) ts t := by
  unfold parses at h
  split at h
  · rename_i ts t ht; exact ⟨ts, t, Nat.eq_of_beq_eq_true h, (Parse.sound ok ht).1⟩
  · cases h

/-- Whether two levels are too few for a source. -/
def isTooDeep (src : Utf16) : Bool :=
  match down 2 n%"Script" 0 false src.units with
  | .error .limit => true
  | _ => false

theorem down_limit {src : Utf16} (h : isTooDeep src = true) : down 2 n%"Script" 0 false src.units = .error .limit := by
  unfold isTooDeep at h
  split at h
  · assumption
  · cases h

/-- spec 005 FR13, spec 015 FR2, FR15: a parser that finds the same tree in every source is refused. -/
theorem not_sound : ¬ Parse.Sound G source.L.U (always (some (.tree [] (.node n%"Script.1" 0 [.absent])))) := by
  intro h
  obtain ⟨ts, t, hn, hp⟩ := isParse (src := u%";") (n := 1) (by kernel_decides)
  have := ((h rfl).2 ts t hp).1
  rw [this] at hn; cases hn

/-- spec 005 FR13, spec 015 FR2: and one that reports a syntax error for every source. -/
theorem not_refuses : ¬ Parse.Refuses G source.L.U (always (some (.syntaxError 0))) := by
  intro h
  obtain ⟨ts, t, _, hp⟩ := isParse (src := u%";") (n := 1) (by kernel_decides)
  exact h rfl ts t hp

/-- spec 005 FR13, spec 015 FR3, FR17: a parser that always stops at a limit is refused, one that says that it does not know the goal
symbol, and one with a limit that a program can reach, here after three code points. -/
theorem not_complete : ¬ Parse.Complete G source.L.U goals (always (some .limit)) ∧ ¬ Parse.Complete G source.L.U goals (always none) ∧
    ¬ Parse.Complete G source.L.U goals (upTo 3) := by
  obtain ⟨ts, t, _, hp⟩ := isParse (src := u%";;;;") (n := 4) (by kernel_decides)
  have hg : goals n%"Script" 0 := by kernel_decides
  have hl : (decode 0 u%";;;;".units).length < 2 ^ 62 := by kernel_decides
  have hu : upTo 3 n%"Script" 0 (decode 0 u%";;;;".units) = some .limit := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h hp hg hl with h | h <;> cases h
  · rcases h hp hg hl with h | h <;> cases h
  · rcases h hp hg hl with h | h <;> (rw [hu] at h; cases h)

/-- spec 005 FR13, spec 015 FR9, FR17: a parser that never knows a text is refused, one that always stops at a limit, and one whose pass
goes down two levels: `[[a]]=1` has a pattern inside of a pattern, so it needs three. -/
theorem not_answered : ¬ Parse.Answered allGoals (fun _ _ _ _ => .error (.unsupported n%"Script")) ∧
    ¬ Parse.Answered allGoals (fun _ _ _ _ => .error .limit) ∧ ¬ Parse.Answered allGoals (down 2) := by
  have hg : allGoals n%"Script" 0 := by kernel_decides
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : n%"Script" = n%"ambiguous" := h n%"Script" 0 false [] _ hg (by decide) rfl
    exact absurd this (by decide)
  · exact h n%"Script" 0 false [] _ hg (by decide) rfl
  · exact h n%"Script" 0 false u%"[[a]]=1".units _ hg (by decide) (down_limit (by kernel_decides))

/-- What is not refused yet: a parser that always says `ambiguous`, for no theorem says that a nonterminal does have two derivations when
the parser says so (spec 015 FR3). -/
theorem always_ambiguous_passes : Parse.Sound G source.L.U (always (some .ambiguous)) ∧
    Parse.Refuses G source.L.U (always (some .ambiguous)) ∧ Parse.Complete G source.L.U goals (always (some .ambiguous)) :=
  ⟨nofun, nofun, fun _ _ _ => .inr rfl⟩

end EcmaParse.Es2026.WrongTest
