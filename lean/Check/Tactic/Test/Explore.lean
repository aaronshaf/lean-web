import Check.Kernel
import Check.Tactic.Explore

/-!
# Every run of a small program, in the kernel

`explore_runs`, `check_runs` and `conclude_runs` on a program of a few steps that tosses a coin again and again, with a host
that has one choice (spec 050 FR10). A piece of a run is five steps here, so that there are several between two choices.
-/

namespace Check.Tactic.Test.Explore

open Ecma Ecma.Notation EcmaEngine Check.Pieces

/-- The model of the runs. -/
abbrev M : Model := model .v8

/-- A host with one operation, `Toss ( )`: its value is a choice. The state is how often it was called. -/
def coin : HostOps M where
  State := Nat
  Choice := Bool
  op := fun alg _ _ σ tosses => match Nat.beq alg n%"Toss" with
    | true => .choose fun side => some (.bool side, σ, tosses + 1)
    | false => .stop (.unsupported alg)

instance : Literal.Literal coin.State := inferInstanceAs (Literal.Literal Nat)
instance : Literal.Literal coin.Choice := inferInstanceAs (Literal.Literal Bool)

/-- `Play ( )`: toss the coin for ever, and keep the heads in a List. -/
def play : Alg where
  id := n%"Play"
  clause := n%"test"
  params := []
  body := .steps [
    .let_ 1 n%"heads" (.list []),
    .repeat_ 2 [
      .let_ 0x0201 n%"side" (.call n%"Toss" []),
      .if_ 0x0202 (.is (.var n%"side") (.lit (.bool true))) [
        .act 0x020201 .append [.var n%"side", .var n%"heads"]] []]]

/-- `Toss ( )` is the host's. -/
def toss : Alg := { id := n%"Toss", clause := n%"test", params := [], body := .hostDefined }

def standard : Notation.Program where
  algs := .ofEntries [(play.id, play), (toss.id, toss)]

/-- The program parses nothing. -/
def parser : ParserOps where
  parse goal _ _ _ := .error (.unsupported goal)

def program : Machine.Program := lower standard parser

/-- The configuration before the first step. -/
def start (P : Machine.Program) : Machine.Config M coin :=
  match Machine.start P coin n%"Play" [] (0 : Nat) with
  | .ok c => c
  | .error _ => ⟨[], [], 0, M.empty, (0 : Nat), 0⟩

/-- How many heads there are in the List of `Play`. -/
def heads (c : Machine.Config M coin) : Nat :=
  match c.frames with
  | [.alg _ _ locals _] | [_, .alg _ _ locals _] => match locals.toList with
    | .list r :: _ => M.length c.store r
    | _ => 0
  | _ => 0

/-- Three tosses at most, and what is wrong: `most` heads or more. -/
def tosses (most : Nat) : Scenario .v8 coin where
  start := start
  explore := {
    offers := fun c => if Nat.blt c.host 3 then [true, false] else []
    budget := 1000
    bad := fun c => Nat.ble most (heads c) }

kernel_copy steps := Pieces.steps (p := .v8) (H := coin)
kernel_copy resume := Pieces.resume (p := .v8) (H := coin)
kernel_copy waits := Pieces.waits (p := .v8) (H := coin)

/-- The algorithms that the runs call. -/
def used : List AlgId := Check.Explore.called (tosses 4) program

literal_program Literal := lower standard parser for used

set_option explore.size 5 in
explore_runs Four := tosses 4 on program as Literal with Check.Tactic.Test.Explore in 2 parts

check_runs 1 of Four
check_runs 2 of Four
conclude_runs Four

/-- spec 050 FR10: in every run of three tosses there are fewer than four heads. -/
theorem fewer_than_four_heads : (tosses 4).Passes program := by
  rw [program, Literal.eq_lower]
  exact Four

/-! With three heads as the property there is no theorem, because one of the runs has them. -/

/-- error: a run breaks the property -/
#guard_msgs in
explore_runs Three := tosses 3 on program as Literal with Check.Tactic.Test.Explore in 2 parts

end Check.Tactic.Test.Explore
