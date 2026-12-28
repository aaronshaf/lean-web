import EcmaEngine.Binary64.Ops

/-!
# Powers

Number::exponentiate (§6.1.6.1.3) returns "an implementation-approximated Number value" for finite operands.
Engines compute it with their own algorithms, which are not correctly rounded, so the exact model answers
only where every engine has the same answer: the power is a Number itself, or it is far outside their range
(spec 012 FR1, FR8). Elsewhere it answers nothing, and the run stops as unsupported.
-/

namespace EcmaEngine.Binary64

open Ecma

/-- What is known of _x_ to the power _n_, when `q` is its exact value: `q` itself if it is a Number, an
infinity if it is 2^1024 (a power of a power of two, which engines compute exactly) or 2^1025 and more, 0 if
it is 2^-1076 or less. The largest finite Number is below 2^1024 and the smallest positive one is 2^-1074, so
the margins are a factor of two or more. -/
def nearPower (q : Math) : Option Binary64 :=
  match ofMath q with
  | .finite s m e h => match toMath (.finite s m e h) with
    | some r => match Math.same r q with
      | true => some (.finite s m e h)
      | false => match q.abs.lt (.ofRat (mkRat 1 (2 ^ 1076))) with
        | true => some (zero s)
        | false => none
    | none => none
  | x => match q.abs.lt (.int (2 ^ 1025)) && !Math.same q.abs (.int (2 ^ 1024)) with
    | true => none
    | false => some x

/-- _a_ to the power _n_ when _n_ is beyond ±2100, so that nobody computes it: beyond the largest Number for a base of 2 and more,
and below the smallest one for a base of 1/2 and less, or the other way around for a negative _n_. Between them it is not known: a
base near 1 has any power. -/
def farPower (a : Math) (n : Int) : Option Binary64 :=
  let negative := a.lt (.int 0) && Nat.beq (Nat.mod n.natAbs 2) 1
  match a.abs.lt (.int 2), (Math.ofRat (mkRat 1 2)).lt a.abs, Math.intLt n 0 with
  | false, _, false | _, false, true => some (.inf negative)
  | false, _, true | _, false, false => some (zero negative)
  | true, true, _ => none

/-- _x_ to the power _y_, for finite operands that are not 0, where all engines agree. An odd factor in
the significand makes the power of a larger exponent than 2100 too long to be a Number or too far from
1. -/
def power (x y : Binary64) : Option Binary64 :=
  match toMath x, toMath y with
  | some a, some (.int n) => match Math.same a.abs (.int 1) with
    | true => match a, Nat.mod n.natAbs 2 with
      | .int (.negSucc _), 1 => some (ofMath (.int (-1)))
      | _, _ => some (ofMath (.int 1))
    | false => match Nat.ble n.natAbs 2100 with
      | true => match a.pow n with
        | some q => nearPower q
        | none => none
      | false => farPower a n
  | _, _ => none

/-- spec 012 FR1, FR8: a power that is a Number is that Number, one far outside the range is an infinity or
0, and any other has no answer: 10^23 lies between two Numbers, and V8 answers with the farther one. -/
theorem power_only_where_engines_agree :
    power (ofMath (.int 2)) (ofMath (.int 10)) = some (ofMath (.int 1024)) ∧
    power (ofMath (.int (-3))) (ofMath (.int 3)) = some (ofMath (.int (-27))) ∧
    power (ofMath (.int 2)) (ofMath (.int (-1074))) = some (.finite false 1 0 rfl) ∧
    power (ofMath (.int 10)) (ofMath (.int 400)) = some (.inf false) ∧
    power (ofMath (.int (-2))) (ofMath (.int (-2147483647))) = some (zero true) ∧
    power (ofRat (mkRat 1 2)) (ofMath (.int (-2147483648))) = some (.inf false) ∧
    power (ofMath (.int 10)) (ofMath (.int 23)) = none := by
  decide +kernel

end EcmaEngine.Binary64
