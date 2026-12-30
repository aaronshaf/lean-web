import Ecma.Loops
import Ecma.Value

/-!
# Lists of characters

The characters of a text are a List of code units or code points (§22.2.2), and its bytes are one of integers from 0 to 255. A regular expression asks two things of the same
List again for every place of a text: whether all elements are characters (§22.2.2.2), and which character came from a code unit of the String (§22.2.7.2). Here is what these
are, as functions of the elements. A model can answer both without going through the List each time (`Ops.characters`, spec 011 FR18).
-/

namespace Ecma

variable {S : Sorts}

/-- The natural numbers that a List holds. -/
def natsOf : List (Val S) → Option (List Nat)
  | [] => some []
  | .math (.int (.ofNat n)) :: vs => match natsOf vs with
    | some ns => some (n :: ns)
    | none => none
  | _ => none

/-- `natsOf` in a loop (`Ecma.eachOnto`). -/
def natsOfLoop (vs : List (Val S)) : Option (List Nat) := eachOnto (fun | .math (.int (.ofNat n)) => some n | _ => none) [] vs

@[csimp] theorem natsOf_eq : @natsOf = @natsOfLoop := by
  funext S vs
  refine eq_eachOnto _ (natsOf (S := S)) rfl (fun v vs => ?_) vs
  cases v with
  | math a => cases a with
    | int n => cases n with
      | ofNat n => cases h : natsOf vs <;> simp only [natsOf, h]
      | negSucc n => rfl
    | _ => rfl
  | _ => rfl

/-- They are all that the List has. -/
theorem of_natsOf : ∀ {vs : List (Val S)} {cs : List Nat}, natsOf vs = some cs → vs = cs.map fun c => .math (.int (.ofNat c))
  | [], _, h => by cases h; rfl
  | v :: vs, cs, h => by
    unfold natsOf at h
    split at h
    · next hv => cases hv
    · next hv =>
      cases hv
      split at h
      · next hs => cases h; rw [List.map_cons, ← of_natsOf hs]
      · cases h
    · cases h

/-- Whether a value is an integer from 0 to a number, as code units, code points and bytes are. -/
def Val.isUpTo (most : Nat) : Val S → Bool
  | .math (.int (.ofNat n)) => Nat.ble n most
  | _ => false

/-- The largest of some natural numbers, and 0 when there are none. -/
def largest (cs : List Nat) : Nat := cs.foldl Nat.max 0

theorem foldl_max_le {most : Nat} : ∀ (cs : List Nat) (n : Nat), cs.foldl Nat.max n ≤ most ↔ n ≤ most ∧ ∀ c ∈ cs, c ≤ most
  | [], n => by simp
  | c :: cs, n => by
    rw [List.foldl_cons, foldl_max_le cs, show Nat.max n c ≤ most ↔ n ≤ most ∧ c ≤ most from Nat.max_le]
    simp [and_assoc]

/-- All elements are integers from 0 to a number when they are natural numbers and the largest one is. -/
theorem all_isUpTo (most : Nat) : ∀ (vs : List (Val S)), vs.all (·.isUpTo most) = match natsOf vs with
    | some cs => Nat.ble (largest cs) most
    | none => false := by
  have each : ∀ (cs : List Nat), (cs.map fun c => (.math (.int (.ofNat c)) : Val S)).all (·.isUpTo most) = Nat.ble (largest cs) most := fun cs => by
    rw [Bool.eq_iff_iff, Nat.ble_eq, List.all_eq_true]
    unfold largest
    rw [foldl_max_le]
    simp [Val.isUpTo]
  intro vs
  cases h : natsOf vs with
  | some cs => rw [of_natsOf h]; exact each cs
  | none =>
    simp only
    induction vs with
    | nil => cases h
    | cons v vs ih =>
      rw [List.all_cons]
      unfold natsOf at h
      split at h
      · next hv => cases hv
      · next n vs' hv =>
        cases hv
        split at h
        · cases h
        · next hs => rw [ih hs, Bool.and_false]
      · next none_ =>
        have : v.isUpTo most = false := by
          unfold Val.isUpTo
          split
          · exact (none_ _ vs rfl).elim
          · rfl
        rw [this, Bool.false_and]

/-- The index of the character that was obtained from element `unit` of a String: characters beyond U+FFFF were obtained from
two elements. -/
def characterAt : (unit i : Nat) → List Nat → Nat
  | _, i, [] => i
  | unit, i, c :: cs => match Nat.ble c 0xFFFF, unit with
    | _, 0 => i
    | true, unit + 1 => characterAt unit (i + 1) cs
    | false, 1 => i
    | false, unit + 2 => characterAt unit (i + 1) cs

/-- spec 011 FR2: both elements of a surrogate pair were the same character, and past the end there is none. -/
example : [0, 1, 2, 3, 4, 9].map (characterAt · 0 [0x61, 0x1F600, 0x62]) = [0, 1, 1, 2, 3, 3] := by decide

/-- What a List of characters is asked for: the largest one, and the index of the one that was obtained from element `unit` of a String. There is no answer when
an element is no natural number. -/
def charactersOf (unit : Nat) (vs : List (Val S)) : Option (Nat × Nat) :=
  match natsOf vs with
  | some cs => some (largest cs, characterAt unit 0 cs)
  | none => none

end Ecma
