import Ecma.Machine.Prim.Run
import EcmaEngine.BigIntCorrect

/-!
# The operations that put Strings together

"The String type is the set of all ordered sequences of zero or more 16-bit unsigned integer values (“elements”) up to a maximum length
of 2^53 - 1 elements" (§6.1.4), but an implementation has a limit, and so has our representation, which is below that of the engines
(spec 011 FR8). These theorems say what the primitives give for all parts: the code units of all of them in order, and one of the two
limits exactly where a String would have more code units than that.

After the statements come implementations that they refuse (spec 005 FR13).
-/

namespace EcmaEngine.StringCorrect

open Ecma Ecma.Machine Ecma.Machine.Prim
open EcmaEngine.BigIntCorrect (Primitive givesUp)

variable {M : Model}

/-- For these arguments `f` gives the String with the code units `us`. Where the implementation has none that long, it reaches the
implementation's limit, and where only the representation has none, the limit with that name. -/
def Gives (f : Primitive M) (args : List (Value M)) (σ : M.Store) (us : List Nat) : Prop :=
  ∀ E : Env M,
    (us.length ≤ M.limits.stringLength → us.length ≤ Utf16.maxLength → ∃ s, f E args σ = .ok (.str s) σ ∧ M.strUnits s = us) ∧
    (us.length ≤ M.limits.stringLength → Utf16.maxLength < us.length → f E args σ = .fail (.limit n%"representation of a String") σ) ∧
    (M.limits.stringLength < us.length → f E args σ = .fail (.limit n%"String length") σ)

/-- The code units that a part of a string-concatenation stands for: those of a String, one code unit, or a List of them. -/
inductive Part (σ : M.Store) : Value M → List Nat → Prop where
  | string (s : M.Str) : Part σ (.str s) (M.strUnits s)
  | unit {u : Nat} (h : u < 65536) : Part σ (.math (.int u)) [u]
  | list {r : Ref} {us : List Nat} (h : M.elems σ r = us.map nat) (hu : ∀ u ∈ us, u < 65536) : Part σ (.list r) us

/-- The parts, one after the other. -/
inductive Parts (σ : M.Store) : List (Value M) → List Nat → Prop where
  | nil : Parts σ [] []
  | cons {v : Value M} {vs : List (Value M)} {us vus : List Nat} (h : Part σ v us) (hs : Parts σ vs vus) : Parts σ (v :: vs) (us ++ vus)

/-- "the string-concatenation of" some parts (§6.1.4). -/
def Concatenates (f : Primitive M) : Prop := ∀ (σ : M.Store) (args : List (Value M)) (us : List Nat), Parts σ args us → Gives f args σ us

/-- "the String value formed by concatenating all the element Strings of" a List "with each adjacent pair of Strings separated with" a
String or a code unit (§25.5.4.5). -/
def Joins (f : Primitive M) : Prop :=
  ∀ (σ : M.Store) (r : Ref) (ss : List M.Str) (v : Value M) (us : List Nat), M.elems σ r = ss.map .str → Part σ v us →
    (∀ l, v ≠ .list l) → Gives f [.list r, v] σ (us.intercalate (ss.map M.strUnits))

/-- `n` code units: those of `us` again and again. -/
def cycled (us : List Nat) (n : Nat) : List Nat := (List.range n).map fun i => us.getD (i % us.length) 0

/-- "the String value consisting of repeated concatenations of" a String "truncated to length" `n` (§22.1.3.17.2). There is none for the
empty String, unless `n` is 0. -/
def Repeats (f : Primitive M) : Prop :=
  ∀ (σ : M.Store) (s : M.Str) (n : Nat), M.strUnits s ≠ [] ∨ n = 0 → Gives f [.str s, nat n] σ (cycled (M.strUnits s) n)

/-- The same as a part of a String with `total` code units: the limits are about that one, and there are none below. -/
def RepeatsWithin (f : Primitive M) : Prop :=
  ∀ (E : Env M) (σ : M.Store) (s : M.Str) (n total : Nat), M.strUnits s ≠ [] ∨ n = 0 → n ≤ total →
    (total ≤ M.limits.stringLength → total ≤ Utf16.maxLength →
      ∃ t, f E [.str s, nat n, nat total] σ = .ok (.str t) σ ∧ M.strUnits t = cycled (M.strUnits s) n) ∧
    (M.limits.stringLength < total → f E [.str s, nat n, nat total] σ = .fail (.limit n%"String length") σ)

/-! ## The proofs -/

theorem tooLong_none {n : Nat} (h : n ≤ M.limits.stringLength) (h' : n ≤ Utf16.maxLength) : tooLong M n = none := by
  unfold tooLong
  rw [Nat.ble_eq.mpr h, Nat.ble_eq.mpr h']

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega

theorem tooLong_representation {n : Nat} (h : n ≤ M.limits.stringLength) (h' : Utf16.maxLength < n) :
    tooLong M n = some (.limit n%"representation of a String") := by
  unfold tooLong
  rw [Nat.ble_eq.mpr h, ble_false h']

theorem tooLong_limit {n : Nat} (h : M.limits.stringLength < n) : tooLong M n = some (.limit n%"String length") := by
  unfold tooLong
  rw [ble_false h]

/-- A primitive that asks `tooLong` first, about the length that its result has, gives what it is to give. -/
theorem gives_of {f : Primitive M} {args : List (Value M)} {σ : M.Store} {us : List Nat} {s : M.Str} (hs : M.strUnits s = us)
    (h : ∀ E, f E args σ = match tooLong M us.length with | none => .ok (.str s) σ | some why => .fail why σ) : Gives f args σ us := by
  intro E
  refine ⟨fun h₁ h₂ => ⟨s, ?_, hs⟩, fun h₁ h₂ => ?_, fun h₁ => ?_⟩
  · rw [h, tooLong_none h₁ h₂]
  · rw [h, tooLong_representation h₁ h₂]
  · rw [h, tooLong_limit h₁]

theorem unitsOfVals_nat : ∀ us : List Nat, unitsOfVals (us.map nat : List (Value M)) = some us
  | [] => rfl
  | u :: us => by
    show (match unitsOfVals (us.map nat : List (Value M)) with | some us => some (u :: us) | none => none) = _
    rw [unitsOfVals_nat us]

theorem strOfPart_spec {σ : M.Store} {v : Value M} {us : List Nat} (h : Part σ v us) :
    partLength σ v = us.length ∧ ∃ s, strOfPart σ v = some s ∧ M.strUnits s = us := by
  cases h with
  | string s => exact ⟨M.laws.strLength_eq s, s, rfl, rfl⟩
  | unit h => exact ⟨rfl, _, rfl, M.laws.strUnits_of _ (by simpa using h)⟩
  | @list r _ h hu =>
    refine ⟨?_, M.strOfUnits us, ?_, M.laws.strUnits_of us hu⟩
    · show M.length σ r = _
      rw [M.laws.length_eq, h, List.length_map]
    · show (match unitsOfVals (M.elems σ r) with | some us => some (M.strOfUnits us) | none => none) = _
      rw [h, unitsOfVals_nat]

/-- The code units of some Strings, one after the other. -/
def unitsOfAll (ss : List M.Str) : List Nat := ss.flatMap M.strUnits

theorem lengthOfAll_eq : ∀ ss : List M.Str, lengthOfAll ss = (unitsOfAll ss).length
  | [] => rfl
  | s :: ss => by
    show M.strLength s + lengthOfAll ss = _
    rw [M.laws.strLength_eq, lengthOfAll_eq ss]
    simp [unitsOfAll]

theorem unitsOfAll_inPairs : ∀ ss : List M.Str, unitsOfAll (inPairs ss) = unitsOfAll ss
  | [] | [_] => rfl
  | s :: t :: ss => by
    show M.strUnits (M.strConcat s t) ++ unitsOfAll (inPairs ss) = M.strUnits s ++ (M.strUnits t ++ unitsOfAll ss)
    rw [M.laws.strUnits_concat, unitsOfAll_inPairs ss, List.append_assoc]

theorem strUnits_empty : M.strUnits (M.strOfUnits []) = [] := M.laws.strUnits_of [] fun _ h => nomatch h

theorem strUnits_foldr : ∀ ss : List M.Str, M.strUnits (ss.foldr M.strConcat (M.strOfUnits [])) = unitsOfAll ss
  | [] => strUnits_empty
  | s :: ss => by
    show M.strUnits (M.strConcat s _) = M.strUnits s ++ unitsOfAll ss
    rw [M.laws.strUnits_concat, strUnits_foldr ss]

theorem concatAll_units : ∀ (rounds : Nat) (ss : List M.Str), M.strUnits (concatAll rounds ss) = unitsOfAll ss
  | rounds, [] => by cases rounds <;> exact strUnits_empty
  | rounds, [s] => by cases rounds <;> simp [concatAll, unitsOfAll]
  | 0, s :: t :: ss => strUnits_foldr (s :: t :: ss)
  | rounds + 1, s :: t :: ss => (concatAll_units rounds (inPairs (s :: t :: ss))).trans (unitsOfAll_inPairs _)

theorem strsOfParts_spec {σ : M.Store} : ∀ {args : List (Value M)} {us : List Nat}, Parts σ args us →
    partsLength σ args = us.length ∧ ∃ ss, strsOfParts σ args = some ss ∧ unitsOfAll ss = us
  | [], _, .nil => ⟨rfl, [], rfl, rfl⟩
  | v :: vs, _, .cons (us := us) (vus := vus) h h' => by
    obtain ⟨hl, s, hs, rfl⟩ := strOfPart_spec h
    obtain ⟨hl', ss, hs', rfl⟩ := strsOfParts_spec h'
    refine ⟨?_, s :: ss, ?_, rfl⟩
    · show partLength σ v + partsLength σ vs = _
      rw [hl, hl', List.length_append]
    · unfold strsOfParts
      rw [hs, hs']

/-- spec 012 FR5, spec 011 FR8 (§6.1.4): the string-concatenation of any parts has the code units of all of them, and reaches a limit only
if they are too many. -/
theorem concatenates : Concatenates (run (M := M) .stringConcat) := by
  intro σ args us h
  obtain ⟨hl, ss, hs, hu⟩ := strsOfParts_spec h
  refine gives_of (s := concatAll 64 ss) (by rw [concatAll_units, hu]) fun E => ?_
  have hr : run .stringConcat E args σ = match tooLong M (partsLength σ args) with
      | none => (match strsOfParts σ args with | some ss => .ok (.str (concatAll 64 ss)) σ | none => badArgs σ)
      | some why => .fail why σ := rfl
  rw [hr, hl, hs]

theorem strings?_str : ∀ ss : List M.Str, strings? (ss.map .str) = some ss
  | [] => rfl
  | s :: ss => by
    show (match strings? (ss.map .str) with | some ss => some (s :: ss) | none => none) = _
    rw [strings?_str ss]

theorem separated_units (separator : M.Str) : ∀ ss : List M.Str,
    unitsOfAll (separated separator ss) = (M.strUnits separator).intercalate (ss.map M.strUnits)
  | [] => rfl
  | [s] => by simp [separated, unitsOfAll, List.intercalate]
  | s :: t :: ss => by
    show M.strUnits s ++ (M.strUnits separator ++ unitsOfAll (separated separator (t :: ss))) = _
    rw [separated_units separator (t :: ss)]
    simp [List.intercalate]

/-- spec 012 FR5, spec 011 FR8 (§25.5.4.5): the Strings of a List joined with a separator have all their code units, and a limit is reached
only if they are too many. -/
theorem joins : Joins (run (M := M) .join) := by
  intro σ r ss v us hr hv hn
  obtain ⟨sep, hu, hj⟩ : ∃ sep, M.strUnits sep = us ∧ ∀ E, run .join E [.list r, v] σ = joined (separated sep ss) σ := by
    cases hv with
    | string s =>
      refine ⟨s, rfl, fun E => ?_⟩
      show (match strings? (M.elems σ r) with | some ss => joined (separated s ss) σ | none => badArgs σ) = _
      rw [hr, strings?_str]
    | @unit u h =>
      refine ⟨M.strOfUnits [u], M.laws.strUnits_of _ (by simpa using h), fun E => ?_⟩
      show (match strings? (M.elems σ r) with | some ss => joined (separated (M.strOfUnits [u]) ss) σ | none => badArgs σ) = _
      rw [hr, strings?_str]
    | list => exact absurd rfl (hn _)
  subst hu
  refine gives_of (s := concatAll 64 (separated sep ss)) (by rw [concatAll_units, separated_units]) fun E => ?_
  rw [hj, joined, lengthOfAll_eq, separated_units]
  rfl

theorem cycled_length (us : List Nat) (n : Nat) : (cycled us n).length = n := by simp [cycled]

theorem getElem?_cycled {us : List Nat} {n i : Nat} (h : i < n) : (cycled us n)[i]? = some (us.getD (i % us.length) 0) := by
  simp [cycled, h]

/-- The first code units of a String, repeated until there are `n`. -/
theorem cycled_of_le {us : List Nat} {n : Nat} (h : n ≤ us.length) : cycled us n = us.take n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [getElem?_cycled hi, List.getElem?_take, ite_eq_left hi, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by rw [cycled_length]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- After a whole number of rounds come the same code units again. -/
theorem cycled_append {us : List Nat} {m j : Nat} (hm : us.length ∣ m) (hj : j ≤ m) :
    cycled us m ++ (cycled us m).take j = cycled us (m + j) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · rw [List.getElem?_append_left (by rw [cycled_length]; exact hi), getElem?_cycled hi, getElem?_cycled (by omega)]
  · rw [List.getElem?_append_right (by rw [cycled_length]; omega), cycled_length, List.getElem?_take]
    by_cases h : i - m < j
    · rw [ite_eq_left h, getElem?_cycled (by omega), getElem?_cycled (by omega)]
      obtain ⟨k, rfl⟩ := hm
      rw [show i % us.length = (i - us.length * k) % us.length by
        rw [← Nat.add_mul_mod_self_left (i - us.length * k) us.length k, Nat.sub_add_cancel (by omega)]]
    · rw [ite_eq_right h, List.getElem?_eq_none (by rw [cycled_length]; omega)]

theorem repeated_units {us : List Nat} {n : Nat} : ∀ (rounds m : Nat) (s : M.Str), M.strUnits s = cycled us m → m ≤ n →
    (us.length ∣ m ∨ m = n) → n ≤ 2 ^ rounds * m → M.strUnits (repeated n rounds s) = cycled us n
  | 0, m, s, hs, hm, _, hr => by
    have : m = n := by simp at hr; omega
    subst this; exact hs
  | rounds + 1, m, s, hs, hm, hd, hr => by
    have hl : M.strLength s = m := by rw [M.laws.strLength_eq, hs, cycled_length]
    unfold repeated
    rw [hl]
    by_cases h : m < n
    · rw [show Nat.blt m n = true from Nat.blt_eq.mpr h]
      have hd : us.length ∣ m := hd.resolve_right (by omega)
      have hj : min (n - m) m ≤ m := Nat.min_le_right ..
      have hu : M.strUnits (M.strConcat s (M.strSub s 0 (n - m))) = cycled us (m + min (n - m) m) := by
        rw [M.laws.strUnits_concat, M.laws.strUnits_sub, List.drop_zero, hs, ← cycled_append hd hj, List.take_eq_take_min,
          cycled_length]
      refine repeated_units rounds (m + min (n - m) m) _ hu (by omega) ?_ ?_
      · by_cases hc : n - m ≤ m
        · exact .inr (by omega)
        · exact .inl (by rw [Nat.min_eq_right (by omega)]; exact Nat.dvd_add hd hd)
      · by_cases hc : n - m ≤ m
        · rw [show m + min (n - m) m = n by omega]
          exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        · rw [show m + min (n - m) m = 2 * m by omega, ← Nat.mul_assoc, ← Nat.pow_succ]; exact hr
    · have : m = n := by omega
      subst this
      rw [show Nat.blt m m = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega]
      exact hs

/-- What `cycleWithin` gives, by what `tooLong` says of the String around it. -/
theorem cycleWithin_eq (σ : M.Store) (s : M.Str) (n total : Nat) (h : M.strUnits s ≠ [] ∨ n = 0) :
    ∃ t, M.strUnits t = cycled (M.strUnits s) n ∧
      cycleWithin s n total σ = match tooLong M total with | none => .ok (.str t) σ | some why => .fail why σ := by
  have start : M.strUnits (M.strSub s 0 n) = cycled (M.strUnits s) (min n (M.strUnits s).length) := by
    rw [M.laws.strUnits_sub, List.drop_zero, cycled_of_le (Nat.min_le_right ..), List.take_eq_take_min]
  have units : M.strUnits (repeated n (log2 n + 1) (M.strSub s 0 n)) = cycled (M.strUnits s) n := by
    refine repeated_units _ _ _ start (Nat.min_le_left ..) ?_ ?_
    · by_cases hc : n ≤ (M.strUnits s).length
      · exact .inr (Nat.min_eq_left hc)
      · exact .inl (by rw [Nat.min_eq_right (by omega)]; exact Nat.dvd_refl _)
    · rcases h with h | rfl
      · have : 0 < (M.strUnits s).length := List.length_pos_iff.mpr h
        by_cases hc : n ≤ (M.strUnits s).length
        · rw [Nat.min_eq_left hc]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        · rw [Nat.min_eq_right (by omega)]
          have hn : n < 2 ^ (log2 n + 1) := by rw [log2_eq]; exact Nat.lt_log2_self
          exact Nat.le_trans (Nat.le_of_lt hn) (Nat.le_mul_of_pos_right _ this)
      · exact Nat.zero_le _
  have hb : (Nat.beq (M.strLength s) 0 && Nat.blt 0 n) = false := by
    rw [M.laws.strLength_eq, ← Bool.not_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
    rintro ⟨h0, h1⟩
    rcases h with h | rfl
    · exact h (List.length_eq_zero_iff.mp h0)
    · omega
  refine ⟨_, units, ?_⟩
  unfold cycleWithin
  rw [hb]
  cases tooLong M total <;> rfl

/-- spec 012 FR5, spec 011 FR8 (§22.1.3.17.2, §22.1.3.18): the code units of a String again and again, as many as are asked for, and a limit
only if those are too many. -/
theorem repeats : Repeats (run (M := M) .cycle) := by
  intro σ s n h
  obtain ⟨t, ht, hc⟩ := cycleWithin_eq σ s n n h
  exact gives_of ht fun E => by rw [cycled_length]; exact hc

/-- spec 012 FR5, spec 011 FR8 (§22.1.3.17.2): what fills a String has the code units that are asked for, and the implementation's limit is
reached exactly if the String that it fills is too long. -/
theorem repeats_within : RepeatsWithin (run (M := M) .cycle) := by
  intro E σ s n total h hn
  obtain ⟨t, ht, hc⟩ := cycleWithin_eq σ s n total h
  have hr : run .cycle E [.str s, nat n, nat total] σ = cycleWithin s n total σ := by
    show cycleWithin s n (Nat.max n total) σ = _
    rw [show Nat.max n total = total from Nat.max_eq_right hn]
  rw [hr, hc]
  exact ⟨fun h₁ h₂ => ⟨t, by rw [tooLong_none h₁ h₂], ht⟩, fun h₁ => by rw [tooLong_limit h₁]⟩

/-! ## What these statements refuse -/

/-- The profile of V8, with Strings of two code units at most. -/
def short : Profile := { Profile.v8 with limits := { Profile.v8.limits with stringLength := 2 } }
abbrev S : Model := EcmaEngine.model short

/-- string-concatenation without a limit. -/
def withoutLimit : Primitive M := fun _ args σ =>
  match strsOfParts σ args with
  | some ss => .ok (.str (concatAll 64 ss)) σ
  | none => badArgs σ

/-- string-concatenation that stops one code unit too early. -/
def oneTooEarly : Primitive M := fun E args σ =>
  match Nat.ble M.limits.stringLength (partsLength σ args) with
  | true => .fail (.limit n%"String length") σ
  | false => run .stringConcat E args σ

/-- string-concatenation that calls the implementation's limit that of the representation. -/
def otherName : Primitive M := fun E args σ =>
  match run .stringConcat E args σ with
  | .fail (.limit _) σ => .fail (.limit n%"representation of a String") σ
  | r => r

/-- Joining that puts the separator before the first String too. -/
def separatorFirst : Primitive M := fun E args σ =>
  match args with
  | [.list r, .str t] => run .stringConcat E ((M.elems σ r).flatMap fun v => [.str t, v]) σ
  | args => run .join E args σ

/-- Repeating that gives whole copies only. -/
def wholeCopies : Primitive M := fun _ args σ =>
  match args with
  | [.str s, .math (.int (.ofNat n))] => .ok (.str (concatAll 64 (List.replicate (n / M.strLength s) s))) σ
  | _ => badArgs σ

theorem two (s t : S.Str) : Parts S.empty [.str s, .str t] (S.strUnits s ++ (S.strUnits t ++ [])) :=
  .cons (.string s) (.cons (.string t) .nil)

/-- spec 005 FR13, spec 012 FR5: `Concatenates` refuses a way without a limit, one that stops too early, one with the name of the other
limit, one that never answers, and one that puts the parts in another order. -/
theorem not_concatenates : ¬ Concatenates (withoutLimit (M := S)) ∧ ¬ Concatenates (oneTooEarly (M := S)) ∧
    ¬ Concatenates (otherName (M := S)) ∧ ¬ Concatenates (givesUp (M := S)) ∧
    ¬ Concatenates (fun E args σ => run (M := S) .stringConcat E args.reverse σ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h _ _ _ (two (S.strLit u%"ab") (S.strLit u%"c")) PrimResult.env).2.2 (by decide)
    cases this
  · obtain ⟨s, hs, _⟩ := (h _ _ _ (two (S.strLit u%"a") (S.strLit u%"b")) PrimResult.env).1 (by decide) (by decide)
    cases hs
  · have := (h _ _ _ (two (S.strLit u%"ab") (S.strLit u%"c")) PrimResult.env).2.2 (by decide)
    injection this with this
    injection this with this
    exact absurd this (by decide)
  · obtain ⟨s, hs, _⟩ := (h S.empty [] [] .nil PrimResult.env).1 (by decide) (by decide)
    cases hs
  · obtain ⟨s, hs, hu⟩ := (h _ _ _ (two (S.strLit u%"a") (S.strLit u%"b")) PrimResult.env).1 (by decide) (by decide)
    cases hs
    exact absurd hu (by decide)

/-- spec 005 FR13, spec 012 FR5: `Joins` refuses a way that begins with the separator, and one that never answers. -/
theorem not_joins : ¬ Joins (separatorFirst (M := S)) ∧ ¬ Joins (givesUp (M := S)) := by
  have one : ∀ {f : Primitive S}, Joins f → ∃ (r : Ref) (σ : S.Store) (s : S.Str), S.elems σ r = [.str (S.strLit u%"a")] ∧
      f PrimResult.env [.list r, .str (S.strLit u%"b")] σ = .ok (.str s) σ ∧ S.strUnits s = (u%"a").units := fun h => by
    let σ := S.setElems (S.alloc S.empty n%"List" []).2 (S.alloc S.empty n%"List" []).1 [.str (S.strLit u%"a")]
    obtain ⟨s, hs, hu⟩ := (h σ (S.alloc S.empty n%"List" []).1 [S.strLit u%"a"] (.str (S.strLit u%"b")) _ rfl (.string _)
      (fun _ => nofun) PrimResult.env).1 (by decide) (by decide)
    exact ⟨_, σ, s, rfl, hs, hu⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, σ, s, he, hs, hu⟩ := one h
    have h2 : separatorFirst PrimResult.env [.list r, .str (S.strLit u%"b")] σ = run .stringConcat PrimResult.env
        ((S.elems σ r).flatMap fun v => [.str (S.strLit u%"b"), v]) σ := rfl
    rw [h2, he] at hs
    cases hs
    exact absurd hu (by decide)
  · obtain ⟨r, σ, s, _, hs, _⟩ := one h
    cases hs

/-- spec 005 FR13, spec 011 FR8: `RepeatsWithin` refuses a way that looks at its own length only, and one that never answers. -/
theorem not_repeats_within : ¬ RepeatsWithin (fun E args σ => run (M := S) .cycle E (args.take 2) σ) ∧ ¬ RepeatsWithin (givesUp (M := S)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h PrimResult.env S.empty (S.strLit u%"a") 2 3 (.inl (by decide)) (by decide)).2 (by decide)
    cases this
  · obtain ⟨t, ht, _⟩ := (h PrimResult.env S.empty (S.strLit u%"a") 1 2 (.inl (by decide)) (by decide)).1 (by decide) (by decide)
    cases ht

/-- spec 005 FR13, spec 012 FR5: `Repeats` refuses a way that gives whole copies only, and one that never answers. -/
theorem not_repeats : ¬ Repeats (wholeCopies (M := EcmaEngine.model .v8)) ∧ ¬ Repeats (givesUp (M := EcmaEngine.model .v8)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, hs, hu⟩ := (h (EcmaEngine.model .v8).empty u%"ab" 3 (.inl (by decide)) PrimResult.env).1 (by decide) (by decide)
    cases hs
    exact absurd hu (by decide)
  · obtain ⟨s, hs, _⟩ := (h (EcmaEngine.model .v8).empty u%"ab" 3 (.inl (by decide)) PrimResult.env).1 (by decide) (by decide)
    cases hs

/-- spec 011 FR8: compiled code ends when a number is shifted by 2^32 bits or more, and no String has so many. -/
theorem no_string_is_shifted_too_far : 16 * Utf16.maxLength < 2 ^ 32 := by decide

end EcmaEngine.StringCorrect
