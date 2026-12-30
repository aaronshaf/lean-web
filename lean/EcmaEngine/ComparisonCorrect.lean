import Ecma.Machine.Goes
import EcmaEngine.KernelProgram

/-!
# The operations that compare two values

SameType, SameValue, SameValueZero and IsStrictlyEqual (§7.2) only ask questions about two values, so lowering makes an expression of a call of one
(`Exp.same`), and a condition with it can be asked about every element of a List in one step. Here the steps that ES2026 writes for them are run, for
all values, in every model and with every host: they return what the expression has (`gives_compared`).
-/

namespace EcmaEngine.ComparisonCorrect

open Ecma Ecma.Machine KernelTest

/-- A program has the steps of ES2026 for the operations that compare two values. What else is in it makes no difference. -/
def HasThem (P : Program) : Prop := ∀ a ∈ comparing, P.def? a = Es2026.def? a

/-- spec 002 FR3, spec 011 FR4: ES2026 as a whole has them, as the notation has them and as lowering makes them. -/
theorem the_standard_has_them : HasThem es2026 := fun a _ => congrArg (Program.def? · a) Es2026.eq_lower

variable {M : Model} {H : HostOps M} {P : Program} {σ : M.Store}

theorem HasThem.fetch (h : HasThem P) {a : AlgId} (ha : a ∈ comparing) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := by
  unfold Machine.fetch
  rw [h a ha]

/-! ## What an activation returns -/

/-- The activation of `a` at the instruction `pc`, with the locals `L`, returns `v` to whatever called it, and changes nothing else. -/
def Returns (P : Program) (H : HostOps M) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) (v : Value M) : Prop :=
  ∀ cx ag dst a' pc' L' dst' below, ∃ k,
    GoesTo P H cx ag k (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ (.alg a' pc' (setLocal L' dst v) dst' :: below) σ

section
variable {a : AlgId} {pc : Nat} {p : Notation.StepPath} {L : Locals M} {v : Value M}

theorem Returns.ret {e : Exp} (hf : fetch P a pc = some ⟨p, .ret e⟩) (he : ∀ E, eval E L e σ = .ok v σ) : Returns P H σ a pc L v :=
  fun _ _ _ _ _ _ _ _ => ⟨1, goes_ret hf (he _)⟩

theorem Returns.branch {t : Test} {skip : Nat} (b : Bool) (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, test E L t σ = .ok b σ)
    (yes : b = true → Returns P H σ a (pc + 1) L v) (no : b = false → Returns P H σ a (pc + 1 + skip) L v) : Returns P H σ a pc L v :=
  fun cx ag dst a' pc' L' dst' below => by
    cases b with
    | true =>
      obtain ⟨k, hk⟩ := yes rfl cx ag dst a' pc' L' dst' below
      exact ⟨1 + k, (goes_yes hf (ht _)).trans hk⟩
    | false =>
      obtain ⟨k, hk⟩ := no rfl cx ag dst a' pc' L' dst' below
      exact ⟨1 + k, (goes_no hf (ht _)).trans hk⟩

theorem Returns.assert {t : Test} (hf : fetch P a pc = some ⟨p, .assert t⟩) (ht : ∀ E, test E L t σ = .ok true σ)
    (then_ : Returns P H σ a (pc + 1) L v) : Returns P H σ a pc L v := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, hk⟩ := then_ cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, (goes_assert hf (ht _)).trans hk⟩

theorem Returns.call {d : Nat} {f : AlgId} {args : List Exp} {vs : List (Value M)} {q : Proc} {w : Value M}
    (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩) (ha : ∀ E, evalArgs E L args σ = .ok vs σ) (hd : P.def? f = some (.proc q))
    (hs : q.shortcut = none) (hb : bindArgs false q.params vs σ = .ok vs σ) (inner : Returns P H σ q.id 0 (initialLocals vs q.size) w)
    (then_ : Returns P H σ a (pc + 1) (setLocal L d w) v) : Returns P H σ a pc L v := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨j, hj⟩ := inner cx ag d a (pc + 1) L dst (.alg a' pc' L' dst' :: below)
  obtain ⟨k, hk⟩ := then_ cx ag dst a' pc' L' dst' below
  exact ⟨1 + j + k, ((goes_call hf (ha _) hd hb (known_plain hs ..)).trans hj).trans hk⟩
end

/-! ## The questions of these operations -/

/-- A value that an alias can have. -/
def There (v : Value M) : Prop := v ≠ .absent

theorem There.read {v : Value M} (h : There v) : readLocal v σ = .ok v σ := by
  cases v <;> first | rfl | exact absurd rfl h

section
variable {E : Env M} {L : Locals M} {a b : Exp} {v w : Value M}

theorem test_is (ha : eval E L a σ = .ok v σ) (hb : eval E L b σ = .ok w σ) : test E L (.is a b) σ = .ok (isSame v w) σ := by
  simp only [test, evalAll, ha, hb, andThen, prependTo, aboutAll, areSame, Res.ofExcept]

theorem test_and {s t : Test} {x y : Bool} (hs : test E L s σ = .ok x σ) (ht : test E L t σ = .ok y σ) :
    test E L (.and [s, t]) σ = .ok (x && y) σ := by
  simp only [test, testAll, hs]
  cases x with
  | false => rfl
  | true => simp only [ifTrue, ht]; cases y <;> rfl

theorem test_or {s t : Test} {x y : Bool} (hs : test E L s σ = .ok x σ) (ht : test E L t σ = .ok y σ) :
    test E L (.or [s, t]) σ = .ok (x || y) σ := by
  simp only [test, testAny, hs]
  cases x with
  | true => rfl
  | false => simp only [ifFalse, ht]; cases y <;> rfl

theorem test_isA {t : Notation.Ty} (ha : eval E L a σ = .ok v σ) : test E L (.isA a t) σ = .ok (isA E σ t v) σ := by
  simp only [test, ha, isAOf, about, Res.ofExcept]
end

/-! ## Numbers

The three operations on Numbers ask for *NaN*, then for the two zeros, then whether both are the same. In every model that is `comparedNumbers`. -/

theorem numIs_congr {x y : M.Number} (z : M.Number) (h : M.numIs x y = true) : M.numIs x z = M.numIs y z := by
  rw [Bool.eq_iff_iff, M.laws.numIs_iff, M.laws.numIs_iff, (M.laws.numIs_iff x y).1 h]

theorem numIs_symm (x y : M.Number) : M.numIs x y = M.numIs y x := by
  rw [Bool.eq_iff_iff, M.laws.numIs_iff, M.laws.numIs_iff]; exact eq_comm

/-- The Number for 0 is neither *-0*𝔽 nor *NaN*. -/
theorem zero_is_neither {v : NumberView} (h : NumberValueFor 0 v) : v ≠ .negZero ∧ v ≠ .nan := by
  obtain ⟨c, _, rfl⟩ := h
  split
  · exact ⟨nofun, nofun⟩
  · split
    · exact ⟨nofun, nofun⟩
    · split
      · next h => exact absurd h.2 (by decide)
      · exact ⟨nofun, nofun⟩

theorem numView_zero_ne : M.numIs (M.numOf (.int 0)) M.numNegZero = false ∧ M.numIs M.numNaN (M.numOf (.int 0)) = false ∧
    M.numIs M.numNaN M.numNegZero = false := by
  have h := zero_is_neither (M.laws.numView_of (.int 0) 0 rfl)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_false_iff] <;> intro e <;> have e := (M.laws.numIs_iff _ _).1 e
  · rw [M.laws.numView_negZero] at e; exact h.1 e
  · rw [M.laws.numView_nan] at e; exact h.2 e.symm
  · rw [M.laws.numView_nan, M.laws.numView_negZero] at e; exact nomatch e

/-- What a Number is, as far as these operations ask: *NaN*, *+0*𝔽, *-0*𝔽, or none of them. -/
theorem one_of_them (x : M.Number) :
    (M.numIs x M.numNaN = true ∧ M.numIs x (M.numOf (.int 0)) = false ∧ M.numIs x M.numNegZero = false) ∨
    (M.numIs x M.numNaN = false ∧ M.numIs x (M.numOf (.int 0)) = true ∧ M.numIs x M.numNegZero = false) ∨
    (M.numIs x M.numNaN = false ∧ M.numIs x (M.numOf (.int 0)) = false ∧ M.numIs x M.numNegZero = true) ∨
    (M.numIs x M.numNaN = false ∧ M.numIs x (M.numOf (.int 0)) = false ∧ M.numIs x M.numNegZero = false) := by
  have ⟨h₁, h₂, h₃⟩ := numView_zero_ne (M := M)
  cases hn : M.numIs x M.numNaN with
  | true => exact .inl ⟨rfl, (numIs_congr _ hn).trans h₂, (numIs_congr _ hn).trans h₃⟩
  | false => cases hz : M.numIs x (M.numOf (.int 0)) with
    | true => exact .inr (.inl ⟨rfl, rfl, (numIs_congr _ hz).trans h₁⟩)
    | false => cases hm : M.numIs x M.numNegZero with
      | true => exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
      | false => exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))

/-- The three chains of conditions, as Booleans. `nx`, `zx` and `mx` say whether _x_ is *NaN*, *+0*𝔽 or *-0*𝔽, and `ny`, `zy` and `my` the same of
_y_. -/
theorem number_chains (x y : M.Number) :
    let nx := M.numIs x M.numNaN; let zx := M.numIs x (M.numOf (.int 0)); let mx := M.numIs x M.numNegZero
    let ny := M.numIs y M.numNaN; let zy := M.numIs y (M.numOf (.int 0)); let my := M.numIs y M.numNegZero
    let xy := M.numIs x y
    (bif nx && ny then true else bif zx && my then false else bif mx && zy then false else bif xy then true else false) =
      comparedNumbers .value x y ∧
    (bif nx && ny then true else bif zx && my then true else bif mx && zy then true else bif xy then true else false) =
      comparedNumbers .valueZero x y ∧
    (bif nx then false else bif ny then false else bif xy then true else bif zx && my then true else bif mx && zy then true else false) =
      comparedNumbers .strict x y := by
  have same : ∀ z, M.numIs x z = true → M.numIs x y = M.numIs y z := fun z h => by rw [numIs_congr y h, numIs_symm]
  simp only [comparedNumbers, isZero]
  have hx := one_of_them x
  have hy := one_of_them y
  have hn := same M.numNaN
  have hz := same (M.numOf (.int 0))
  have hm := same M.numNegZero
  generalize M.numIs x M.numNaN = nx at hx hn ⊢
  generalize M.numIs x (M.numOf (.int 0)) = zx at hx hz ⊢
  generalize M.numIs x M.numNegZero = mx at hx hm ⊢
  generalize M.numIs y M.numNaN = ny at hy hn ⊢
  generalize M.numIs y (M.numOf (.int 0)) = zy at hy hz ⊢
  generalize M.numIs y M.numNegZero = my at hy hm ⊢
  generalize M.numIs x y = xy at hn hz hm ⊢
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    cases xy <;> simp_all

/-! ## The operations of the standard, one by one

Each is a chain of "If …, return …", so what it returns is a chain of conditions about the two arguments. -/

/-- The locals of an operation that compares `v` and `w`, when it starts: its arguments, and one for the result of a call. -/
abbrev start (v w : Value M) (size : Nat) : Locals M := initialLocals [v, w] size

section
variable {a : AlgId} {pc : Nat} {p p' : Notation.StepPath} {L : Locals M} {v₁ v₂ : Value M}

/-- "If `t`, return `e`." -/
theorem Returns.ifThen {t : Test} {b : Bool} {e : Exp} (hf : fetch P a pc = some ⟨p, .branch t 1⟩) (ht : ∀ E, test E L t σ = .ok b σ)
    (hr : fetch P a (pc + 1) = some ⟨p', .ret e⟩) (he : ∀ E, eval E L e σ = .ok v₁ σ) (rest : Returns P H σ a (pc + 1 + 1) L v₂) :
    Returns P H σ a pc L (bif b then v₁ else v₂) :=
  .branch b hf ht (fun h => by subst h; exact .ret hr he) (fun h => by subst h; exact rest)
end

/-- The type of a language value as a number, and 0 for a value that is none. -/
def typeOf : Value M → Nat
  | .undefined => 1
  | .null => 2
  | .bool _ => 3
  | .num _ => 4
  | .big _ => 5
  | .sym _ => 6
  | .str _ => 7
  | .obj _ => 8
  | _ => 0

theorem isSame_undefined (v : Value M) : isSame v .undefined = Nat.beq (typeOf v) 1 := by
  cases v <;> first | rfl | (rename_i key; cases key <;> rfl)
theorem isSame_null (v : Value M) : isSame v .null = Nat.beq (typeOf v) 2 := by
  cases v <;> first | rfl | (rename_i key; cases key <;> rfl)

section
variable {E : Env M} {v w : Value M} {n : Nat}

theorem eval_first (hv : There v) : eval E (start v w n) (.var 0) σ = .ok v σ := by show readLocal v σ = _; exact hv.read
theorem eval_second (hw : There w) : eval E (start v w n) (.var 1) σ = .ok w σ := by show readLocal w σ = _; exact hw.read

theorem eval_bool {L : Locals M} (b : Bool) (E : Env M) : eval E L (.lit (.bool b)) σ = .ok (.bool b) σ := rfl

theorem first_isA {t : Notation.Ty} {k : Nat} (ht : ∀ v : Value M, isA E σ t v = Nat.beq (typeOf v) k) (hv : There v) :
    test E (start v w n) (.isA (.var 0) t) σ = .ok (Nat.beq (typeOf v) k) σ := by
  rw [test_isA (eval_first hv), ht]
theorem second_isA {t : Notation.Ty} {k : Nat} (ht : ∀ v : Value M, isA E σ t v = Nat.beq (typeOf v) k) (hw : There w) :
    test E (start v w n) (.isA (.var 1) t) σ = .ok (Nat.beq (typeOf w) k) σ := by
  rw [test_isA (eval_second hw), ht]
theorem first_is {l : Notation.Lit} {u : Value M} (hl : eval E (start v w n) (.lit l) σ = .ok u σ) (hv : There v) :
    test E (start v w n) (.is (.var 0) (.lit l)) σ = .ok (isSame v u) σ := test_is (eval_first hv) hl
theorem second_is {l : Notation.Lit} {u : Value M} (hl : eval E (start v w n) (.lit l) σ = .ok u σ) (hw : There w) :
    test E (start v w n) (.is (.var 1) (.lit l)) σ = .ok (isSame w u) σ := test_is (eval_second hw) hl

theorem isA_boolean (v : Value M) : isA E σ .boolean v = Nat.beq (typeOf v) 3 := by cases v <;> rfl
theorem isA_number (v : Value M) : isA E σ .number v = Nat.beq (typeOf v) 4 := by cases v <;> rfl
theorem isA_bigint (v : Value M) : isA E σ .bigint v = Nat.beq (typeOf v) 5 := by cases v <;> rfl
theorem isA_symbol (v : Value M) : isA E σ .symbol v = Nat.beq (typeOf v) 6 := by cases v <;> rfl
theorem isA_string (v : Value M) : isA E σ .string v = Nat.beq (typeOf v) 7 := by cases v <;> rfl
theorem isA_object (v : Value M) : isA E σ .object v = Nat.beq (typeOf v) 8 := by cases v <;> rfl
end

section
variable (has : HasThem P) {v w : Value M}
include has

/-- spec 011 FR4 (§7.2.7): the steps of SameType return whether both values are of one type of the language. -/
theorem sameType_steps (hv : There v) (hw : There w) : Returns P H σ n%"SameType" 0 (start v w 2) (.bool (areOfOneType v w)) := by
  have at_ := has.fetch (a := n%"SameType") (by decide)
  have h : Returns P H σ n%"SameType" 0 (start v w 2) _ :=
    .ifThen (at_ 0) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 1) (fun _ => rfl)
    (.ifThen (at_ 2) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 3) (fun _ => rfl)
    (.ifThen (at_ 4) (fun _ => test_and (first_isA isA_boolean hv) (second_isA isA_boolean hw)) (at_ 5) (fun _ => rfl)
    (.ifThen (at_ 6) (fun _ => test_and (first_isA isA_number hv) (second_isA isA_number hw)) (at_ 7) (fun _ => rfl)
    (.ifThen (at_ 8) (fun _ => test_and (first_isA isA_bigint hv) (second_isA isA_bigint hw)) (at_ 9) (fun _ => rfl)
    (.ifThen (at_ 10) (fun _ => test_and (first_isA isA_symbol hv) (second_isA isA_symbol hw)) (at_ 11) (fun _ => rfl)
    (.ifThen (at_ 12) (fun _ => test_and (first_isA isA_string hv) (second_isA isA_string hw)) (at_ 13) (fun _ => rfl)
    (.ifThen (at_ 14) (fun _ => test_and (first_isA isA_object hv) (second_isA isA_object hw)) (at_ 15) (fun _ => rfl)
    (.ret (at_ 16) fun _ => rfl))))))))
  rw [isSame_undefined, isSame_undefined, isSame_null, isSame_null] at h
  refine cast (congrArg _ ?_) h
  cases v <;> cases w <;> rfl
/-! ### Numbers -/

omit has in
theorem chain_bool (b c d : Bool) : (.bool (bif b then c else d) : Value M) = bif b then .bool c else .bool d := by cases b <;> rfl

/-- spec 011 FR4 (§6.1.6.1.14): the steps of Number::sameValue. -/
theorem numberSameValue_steps (x y : M.Number) :
    Returns P H σ n%"Number::sameValue" 0 (start (.num x) (.num y) 2) (.bool (comparedNumbers .value x y)) := by
  have at_ := has.fetch (a := n%"Number::sameValue") (by decide)
  have hv : There (.num x : Value M) := nofun
  have hw : There (.num y : Value M) := nofun
  have h : Returns P H σ n%"Number::sameValue" 0 (start (.num x) (.num y) 2) _ :=
    .ifThen (at_ 0) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 1) (fun _ => rfl)
    (.ifThen (at_ 2) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 3) (fun _ => rfl)
    (.ifThen (at_ 4) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 5) (fun _ => rfl)
    (.ifThen (at_ 6) (fun _ => test_is (eval_first hv) (eval_second hw)) (at_ 7) (fun _ => rfl) (.ret (at_ 8) fun _ => rfl))))
  rw [← (number_chains x y).1]
  repeat rw [chain_bool]
  exact h

/-- spec 011 FR4 (§6.1.6.1.15): the steps of Number::sameValueZero. -/
theorem numberSameValueZero_steps (x y : M.Number) :
    Returns P H σ n%"Number::sameValueZero" 0 (start (.num x) (.num y) 2) (.bool (comparedNumbers .valueZero x y)) := by
  have at_ := has.fetch (a := n%"Number::sameValueZero") (by decide)
  have hv : There (.num x : Value M) := nofun
  have hw : There (.num y : Value M) := nofun
  have h : Returns P H σ n%"Number::sameValueZero" 0 (start (.num x) (.num y) 2) _ :=
    .ifThen (at_ 0) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 1) (fun _ => rfl)
    (.ifThen (at_ 2) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 3) (fun _ => rfl)
    (.ifThen (at_ 4) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 5) (fun _ => rfl)
    (.ifThen (at_ 6) (fun _ => test_is (eval_first hv) (eval_second hw)) (at_ 7) (fun _ => rfl) (.ret (at_ 8) fun _ => rfl))))
  rw [← (number_chains x y).2.1]
  repeat rw [chain_bool]
  exact h

/-- spec 011 FR4 (§6.1.6.1.13): the steps of Number::equal. -/
theorem numberEqual_steps (x y : M.Number) :
    Returns P H σ n%"Number::equal" 0 (start (.num x) (.num y) 2) (.bool (comparedNumbers .strict x y)) := by
  have at_ := has.fetch (a := n%"Number::equal") (by decide)
  have hv : There (.num x : Value M) := nofun
  have hw : There (.num y : Value M) := nofun
  have h : Returns P H σ n%"Number::equal" 0 (start (.num x) (.num y) 2) _ :=
    .ifThen (at_ 0) (fun _ => first_is rfl hv) (at_ 1) (fun _ => rfl)
    (.ifThen (at_ 2) (fun _ => second_is rfl hw) (at_ 3) (fun _ => rfl)
    (.ifThen (at_ 4) (fun _ => test_is (eval_first hv) (eval_second hw)) (at_ 5) (fun _ => rfl)
    (.ifThen (at_ 6) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 7) (fun _ => rfl)
    (.ifThen (at_ 8) (fun _ => test_and (first_is rfl hv) (second_is rfl hw)) (at_ 9) (fun _ => rfl) (.ret (at_ 10) fun _ => rfl)))))
  rw [← (number_chains x y).2.2]
  repeat rw [chain_bool]
  exact h

/-! ### Values that are no Numbers -/

/-- spec 011 FR4 (§6.1.6.2.13): the steps of BigInt::equal. -/
theorem bigIntEqual_steps (x y : M.BigInt) :
    Returns P H σ n%"BigInt::equal" 0 (start (.big x) (.big y) 2) (.bool (M.bigIs x y)) := by
  have at_ := has.fetch (a := n%"BigInt::equal") (by decide)
  have h : Returns P H σ n%"BigInt::equal" 0 (start (.big x) (.big y) 2) _ :=
    .ifThen (at_ 0) (b := Math.same (.int (M.bigInt x)) (.int (M.bigInt y))) (fun _ => rfl) (at_ 1) (fun _ => rfl) (.ret (at_ 2) fun _ => rfl)
  have : M.bigIs x y = Math.same (.int (M.bigInt x)) (.int (M.bigInt y)) := by
    rw [Bool.eq_iff_iff, M.laws.bigIs_iff, Math.same_iff]; simp
  rw [this]
  refine cast (congrArg _ ?_) h
  cases Math.same (.int (M.bigInt x)) (.int (M.bigInt y)) <;> rfl

omit has in
/-- The steps of an operation that calls another one with its two arguments and returns what that returns. -/
theorem calls {a f : AlgId} {pc : Nat} {p p' : Notation.StepPath} {q : Proc} {u : Value M}
    (hf : fetch P a pc = some ⟨p, .call 2 (.alg f) [.var 0, .var 1]⟩) (hr : fetch P a (pc + 1) = some ⟨p', .ret (.var 2)⟩)
    (hd : P.def? f = some (.proc q)) (hs : q.shortcut = none) (hq : q.params = [.required, .required]) (hu : There u)
    (inner : Returns P H σ q.id 0 (start v w q.size) u) : Returns P H σ a pc (start v w 3) u :=
  .call hf (fun _ => rfl) hd hs (by rw [hq]; rfl) inner (.ret hr fun _ => by show readLocal u σ = _; exact hu.read)

omit has in
/-- What `Exp.same` has as its value, for two arguments. -/
theorem eval_same {E : Env M} {L : Locals M} {how : Sameness} {a b : Exp} (ha : eval E L a σ = .ok v σ) (hb : eval E L b σ = .ok w σ) :
    eval E L (.same how a b) σ = .ok (.bool (compared how v w)) σ := by
  show compareTwoValues how (andThen (fun σ => andThen (.ok []) (eval E L b σ)) (eval E L a σ)) = _
  rw [ha]
  show compareTwoValues how (prependTo v (andThen (.ok []) (eval E L b σ))) = _
  rw [hb]
  rfl

omit has in
theorem there_bool (b : Bool) : There (.bool b : Value M) := nofun

/-- spec 011 FR4 (§7.2.10): the steps of SameValueNonNumber, for two values of one type that is not Number. -/
theorem nonNumber_steps (ht : areOfOneType v w = true) (hn : ∀ x, v ≠ .num x) :
    Returns P H σ n%"SameValueNonNumber" 0 (start v w 3) (.bool (isSame v w)) := by
  have at_ := has.fetch (a := n%"SameValueNonNumber") (by decide)
  have hv : There v := by rintro rfl; cases ht
  have hw : There w := by rintro rfl; cases v <;> cases ht
  refine .assert (at_ 0) (fun E => ?_) ?_
  · rw [test_is (eval_same (eval_first hv) (eval_second hw)) (eval_bool true E)]
    rw [show compared .type v w = true by simp only [compared, ht]; rfl]; rfl
  have among (E : Env M) : test E (start v w 3) (.isOneOf (.var 0) [.lit .undefined, .lit .null]) σ =
      .ok (match isSame v .undefined with | true => true | false => match isSame v .null with | true => true | false => false) σ := by
    show aboutAll firstIsAmong (andThen (evalAll E _ [.lit .undefined, .lit .null]) (eval E _ (.var 0) σ)) = _
    rw [eval_first hv]; rfl
  refine .branch _ (at_ 1) among (fun h => .ret (at_ 2) fun _ => ?_) fun h₁ => ?_
  · cases v <;> cases w <;> first | (cases ht; done) | (cases h; done) | rfl
  refine .branch _ (at_ 3) (fun E => first_isA isA_bigint hv) (fun h => ?_) fun h₂ => ?_
  · cases v <;> first | (cases h; done) | skip
    cases w <;> first | (cases ht; done) | skip
    exact calls (at_ 4) (at_ 5) (has n%"BigInt::equal" (by decide)) rfl rfl (there_bool _) (bigIntEqual_steps has _ _)
  refine .branch _ (at_ 6) (fun E => first_isA isA_string hv) (fun h => ?_) fun h₃ => ?_
  · cases v <;> first | (cases h; done) | skip
    cases w <;> first | (cases ht; done) | skip
    next s t =>
    refine .branch (M.strIs s t) (at_ 7) (fun _ => rfl) (fun h => .ret (at_ 8) fun _ => ?_) fun h => .ret (at_ 9) fun _ => ?_
    all_goals show _ = Res.ok (Val.bool (M.strIs s t)) σ; rw [h]; rfl
  refine .branch _ (at_ 10) (fun E => first_isA isA_boolean hv) (fun h => ?_) fun h₄ => ?_
  · cases v <;> first | (cases h; done) | skip
    cases w <;> first | (cases ht; done) | skip
    next b c =>
    refine .branch _ (at_ 11) (fun E => test_or (test_and (first_is (eval_bool true E) hv) (second_is (eval_bool true E) hw))
      (test_and (first_is (eval_bool false E) hv) (second_is (eval_bool false E) hw))) (fun h => .ret (at_ 12) fun _ => ?_)
      fun h => .ret (at_ 13) fun _ => ?_
    all_goals (cases b <;> cases c <;> first | (cases h; done) | rfl)
  refine .branch _ (at_ 14) (fun E => test_is (eval_first hv) (eval_second hw)) (fun h => .ret (at_ 15) fun _ => ?_) fun h => .ret (at_ 16) fun _ => ?_
  all_goals rw [h]; rfl

/-! ### What the expression stands for -/

omit has in
theorem compared_number {how : Sameness} (x y : M.Number) : compared how (.num x) (.num y) = comparedNumbers how x y := by
  cases how <;> rfl

/-- The three operations that ask for the type, then compare Numbers with an operation of theirs, and the rest with SameValueNonNumber. -/
theorem dispatch {how : Sameness} {a f : AlgId} {q : Proc} (hh : how ≠ .type) (hv : There v) (hw : There w)
    (h₀ : ∃ p, fetch P a 0 = some ⟨p, .branch (.is (.same .type (.var 0) (.var 1)) (.lit (.bool false))) 1⟩)
    (h₁ : ∃ p, fetch P a 1 = some ⟨p, .ret (.lit (.bool false))⟩) (h₂ : ∃ p, fetch P a 2 = some ⟨p, .branch (.isA (.var 0) .number) 2⟩)
    (h₃ : ∃ p, fetch P a 3 = some ⟨p, .call 2 (.alg f) [.var 0, .var 1]⟩) (h₄ : ∃ p, fetch P a 4 = some ⟨p, .ret (.var 2)⟩)
    (h₅ : ∃ p, fetch P a 5 = some ⟨p, .call 2 (.alg n%"SameValueNonNumber") [.var 0, .var 1]⟩) (h₆ : ∃ p, fetch P a 6 = some ⟨p, .ret (.var 2)⟩)
    (hf : P.def? f = some (.proc q)) (hs : q.shortcut = none) (hq : q.params = [.required, .required])
    (numbers : ∀ x y, Returns P H σ q.id 0 (start (.num x) (.num y) q.size) (.bool (comparedNumbers how x y))) :
    Returns P H σ a 0 (start v w 3) (.bool (compared how v w)) := by
  obtain ⟨_, h₀⟩ := h₀; obtain ⟨_, h₁⟩ := h₁; obtain ⟨_, h₂⟩ := h₂; obtain ⟨_, h₃⟩ := h₃; obtain ⟨_, h₄⟩ := h₄; obtain ⟨_, h₅⟩ := h₅
  obtain ⟨_, h₆⟩ := h₆
  refine .branch _ h₀ (fun E => test_is (eval_same (eval_first hv) (eval_second hw)) (eval_bool false E)) (fun h => .ret h₁ fun _ => ?_) fun h => ?_
  · have : areOfOneType v w = false := by
      simp only [compared, isSame, isSameFlat] at h
      cases ht : areOfOneType v w with
      | false => rfl
      | true => rw [ht] at h; cases h
    simp only [compared, this]; rfl
  have ht : areOfOneType v w = true := by
    simp only [compared, isSame, isSameFlat] at h
    cases ht : areOfOneType v w with
    | true => rfl
    | false => rw [ht] at h; cases h
  refine .branch _ h₂ (fun E => first_isA isA_number hv) (fun h => ?_) fun h => ?_
  · cases v <;> first | (cases h; done) | skip
    cases w <;> first | (cases ht; done) | skip
    rw [compared_number]
    exact calls h₃ h₄ hf hs hq (there_bool _) (numbers _ _)
  · have hn : ∀ x, v ≠ .num x := by rintro x rfl; cases h
    have : compared how v w = isSame v w := by
      simp only [compared, ht, Bool.true_and]
      cases v <;> first | exact absurd rfl (hn _) | (cases how <;> first | exact absurd rfl hh | rfl)
    rw [this]
    exact calls h₅ h₆ (has n%"SameValueNonNumber" (by decide)) rfl rfl (there_bool _) (nonNumber_steps has ht hn)

/-- spec 011 FR4 (§7.2.8): the steps of SameValue. -/
theorem sameValue_steps (hv : There v) (hw : There w) : Returns P H σ n%"SameValue" 0 (start v w 3) (.bool (compared .value v w)) :=
  have at_ := has.fetch (a := n%"SameValue") (by decide)
  dispatch has nofun hv hw ⟨_, at_ 0⟩ ⟨_, at_ 1⟩ ⟨_, at_ 2⟩ ⟨_, at_ 3⟩ ⟨_, at_ 4⟩ ⟨_, at_ 5⟩ ⟨_, at_ 6⟩ (has n%"Number::sameValue" (by decide)) rfl rfl
    (numberSameValue_steps has)

/-- spec 011 FR4 (§7.2.9): the steps of SameValueZero. -/
theorem sameValueZero_steps (hv : There v) (hw : There w) :
    Returns P H σ n%"SameValueZero" 0 (start v w 3) (.bool (compared .valueZero v w)) :=
  have at_ := has.fetch (a := n%"SameValueZero") (by decide)
  dispatch has nofun hv hw ⟨_, at_ 0⟩ ⟨_, at_ 1⟩ ⟨_, at_ 2⟩ ⟨_, at_ 3⟩ ⟨_, at_ 4⟩ ⟨_, at_ 5⟩ ⟨_, at_ 6⟩ (has n%"Number::sameValueZero" (by decide)) rfl rfl
    (numberSameValueZero_steps has)

/-- spec 011 FR4 (§7.2.13): the steps of IsStrictlyEqual. -/
theorem isStrictlyEqual_steps (hv : There v) (hw : There w) :
    Returns P H σ n%"IsStrictlyEqual" 0 (start v w 3) (.bool (compared .strict v w)) :=
  have at_ := has.fetch (a := n%"IsStrictlyEqual") (by decide)
  dispatch has nofun hv hw ⟨_, at_ 0⟩ ⟨_, at_ 1⟩ ⟨_, at_ 2⟩ ⟨_, at_ 3⟩ ⟨_, at_ 4⟩ ⟨_, at_ 5⟩ ⟨_, at_ 6⟩ (has n%"Number::equal" (by decide)) rfl rfl
    (numberEqual_steps has)
/-! ### The four operations -/

omit has in
/-- The operation that a call of `f` is an expression for: what lowering looks up (`Lower.sameness?`). -/
theorem the_four {f : AlgId} {how : Sameness} (h : Lower.sameness? f = some how) :
    (f = n%"SameType" ∧ how = .type) ∨ (f = n%"SameValue" ∧ how = .value) ∨ (f = n%"SameValueZero" ∧ how = .valueZero) ∨
      (f = n%"IsStrictlyEqual" ∧ how = .strict) := by
  have eq : ∀ {a b : Nat}, Nat.beq a b = true → a = b := Nat.eq_of_beq_eq_true
  unfold Lower.sameness? at h
  simp only [find?] at h
  split at h
  · next e => cases h; exact .inl ⟨eq e, rfl⟩
  split at h
  · next e => cases h; exact .inr (.inl ⟨eq e, rfl⟩)
  split at h
  · next e => cases h; exact .inr (.inr (.inl ⟨eq e, rfl⟩))
  split at h
  · next e => cases h; exact .inr (.inr (.inr ⟨eq e, rfl⟩))
  · cases h

/-- What the steps of an operation return for two values, when the operation is called with them. -/
def Gives (P : Program) (H : HostOps M) (σ : M.Store) (f : AlgId) (v w u : Value M) : Prop :=
  ∃ q, P.def? f = some (.proc q) ∧ q.params = [.required, .required] ∧ Returns P H σ q.id 0 (start v w q.size) u

/-- spec 002 FR3, spec 011 FR4 (§7.2.7, §7.2.8, §7.2.9, §7.2.13): where lowering has an expression in place of a call, the steps that the standard
writes for the operation return the value of that expression, in every model, with every host and store, for all values. -/
theorem gives_compared {f : AlgId} {how : Sameness} (h : Lower.sameness? f = some how) (hv : There v) (hw : There w) :
    Gives P H σ f v w (.bool (compared how v w)) := by
  rcases the_four h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, has n%"SameType" (by decide), rfl, ?_⟩
    have h := sameType_steps (H := H) (σ := σ) has hv hw
    have : compared .type v w = areOfOneType v w := by simp only [compared, Bool.and_true]
    rw [this]; exact h
  · exact ⟨_, has n%"SameValue" (by decide), rfl, sameValue_steps has hv hw⟩
  · exact ⟨_, has n%"SameValueZero" (by decide), rfl, sameValueZero_steps has hv hw⟩
  · exact ⟨_, has n%"IsStrictlyEqual" (by decide), rfl, isStrictlyEqual_steps has hv hw⟩
end

/-- spec 011 FR4, spec 005 FR13: it matters which comparison stands for which operation. `SameValue` for `IsStrictlyEqual` gives something else for
*NaN* and itself, and for the two zeros; and so does `IsStrictlyEqual` for `SameValueZero`. -/
theorem not_one_for_another : ∃ x y : (model .v8).Number,
    compared (M := model .v8) .value (.num x) (.num x) ≠ compared .strict (.num x) (.num x) ∧
    compared (M := model .v8) .value (.num y) (.num (model .v8).numNegZero) ≠ compared .strict (.num y) (.num (model .v8).numNegZero) ∧
    compared (M := model .v8) .valueZero (.num x) (.num x) ≠ compared .strict (.num x) (.num x) :=
  ⟨(model .v8).numNaN, (model .v8).numOf (.int 0), by decide +kernel⟩

end EcmaEngine.ComparisonCorrect
