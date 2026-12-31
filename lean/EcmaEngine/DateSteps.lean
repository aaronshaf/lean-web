import EcmaEngine.Returns

/-!
# Steps that compute with integers

The date arithmetic of Temporal is made of integers: sums, products, quotients that are rounded down, remainders and comparisons. Here is what each of these gives in
one step, for any model, and what a call of an algorithm gives, so that a proof can go through such algorithms one after the other (`EcmaEngine.DateCorrect`).
-/

namespace EcmaEngine.ShortcutCorrect.Dates

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {E : Env M} {L : Locals M}

/-- An integer, as a value. -/
abbrev int (n : Int) : Value M := .math (.int n)

/-! ## Expressions -/

theorem evalArgs_one {e : Exp} {v : Value M} {es : List Exp} {vs : List (Value M)} {σ' σ'' : M.Store} (h : eval E L e σ = .ok v σ') (hs : evalArgs E L es σ' = .ok vs σ'') :
    evalArgs E L (e :: es) σ = .ok (v :: vs) σ'' := by
  by_cases hv : ∃ i, e = .var i
  · obtain ⟨i, rfl⟩ := hv
    have h : readLocal (local? L i) σ = .ok v σ' := h
    unfold readLocal at h
    show prependTo (local? L i) (evalArgs E L es σ) = _
    split at h
    · cases h
    · cases h; rw [hs]; rfl
  · have : evalArgs E L (e :: es) σ = andThen (evalArgs E L es) (eval E L e σ) := by
      cases e with
      | var i => exact absurd ⟨i, rfl⟩ hv
      | _ => rfl
    rw [this, h]
    show prependTo v (evalArgs E L es σ') = _
    rw [hs]; rfl

/-- Two integers in an expression that has two arguments. -/
theorem evalArgs_two {e f : Exp} {v w : Value M} (he : eval E L e σ = .ok v σ) (hf : eval E L f σ = .ok w σ) : evalArgs E L [e, f] σ = .ok [v, w] σ :=
  evalArgs_one he (evalArgs_one hf rfl)

theorem eval_prim {p : Notation.Prim} {es : List Exp} {vs : List (Value M)} (h : evalArgs E L es σ = .ok vs σ) : eval E L (.prim p es) σ = Prim.run p E vs σ := by
  show runPrim p E (evalArgs E L es σ) = _
  rw [h]; rfl

section
variable {e f : Exp} {a b : Int}

theorem eval_int (n : Int) : eval E L (.lit (.math n 1)) σ = .ok (int n) σ := rfl

theorem eval_add (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int b) σ) : eval E L (.prim .add [e, f]) σ = .ok (int (a + b)) σ := by
  rw [eval_prim (evalArgs_two he hf)]; rfl

theorem eval_sub (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int b) σ) : eval E L (.prim .sub [e, f]) σ = .ok (int (a - b)) σ := by
  rw [eval_prim (evalArgs_two he hf)]; rfl

theorem eval_mul (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int b) σ) : eval E L (.prim .mul [e, f]) σ = .ok (int (a * b)) σ := by
  rw [eval_prim (evalArgs_two he hf)]; rfl

theorem eval_neg (he : eval E L e σ = .ok (int a) σ) : eval E L (.prim .neg [e]) σ = .ok (int (-a)) σ := by
  rw [eval_prim (evalArgs_one he rfl)]; rfl

/-- "_x_ modulo _y_" of integers, for a positive `b`. -/
theorem eval_modulo (hb : 0 < b) (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int b) σ) :
    eval E L (.prim .modulo [e, f]) σ = .ok (int (a % b)) σ := by
  rw [eval_prim (evalArgs_two he hf)]
  show Prim.defined (if b = 0 then none else some (Math.int (Int.fmod a b))) σ = _
  rw [ite_eq_right (by omega), Int.fmod_eq_emod_of_nonneg _ (by omega)]; rfl

/-- floor(_x_ / _y_) of integers, for a positive `b`. -/
theorem eval_floor (hb : 0 < b) (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int b) σ) :
    eval E L (.prim .floor [.prim .div [e, f]]) σ = .ok (int (a / b)) σ := by
  have hb' : (b : Rat) ≠ 0 := by simpa using (show b ≠ 0 by omega)
  have hd : eval E L (.prim .div [e, f]) σ = .ok (.math (.ofRat ((a : Rat) / (b : Rat)))) σ := by
    rw [eval_prim (evalArgs_two he hf)]
    show Prim.defined (if (b : Rat) = 0 then none else some (Math.ofRat ((a : Rat) / (b : Rat)))) σ = _
    rw [ite_eq_right hb']; rfl
  rw [eval_prim (evalArgs_one hd rfl)]
  show Prim.defined ((Math.ofRat ((a : Rat) / (b : Rat))).floor.map .int) σ = _
  rw [Math.floor_eq (Math.rat?_ofRat _), Math.floor_div_intCast (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl

/-! ## Conditions -/

theorem evalAll_two {v w : Value M} (he : eval E L e σ = .ok v σ) (hf : eval E L f σ = .ok w σ) : evalAll E L [e, f] σ = .ok [v, w] σ := by
  show andThen (evalAll E L [f]) (eval E L e σ) = _
  rw [he]
  show prependTo v (andThen (.ok []) (eval E L f σ)) = _
  rw [hf]; rfl

theorem test_is {v w : Value M} (he : eval E L e σ = .ok v σ) (hf : eval E L f σ = .ok w σ) : test E L (.is e f) σ = .ok (isSame v w) σ := by
  show aboutAll areSame (evalAll E L [e, f] σ) = _
  rw [evalAll_two he hf]; rfl

theorem test_compare (op : Notation.Compare) (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int b) σ) :
    test E L (.compare op e f) σ = .ok (match op with
      | .lt => decide (a < b) | .le => decide (a ≤ b) | .gt => decide (b < a) | .ge => decide (b ≤ a) | .eq => decide (a = b) | .ne => decide (a ≠ b)) σ := by
  show aboutAll (compareTwo op) (evalAll E L [e, f] σ) = _
  rw [evalAll_two he hf]
  have lt (x y : Int) : Math.lt (.int x) (.int y) = decide (x < y) := by show Math.intLt x y = _; rw [Bool.eq_iff_iff, Math.intLt_iff, decide_eq_true_eq]
  have le (x y : Int) : Math.le (.int x) (.int y) = decide (x ≤ y) := by
    show (!Math.lt (.int y) (.int x)) = _
    rw [lt, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
  have same : Math.same (.int a) (.int b) = decide (a = b) := by
    rw [Bool.eq_iff_iff, Math.same_iff, decide_eq_true_eq]; exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
  show Res.ofExcept σ (compareValues (M := M) op (int a) (int b)) = _
  cases op with
  | lt => exact congrArg (Res.ok · σ) (lt a b)
  | le => exact congrArg (Res.ok · σ) (le a b)
  | gt => exact congrArg (Res.ok · σ) (lt b a)
  | ge => exact congrArg (Res.ok · σ) (le b a)
  | eq => exact congrArg (Res.ok · σ) same
  | ne => exact congrArg (Res.ok · σ) ((congrArg not same).trans (by rw [Bool.eq_iff_iff]; simp))
end

/-- An expression of integers, by the rules above; what it is comes out as the rules say it. -/
macro "ints" : tactic => `(tactic| repeat' first | exact rfl | exact eval_int _ | apply eval_add | apply eval_sub | apply eval_mul | apply eval_neg | (apply eval_modulo; decide) | (apply eval_floor; decide))

theorem eval_var {x : Nat} {v : Value M} (hx : local? L x = v) (ha : v ≠ .absent) : eval E L (.var x) σ = .ok v σ := by
  show readLocal (local? L x) σ = _
  rw [hx]; unfold readLocal
  split
  · exact absurd rfl ha
  · rfl

/-- What a local has: what was put there last, or what a hypothesis says. The size of the locals is a hypothesis, too. -/
macro "locals" : tactic => `(tactic| repeat first | assumption | exact local?_same _ (by simp only [size_setLocal]; omega) | refine (local?_apart _ (by decide)).trans ?_)

/-- An expression that is a local. -/
macro "the_local" : tactic => `(tactic| exact eval_var (by locals) nofun)

/-! ## What a call gives -/

/-- What a call of the algorithm `a` with these arguments gives: it has steps, takes the arguments as they are, and returns something that `Q` is so of. -/
def Gives (P : Machine.Program) (H : HostOps M) (σ : M.Store) (a : AlgId) (vs : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  ∃ q, P.def? a = some (.proc q) ∧ bindArgs false q.params vs σ = .ok vs σ ∧ Calls P H σ q vs Q

section
variable {a : AlgId} {pc d : Nat} {at_ : Notation.StepPath} {f : AlgId} {args : List Exp} {vs : List (Value M)} {Q Q₁ : Value M → M.Store → Prop}

theorem _root_.EcmaEngine.ShortcutCorrect.Returns.gives (hf : fetch P a pc = some ⟨at_, .call d (.alg f) args⟩) (ha : ∀ E, evalArgs E L args σ = .ok vs σ) (inner : Gives P H σ f vs Q₁)
    (next : ∀ v σ', Keeps σ σ' → Q₁ v σ' → Returns P H σ' a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q := by
  obtain ⟨q, hd, hb, inner⟩ := inner
  exact .call hf ha hd hb inner next

/-- The same, for an algorithm that gives one value. -/
theorem _root_.EcmaEngine.ShortcutCorrect.Returns.value {v : Value M} (hf : fetch P a pc = some ⟨at_, .call d (.alg f) args⟩) (ha : ∀ E, evalArgs E L args σ = .ok vs σ)
    (inner : Gives P H σ f vs fun w _ => w = v) (next : ∀ σ', Keeps σ σ' → Returns P H σ' a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q :=
  .gives hf ha inner fun _ σ' hk e => by rw [e]; exact next σ' hk

/-- A condition, with what it is. -/
theorem _root_.EcmaEngine.ShortcutCorrect.Returns.branch {t : Test} {skip : Nat} {b : Bool} (hf : fetch P a pc = some ⟨at_, .branch t skip⟩) (ht : ∀ E, test E L t σ = .ok b σ)
    (yes : b = true → Returns P H σ a (pc + 1) L Q) (no : b = false → Returns P H σ a (pc + 1 + skip) L Q) : Returns P H σ a pc L Q := by
  cases b with
  | true => exact .yes hf ht (yes rfl)
  | false => exact .no hf ht (no rfl)

/-- An integer that is returned. -/
theorem _root_.EcmaEngine.ShortcutCorrect.Returns.int {e : Exp} {n : Int} (hf : fetch P a pc = some ⟨at_, .ret e⟩) (he : ∀ E, Machine.eval E L e σ = .ok (int n) σ) (hq : Q (int n) σ) :
    Returns P H σ a pc L Q := .ret hf he (.refl _) hq

theorem _root_.EcmaEngine.ShortcutCorrect.Returns.jump {skip : Nat} (hf : fetch P a pc = some ⟨at_, .jump skip⟩) (next : Returns P H σ a (pc + 1 + skip) L Q) : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
    exact ⟨1 + k, w, σ'', (goes_jump hf).trans hg, hq⟩
end

/-! ## Records -/

theorem _root_.EcmaEngine.ShortcutCorrect.Keeps.alloc (σ : M.Store) (k : Name) (fs : List (Name × Value M)) : Keeps σ (M.alloc σ k fs).2 := fun r hr => by
  have ne : r ≠ (M.alloc σ k fs).1 := by rintro rfl; exact hr (M.laws.alloc_new σ k fs)
  have := M.laws.alloc_contents σ k fs r
  rwa [ite_eq_right ne] at this

/-- A Record that is made of expressions, and what is in it. -/
theorem eval_record {E : Env M} {L : Locals M} {schema : Name} {fs : List Name} {es : List Exp} {vs : List (Value M)} (hs : Nat.beq schema n%"Completion Record" = false)
    (he : evalAll E L es σ = .ok vs σ) : eval E L (.record schema fs es) σ = .ok (.record (M.alloc σ schema (fs.zip vs)).1) (M.alloc σ schema (fs.zip vs)).2 := by
  show makeRecord schema fs (evalAll E L es σ) = _
  rw [he]
  unfold makeRecord
  simp only [hs]

theorem evalAll_cons {E : Env M} {L : Locals M} {e : Exp} {es : List Exp} {v : Value M} {vs : List (Value M)} (h : eval E L e σ = .ok v σ)
    (hs : evalAll E L es σ = .ok vs σ) : evalAll E L (e :: es) σ = .ok (v :: vs) σ := by
  show andThen (evalAll E L es) (eval E L e σ) = _
  rw [h]
  show prependTo v (evalAll E L es σ) = _
  rw [hs]; rfl

theorem eval_field {E : Env M} {L : Locals M} {e : Exp} {r : Ref} {f : Name} {v : Value M} (he : eval E L e σ = .ok (.record r) σ) (hf : M.field σ r f = v)
    (ha : v ≠ .absent) : eval E L (.field e f) σ = .ok v σ := by
  show getField E f (eval E L e σ) = _
  rw [he]
  show Prim.fieldOf σ r f = _
  unfold Prim.fieldOf
  rw [hf]
  split
  · exact absurd rfl ha
  · rfl

/-- An element of a List that is written out, at an index from 0. -/
theorem eval_element {L : Locals M} {es : List Exp} {vs : List (Value M)} {i : Exp} {k : Nat} {v : Value M} (he : ∀ E : Env M, evalAll E L es σ = .ok vs σ)
    (hi : ∀ (E : Env M) (σ : M.Store), eval E L i σ = .ok (int k) σ) (hv : vs[k]? = some v) :
    ∃ σ', Keeps σ σ' ∧ ∀ E : Env M, eval E L (.index (.list es) i) σ = .ok v σ' := by
  obtain ⟨r, σ', hn, hm⟩ := newList_makes σ vs
  refine ⟨σ', Keeps.list hm, fun E => ?_⟩
  show getElement (eval E L i) (makeList (evalAll E L es σ)) = _
  rw [he E]
  show getElement (eval E L i) (Prim.newList vs σ) = _
  rw [hn]
  show elementAt r (eval E L i σ') = _
  rw [hi E σ']
  show (match M.elem σ' r k with | some v => Res.ok v σ' | none => _) = _
  rw [M.laws.elem_eq, (IsList.of hm).2, hv]

/-- `!` (§5.2.4.3) of a normal completion -/
theorem goes_must {a : AlgId} {pc d : Nat} {p : Notation.StepPath} {L : Locals M} {dst : Nat} {below : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref} {e : Exp}
    {v w : Value M} {σ' : M.Store} (hf : fetch P a pc = some ⟨p, .mustBeNormal d e⟩) (he : eval ⟨P, below, cx, ag⟩ L e σ = .ok (.completion n%"normal" v w) σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) (setLocal L d v) dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, he]; rfl

theorem _root_.EcmaEngine.ShortcutCorrect.Returns.must {a : AlgId} {pc d x : Nat} {p : Notation.StepPath} {L : Locals M} {v : Value M} {Q : Value M → M.Store → Prop}
    (hf : fetch P a pc = some ⟨p, .mustBeNormal d (.var x)⟩) (hx : local? L x = .normal v) (next : Returns P H σ a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
    exact ⟨1 + k, w, σ'', (goes_must hf (by show readLocal (local? L x) σ = _; rw [hx]; rfl)).trans hg, hq⟩

/-- What a condition says for "`_x_` is *true*" and "`_x_` is *false*". -/
theorem test_bool {E : Env M} {L : Locals M} {x : Nat} {b c : Bool} (hx : local? L x = .bool b) : test E L (.is (.var x) (.lit (.bool c))) σ = .ok (b == c) σ := by
  rw [test_is (v := .bool b) (w := .bool c) (by show readLocal _ _ = _; rw [hx]; rfl) rfl]
  cases b <;> cases c <;> rfl

theorem eval_clamp {E : Env M} {L : Locals M} {e f g : Exp} {a lo hi : Int} (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int lo) σ)
    (hg : eval E L g σ = .ok (int hi) σ) : eval E L (.prim .clamp [e, f, g]) σ = .ok (int (min (max a lo) hi)) σ := by
  rw [eval_prim (evalArgs_one he (evalArgs_one hf (evalArgs_one hg rfl)))]
  show Prim.pure (.math (((Math.int a).max (.int lo)).min (.int hi))) σ = _
  have lt (x y : Int) : Math.lt (.int x) (.int y) = decide (x < y) := by show Math.intLt x y = _; rw [Bool.eq_iff_iff, Math.intLt_iff, decide_eq_true_eq]
  have hmax : (Math.int a).max (.int lo) = .int (max a lo) := by
    unfold Math.max; rw [lt]; by_cases h : a < lo
    · rw [ite_eq_left (decide_eq_true h)]; congr 1; omega
    · rw [ite_eq_right (by simpa using h)]; congr 1; omega
  have hmin : (Math.int (max a lo)).min (.int hi) = .int (min (max a lo) hi) := by
    unfold Math.min; rw [lt]; by_cases h : hi < max a lo
    · rw [ite_eq_left (decide_eq_true h)]; congr 1; omega
    · rw [ite_eq_right (by simpa using h)]; congr 1; omega
  rw [hmax, hmin]; rfl

/-- The new Record that an expression makes has its fields. -/
theorem field_new {k : Name} {names : List Name} {vs : List (Value M)} (h : names.Nodup) (hl : names.length ≤ vs.length) (f : Name) :
    M.field (M.alloc σ k (names.zip vs)).2 (M.alloc σ k (names.zip vs)).1 f = (find? f (names.zip vs)).getD .absent :=
  M.laws.field_alloc σ k f _ (by rw [List.map_fst_zip hl]; exact h)

/-! ## Conditions with several parts -/

section
variable {c d e : Test} {b b' b'' : Bool} {σ₁ σ₂ : M.Store}

theorem test_and (hc : test E L c σ = .ok b σ₁) (hd : b = true → test E L d σ₁ = .ok b' σ₂) (hs : b = false → σ₂ = σ₁) : test E L (.and [c, d]) σ = .ok (b && b') σ₂ := by
  show ifTrue _ (test E L c σ) = _
  rw [hc]
  cases b with
  | false => rw [hs rfl]; rfl
  | true =>
    show ifTrue _ (test E L d σ₁) = _
    rw [hd rfl]
    cases b' <;> rfl

theorem test_and₃ (hc : test E L c σ = .ok b σ) (hd : test E L d σ = .ok b' σ) (he : test E L e σ = .ok b'' σ) : test E L (.and [c, d, e]) σ = .ok (b && b' && b'') σ := by
  show ifTrue _ (test E L c σ) = _
  rw [hc]
  cases b with
  | false => rfl
  | true =>
    show ifTrue _ (test E L d σ) = _
    rw [hd]
    cases b' with
    | false => rfl
    | true =>
      show ifTrue _ (test E L e σ) = _
      rw [he]
      cases b'' <;> rfl

theorem test_or (hc : test E L c σ = .ok b σ) (hd : test E L d σ = .ok b' σ) : test E L (.or [c, d]) σ = .ok (b || b') σ := by
  show ifFalse _ (test E L c σ) = _
  rw [hc]
  cases b with
  | true => rfl
  | false =>
    show ifFalse _ (test E L d σ) = _
    rw [hd]
    cases b' <;> rfl

theorem test_not (hc : test E L c σ = .ok b σ) : test E L (.not c) σ = .ok (!b) σ := by
  show negate (test E L c σ) = _
  rw [hc]; rfl
end

/-! ## Powers and Numbers -/

theorem eval_pow {e f : Exp} {a : Int} {n : Nat} (hn : (log2 a.natAbs + 1) * n ≤ 128) (hb : 64 ≤ M.limits.bigIntBits) (he : eval E L e σ = .ok (int a) σ) (hf : eval E L f σ = .ok (int n) σ) :
    eval E L (.prim .pow [e, f]) σ = .ok (int (a ^ n)) σ := by
  rw [eval_prim (evalArgs_two he hf)]
  have small : Nat.blt Prim.writtenTens ((n : Int).natAbs) = false := by
    have : n ≤ (log2 a.natAbs + 1) * n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [← Bool.not_eq_true, Nat.blt_eq]; show ¬1024 < _; omega
  have bits : Nat.ble (Prim.powerBits (.int a) n) (2 * M.limits.bigIntBits) = true := by
    rw [Nat.ble_eq]
    show (log2 a.natAbs + 1) * (n : Int).natAbs ≤ _
    rw [Int.natAbs_natCast]; omega
  show (match Math.same (.int a) (.int 10) && Nat.blt Prim.writtenTens (n : Int).natAbs with
    | true => _
    | false => (match Nat.ble (Prim.powerBits (.int a) n) (2 * M.limits.bigIntBits) with
      | true => Prim.defined ((Math.int a).pow n) σ
      | false => _)) = _
  rw [small, Bool.and_false, bits]; rfl

theorem eval_abs {e : Exp} {a : Int} (he : eval E L e σ = .ok (int a) σ) : eval E L (.prim .abs [e]) σ = .ok (int a.natAbs) σ := by
  rw [eval_prim (evalArgs_one he rfl)]; rfl

/-- ℝ(𝔽(_x_)) of an integer that has a Number. -/
theorem eval_number {e : Exp} {a : Int} (h : M.numMath (M.numOf (.int a)) = some (.int a)) (he : eval E L e σ = .ok (int a) σ) :
    eval E L (.prim .toMath [.prim .toNumber [e]]) σ = .ok (int a) σ := by
  have hn : eval E L (.prim .toNumber [e]) σ = .ok (.num (M.numOf (.int a))) σ := by rw [eval_prim (evalArgs_one he rfl)]; rfl
  rw [eval_prim (evalArgs_one hn rfl)]
  show Prim.defined (M.numMath (M.numOf (.int a))) σ = _
  rw [h]; rfl

end EcmaEngine.ShortcutCorrect.Dates
