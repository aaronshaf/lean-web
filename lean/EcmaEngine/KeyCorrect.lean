import EcmaEngine.DecimalCorrect
import EcmaEngine.Ends
import EcmaEngine.NameCorrect
import EcmaEngine.UntilCorrect

/-!
# Property keys: what the steps make of a Number, and of the text of an array index

ToPropertyKey (§7.1.19) makes a String of a Number (§6.1.6.1.20), and an array asks ToUint32 (§7.1.7) which number a key is, which parses it as a |StringNumericLiteral|
(§7.1.4.1). Here these steps are run, as ES2026 has them: they return what `Ecma.Machine.textOfNumber` and `Ecma.Machine.parsedIndex` have.
-/

namespace EcmaEngine.ShortcutCorrect.Keys

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ListCorrect (MakesList)
open EcmaEngine.ShortcutCorrect.Dates (eval_field test_is test_compare test_not test_or test_and eval_var evalArgs_one evalArgs_two eval_prim eval_add eval_mul eval_pow eval_modulo eval_record evalAll_cons
  field_new view_int math_int)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {K : List (Frame M.toSorts) → Prop}

/-! ## The program -/

/-- The alternatives of a |StringNumericLiteral| that is made of decimal digits alone. -/
def decimals : List Name := [n%"StringNumericLiteral.2", n%"StrNumericLiteral.1", n%"StrDecimalLiteral.1", n%"StrUnsignedDecimalLiteral.4", n%"DecimalDigits.1", n%"DecimalDigits.2"] ++
  decimalDigits.map (·.1)

/-- A program has the steps of ES2026 that make a key of a Number and a Number of a key, and no early errors for decimal digits. -/
structure HasKeys (P : Machine.Program) : Prop where
  steps : ∀ a ∈ keying, P.def? a = (Es2026.def? a).map Def.plain
  names : HasNames P
  early : ∀ a ∈ decimals, P.earlyErrors.find? a = none

theorem HasKeys.fetch (has : HasKeys P) {a : AlgId} (ha : a ∈ keying) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-! ## Digits -/

theorem digitsOf_lt {radix : Nat} (hr : 0 < radix) : ∀ (fuel n : Nat) (acc : List Nat), (∀ d ∈ acc, d < radix) → ∀ d ∈ Prim.digitsOf radix fuel n acc, d < radix
  | 0, _, acc, h => by unfold Prim.digitsOf; exact h
  | fuel + 1, n, acc, h => by
    unfold Prim.digitsOf
    split
    · exact h
    · refine digitsOf_lt hr fuel _ _ fun d hd => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.mod_lt _ hr
      · exact h d hd

theorem digitUnits_lt (n : Nat) : ∀ u ∈ Prim.digitUnits 10 n, u < 65536 := by
  intro u hu
  unfold Prim.digitUnits at hu
  split at hu
  · rw [List.mem_singleton.1 hu]; decide
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
    have := digitsOf_lt (radix := 10) (by decide) _ _ [] (fun _ h => absurd h List.not_mem_nil) d hd
    unfold Prim.digitUnit
    split <;> omega

/-- The string-concatenation of two Lists of code units. -/
theorem concat_lists {E : Env M} {r₁ r₂ : Ref} {us₁ us₂ : List Nat} (h₁ : IsList σ r₁ (us₁.map Prim.nat)) (h₂ : IsList σ r₂ (us₂.map Prim.nat)) (b₁ : ∀ u ∈ us₁, u < 65536)
    (b₂ : ∀ u ∈ us₂, u < 65536) (hl : (us₁ ++ us₂).length ≤ M.limits.stringLength) :
    Prim.stringConcat E [.list r₁, .list r₂] σ = .ok (.str (M.strOfUnits (us₁ ++ us₂))) σ := by
  have length : Prim.partsLength σ [.list r₁, .list r₂] = (us₁ ++ us₂).length := by
    show M.length σ r₁ + (M.length σ r₂ + 0) = _
    rw [M.laws.length_eq, M.laws.length_eq, h₁.2, h₂.2, List.length_map, List.length_map, List.length_append]; rfl
  have parts : Prim.strsOfParts σ [.list r₁, .list r₂] = some [M.strOfUnits us₁, M.strOfUnits us₂] := by
    simp only [Prim.strsOfParts, Prim.strOfPart, h₁.2, h₂.2, unitsOfVals_nat]
  show (match Prim.tooLong M (Prim.partsLength σ [.list r₁, .list r₂]) with | none => _ | some why => _) = _
  rw [length, StringCorrect.tooLong_none hl]
  show (match Prim.strsOfParts σ [.list r₁, .list r₂] with | some ss => _ | none => _) = _
  rw [parts]
  show Res.ok (Val.str (M.strConcat (M.strOfUnits us₁) (M.strOfUnits us₂))) σ = _
  have same : M.strConcat (M.strOfUnits us₁) (M.strOfUnits us₂) = M.strOfUnits (us₁ ++ us₂) := by
    apply M.laws.strUnits_inj
    rw [M.laws.strUnits_concat, M.laws.strUnits_of _ b₁, M.laws.strUnits_of _ b₂, M.laws.strUnits_of _ fun u hu => (List.mem_append.1 hu).elim (b₁ u) (b₂ u)]
  rw [same]

/-- An element of a List in a local. -/
theorem eval_index {E : Env M} {L : Locals M} {x r k : Nat} {i : Exp} {vs : List (Value M)} {v : Value M} (hx : local? L x = .list r) (hi : eval E L i σ = .ok (Prim.nat k) σ)
    (hr : IsList σ r vs) (hv : vs[k]? = some v) : eval E L (.index (.var x) i) σ = .ok v σ := by
  show getElement (eval E L i) (readLocal (local? L x) σ) = _
  rw [hx]
  show elementAt r (eval E L i σ) = _
  rw [hi]
  show (match M.elem σ r k with | some v => _ | none => _) = _
  rw [M.laws.elem_eq, hr.2, hv]

/-! ## The text of a Number -/

theorem isAmong_zeros (x : M.Number) : isAmong (Val.num x) [.num (M.numOf (.int 0)), .num M.numNegZero] = isZero x := by
  rw [isAmong_eq]
  show (M.numIs x (M.numOf (.int 0)) || (M.numIs x M.numNegZero || false)) = _
  rw [Bool.or_false]; rfl

section
variable (has : HasKeys P)
include has

/-- Number::toString with the radix 10 (§6.1.6.1.20). -/
theorem number_text {x : M.Number} {s : M.Str} (h : textOfNumber x = some s) :
    EndsIn P H cx σ n%"Number::toString" [.num x, Prim.nat 10] fun v σ' => v = .str s ∧ Keeps σ σ' := by
  have at_ := has.fetch (a := n%"Number::toString") (by decide)
  unfold textOfNumber at h
  split at h
  case h_3 => cases h
  · next nan zero =>
    cases h
    refine ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.yes (at_ 2) (fun E _ => ?_) (.ret (at_ 3) (fun _ _ => rfl) ⟨rfl, .refl _⟩))⟩
    · exact (test_is (v := .num x) (w := .num M.numNaN) rfl rfl).trans (congrArg (Res.ok · σ) nan)
    · exact congrArg (Res.ok · σ) ((isAmong_zeros x).trans zero)
  next nan zero =>
  split at h
  case h_2 => cases h
  next n k t ends hd =>
  split at h
  case h_2 => cases h
  next small =>
  simp only at h
  split at h
  case h_2 => cases h
  next room =>
  cases h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at small
  rw [Bool.or_eq_false_iff] at ends
  have hl : (Prim.digitUnits 10 t ++ List.replicate (n - k) 48).length ≤ M.limits.stringLength := by
    unfold Prim.tooLong at room
    split at room
    · next hle => rwa [Nat.ble_eq] at hle
    · cases room
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ [Prim.int (.ofNat n), Prim.nat k, Prim.nat t]
  have isL := IsList.of l₁
  refine ⟨_, has.steps n%"Number::toString" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.no (at_ 2) (fun E _ => ?_) (.no (at_ 4) (fun E _ => ?_) (.no (at_ 7) (fun E _ => ?_)
    (.eval (at_ 9) (v := .list r) (σ' := σ₁) (fun E _ => ?_) ?_))))⟩
  · exact (test_is (v := .num x) (w := .num M.numNaN) rfl rfl).trans (congrArg (Res.ok · σ) nan)
  · exact congrArg (Res.ok · σ) ((isAmong_zeros x).trans zero)
  · show Res.ok (M.numLt x M.numNegZero) σ = _
    rw [ends.1]
  · exact (test_is (v := .num x) (w := .num (M.numOf .posInf)) rfl rfl).trans (congrArg (Res.ok · σ) ends.2)
  · show (match M.numDigits x 10 with | (n, k, s) => Prim.newList [Prim.int n, Prim.nat k, Prim.nat s] σ) = _
    rw [hd]; exact h₁
  refine .eval (at_ 10) (v := Prim.nat n) (fun E _ => eval_index (k := 0) rfl rfl isL rfl) ?_
  refine .eval (at_ 11) (v := Prim.nat k) (fun E _ => eval_index (k := 1) rfl rfl isL rfl) ?_
  refine .eval (at_ 12) (v := Prim.nat t) (fun E _ => eval_index (k := 2) rfl rfl isL rfl) ?_
  refine .yes (at_ 13) (fun E _ => (test_or (b := false) (b' := true) (test_compare .ne (a := 10) (b := 10) rfl rfl) ?_)) (.yes (at_ 14) (fun E _ => ?_) ?_)
  · refine (test_and (b := true) (b' := true) (σ₁ := σ₁) (σ₂ := σ₁) ?_ (fun _ => ?_) nofun)
    · exact (test_compare .le (a := -5) (b := n) rfl rfl).trans (congrArg (Res.ok · σ₁) (decide_eq_true (by omega)))
    · exact (test_compare .le (a := n) (b := 21) rfl rfl).trans (congrArg (Res.ok · σ₁) (decide_eq_true (by omega)))
  · exact (test_compare .ge (a := n) (b := k) rfl rfl).trans (congrArg (Res.ok · σ₁) (decide_eq_true (by omega)))
  obtain ⟨r₂, σ₂, h₂, l₂⟩ := newList_makes σ₁ ((Prim.digitUnits 10 t).map (Prim.nat (M := M)))
  obtain ⟨r₃, σ₃, h₃, l₃⟩ := newList_makes σ₂ ((List.replicate (n - k) 48).map (Prim.nat (M := M)))
  refine .ret (at_ 15) (v := .str (M.strOfUnits (Prim.digitUnits 10 t ++ List.replicate (n - k) 48))) (σ' := σ₃) (fun E _ => ?_) ⟨rfl, ((Keeps.list l₁).trans (.list l₂)).trans (.list l₃)⟩
  have less : Math.sub (.int (.ofNat n)) (.int (.ofNat k)) = some (.int (.ofNat (n - k))) := by
    show some (Math.int ((n : Int) - (k : Int))) = _
    congr 2
    show (n : Int) - (k : Int) = ((n - k : Nat) : Int); omega
  have few : Nat.ble (n - k) intervalLimit = true := by rw [Nat.ble_eq]; show _ ≤ 4194304; omega
  have zeros : eval E (setLocal (setLocal (setLocal (setLocal (initialLocals [.num x, Prim.nat 10] 7) 6 (.list r)) 2 (Prim.nat n)) 3 (Prim.nat k)) 4 (Prim.nat t))
      (.prim .replicate [.lit (.codeUnit 48), .prim .sub [.var 2, .var 3]]) σ₂ = .ok (.list r₃) σ₃ := by
    show runPrim .replicate E (prependTo (Prim.nat 48) (andThen (.ok []) (Prim.defined (Math.sub (.int (.ofNat n)) (.int (.ofNat k))) σ₂))) = _
    rw [less]
    show (match Nat.ble (n - k) intervalLimit with | true => Prim.newList (List.replicate (n - k) (Prim.nat 48)) σ₂ | false => _) = _
    rw [few, ← h₃, List.map_replicate]
  show runPrim .stringConcat E (andThen (evalArgs E _ [.prim .replicate [.lit (.codeUnit 48), .prim .sub [.var 2, .var 3]]]) (Prim.newList ((Prim.digitUnits 10 t).map Prim.nat) σ₁)) = _
  rw [h₂]
  show runPrim .stringConcat E (prependTo (.list r₂) (evalArgs E _ [.prim .replicate [.lit (.codeUnit 48), .prim .sub [.var 2, .var 3]]] σ₂)) = _
  rw [evalArgs_one zeros rfl]
  exact concat_lists (E := E) ((IsList.of l₂).keeps (.list l₃)) (IsList.of l₃) (digitUnits_lt t) (fun u hu => by rw [List.eq_of_mem_replicate hu]; decide) hl

/-- ToString (§7.1.17) of a Number. -/
theorem string_of_number {x : M.Number} {s : M.Str} (h : textOfNumber x = some s) :
    EndsIn P H cx σ n%"ToString" [.num x] fun v σ' => v = .normal (.str s) ∧ Keeps σ σ' := by
  have at_ := has.fetch (a := n%"ToString") (by decide)
  refine ⟨_, has.steps n%"ToString" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.no (at_ 6) (fun E _ => rfl)
    (.no (at_ 8) (fun E _ => rfl) (.no (at_ 10) (fun E _ => rfl) (.yes (at_ 12) (fun E _ => rfl) ?_))))))⟩
  refine .gives (at_ 13) (vs := [.num x, Prim.nat 10]) (fun E _ => rfl) (number_text has h) fun v σ₁ ⟨e, k⟩ => ?_
  subst e
  exact .ret (at_ 14) (fun E _ => rfl) ⟨rfl, k⟩

/-- ToPropertyKey (§7.1.19) of a Number. -/
theorem key_of_number {x : M.Number} {s : M.Str} (h : textOfNumber x = some s) :
    EndsIn P H cx σ n%"ToPropertyKey" [.num x] fun v σ' => v = .normal (.str s) ∧ Keeps σ σ' := by
  have at_ := has.fetch (a := n%"ToPropertyKey") (by decide)
  have primitive : EndsIn P H cx σ n%"ToPrimitive" [.num x, .enum n%"string"] fun v σ' => v = .normal (.num x) ∧ σ' = σ := by
    have at_ := has.fetch (a := n%"ToPrimitive") (by decide)
    exact ⟨_, has.steps n%"ToPrimitive" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.ret (at_ 22) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  refine ⟨_, has.steps n%"ToPropertyKey" (by decide), rfl, rfl, .gives (at_ 0) (fun E _ => rfl) primitive fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => rfl) (.gives (at_ 4) (fun E _ => rfl) (string_of_number has h) fun v σ₁ ⟨e, k⟩ => ?_))
  subst e
  exact .must (at_ 5) rfl (.ret (at_ 6) (fun E _ => rfl) ⟨rfl, k⟩)

end

/-! ## The Number of a text -/

/-- MV of |DecimalDigits| (§12.9.3.1): a number has the digits that `decimalOf` finds. -/
theorem digit_of {n : ParseNode} {d : Nat} (h : decimalDigitOf n = some d) : (∃ i a p s x y t u, n = .node i a p s x y [.term t u] [] ∧ find? a decimalDigits = some d) := by
  unfold decimalDigitOf at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

theorem decimal_alternative {a d : Nat} (h : find? a decimalDigits = some d) : a ∈ decimals ∧ d < 10 := by
  have small : ∀ q ∈ decimalDigits, q.2 < 10 := by decide
  exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (mem_of_find? h)), small _ (mem_of_find? h)⟩

/-- MV of |DecimalDigits| (§12.9.3.1). -/
theorem decimal_gives (names : HasNames P) : ∀ (n : ParseNode) (v : Nat), decimalOf n = some v →
    (∃ i a p s x y ks, n = .node i a p s x y ks []) ∧ Gives P H n%"MV" n (Prim.nat v)
  | .node i a p s x y [d] [], v, h => by
    refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
    unfold decimalOf at h
    split at h
    · next hb =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of h
      exact fun σ t => does_only names (by decide) (by decide) rfl (.inl rfl) (digit_gives names decimals_say hd σ t)
    · cases h
  | .node i a p s x y [ds, d] [], v, h => by
    refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
    unfold decimalOf at h
    split at h
    · next n m hb hn hm =>
      cases h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨⟨_, _, _, _, _, _, _, rfl⟩, ih₁⟩ := decimal_gives names ds n hn
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of hm
      intro σ t
      have at_ := names.fetch (a := n%"MV@DecimalDigits.2") (by decide)
      refine does_rule names (proc := n%"MV@DecimalDigits.2") (kids := [0, 1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
      refine .sdo (at_ 0) rfl (ih₁ σ t) fun v σ₁ _ e => ?_
      subst e
      refine .eval (at_ 1) (fun E => rfl) (.refl _) (.sdo (at_ 2) rfl (digit_gives names decimals_say hd σ₁ t) fun v σ₂ _ e => ?_)
      subst e
      exact .ret (at_ 3) (fun E => rfl) (.refl _) rfl
    · cases h
  | .absent, _, h | .term _ _, _, h | .node _ _ _ _ _ _ [] _, _, h | .node _ _ _ _ _ _ [_] (_ :: _), _, h | .node _ _ _ _ _ _ [_, _] (_ :: _), _, h |
    .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, h => by unfold decimalOf at h; cases h

/-- What `wholeOf` has found: a |StringNumericLiteral| of |DecimalDigits| alone. -/
theorem whole_is {n : ParseNode} {v : Nat} (h : wholeOf n = some v) :
    ∃ i p s x y i₂ p₂ s₂ x₂ y₂ i₃ p₃ s₃ x₃ y₃ i₄ p₄ s₄ x₄ y₄ ds, decimalOf ds = some v ∧ n = .node i n%"StringNumericLiteral.2" p s x y [.absent, .node i₂ n%"StrNumericLiteral.1" p₂ s₂ x₂ y₂
      [.node i₃ n%"StrDecimalLiteral.1" p₃ s₃ x₃ y₃ [.node i₄ n%"StrUnsignedDecimalLiteral.4" p₄ s₄ x₄ y₄ [ds, .absent] []] []] [], .absent] [] := by
  unfold wholeOf at h
  split at h
  · split at h
    · next hb =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hb
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, rfl⟩
    · cases h
  · cases h

/-- A node that was parsed once, with an alternative that has no early errors, adds what its children have. -/
theorem no_errors_at {t : Ref} {i a p x y : Nat} {s : Bool} {ks : List ParseNode} (ha : P.earlyErrors.find? a = none) (first : Bool) (rest : List ParseNode) :
    earlyErrorClosures (M := M) P t ((ParseNode.node i a p s x y ks []).earlyErrorNodes first rest) = earlyErrorClosures P t (ParseNode.earlyErrorNodesList first ks rest) := by
  conv => lhs; unfold ParseNode.earlyErrorNodes
  simp only
  split
  · rfl
  · conv => lhs; unfold earlyErrorClosures
    rw [show (ParseNode.node i a p s x y ks []).alt = a from rfl, ha]

/-- No early errors in what `decimalOf` and `wholeOf` find. -/
theorem no_errors_in_decimals (has : HasKeys P) (t : Ref) : ∀ (n : ParseNode) (v : Nat), decimalOf n = some v → ∀ (first : Bool) (rest : List ParseNode),
    earlyErrorClosures (M := M) P t (n.earlyErrorNodes first rest) = earlyErrorClosures P t rest
  | .node i a p s x y [d] [], v, h, first, rest => by
    unfold decimalOf at h
    split at h
    · next hb =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of h
      rw [no_errors_at (has.early _ (by decide)), ParseNode.earlyErrorNodesList, ParseNode.earlyErrorNodesList, no_errors_at (has.early _ (decimal_alternative hd).1)]
      simp only [ParseNode.earlyErrorNodesList, ParseNode.earlyErrorNodes]
    · cases h
  | .node i a p s x y [ds, d] [], v, h, first, rest => by
    unfold decimalOf at h
    split at h
    · next n m hb hn hm =>
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain ⟨_, _, _, _, _, _, _, _, rfl, hd⟩ := digit_of hm
      rw [no_errors_at (has.early _ (by decide)), ParseNode.earlyErrorNodesList, no_errors_in_decimals has t ds n hn, ParseNode.earlyErrorNodesList, ParseNode.earlyErrorNodesList,
        no_errors_at (has.early _ (decimal_alternative hd).1)]
      simp only [ParseNode.earlyErrorNodesList, ParseNode.earlyErrorNodes]
    · cases h
  | .absent, _, h, _, _ | .term _ _, _, h, _, _ | .node _ _ _ _ _ _ [] _, _, h, _, _ | .node _ _ _ _ _ _ [_] (_ :: _), _, h, _, _ | .node _ _ _ _ _ _ [_, _] (_ :: _), _, h, _, _ |
    .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, h, _, _ => by unfold decimalOf at h; cases h

theorem no_errors_in_whole (has : HasKeys P) (t : Ref) {n : ParseNode} {v : Nat} (h : wholeOf n = some v) : earlyErrorClosures (M := M) P t (n.earlyErrorNodes false []) = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, rfl⟩ := whole_is h
  have none (first : Bool) (rest : List ParseNode) : ParseNode.absent.earlyErrorNodes first rest = rest := by unfold ParseNode.earlyErrorNodes; rfl
  simp only [no_errors_at (has.early n%"StringNumericLiteral.2" (by decide)), no_errors_at (has.early n%"StrNumericLiteral.1" (by decide)),
    no_errors_at (has.early n%"StrDecimalLiteral.1" (by decide)), no_errors_at (has.early n%"StrUnsignedDecimalLiteral.4" (by decide)), ParseNode.earlyErrorNodesList, none,
    no_errors_in_decimals has t _ _ h]
  rfl

/-- StringNumericValue of decimal digits (§7.1.4.1.2), below 2^53: they are at most 20 digits, so nothing is rounded before 𝔽. -/
theorem whole_gives (has : HasKeys P) (bits : 64 ≤ M.limits.bigIntBits) {n : ParseNode} {v : Nat} (h : wholeOf n = some v) (hv : v < 4294967296) (σ : M.Store) (t : Ref) :
    Does P H σ n%"StringNumericValue" t n fun w _ => w = .num (M.numOf (.int v)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ds, h, rfl⟩ := whole_is h
  have at_ := has.names.fetch (a := n%"StringNumericValue@StrUnsignedDecimalLiteral.4") (by decide)
  have digits := decimal_gives (H := H) has.names ds v h
  obtain ⟨⟨_, _, _, _, _, _, _, rfl⟩, digits⟩ := digits
  have rounded (σ : M.Store) : Returns P H σ n%"RoundMVResult" 0 (initialLocals [Dates.int v] 4) fun w _ => w = .num (M.numOf (.int v)) := by
    have at_ := has.fetch (a := n%"RoundMVResult") (by decide)
    refine .yes (at_ 0) (fun E => ?_) (.ret (at_ 1) (fun E => rfl) (.refl _) rfl)
    obtain ⟨b, hb, hx⟩ := DecimalCorrect.hasAtMostDigits_spec (a := .int v) (q := (v : Int)) rfl (count := 20) (by decide)
    have few : b = true := hx.2 ⟨v, 0, by rw [Rat.zpow_zero, Rat.mul_one], by rw [Int.natAbs_natCast]; exact Nat.lt_trans hv (by decide)⟩
    show Res.ofExcept σ (match (Math.int v).hasAtMostDigits 20 with | some b => .ok b | none => badTest) = _
    rw [hb, few]; rfl
  have unsigned (σ : M.Store) {i₄ p₄ x₄ y₄ : Nat} {s₄ : Bool} {i₅ a₅ p₅ x₅ y₅ : Nat} {s₅ : Bool} {ks₅ : List ParseNode}
      (digits : Gives P H n%"MV" (.node i₅ a₅ p₅ s₅ x₅ y₅ ks₅ []) (Prim.nat v)) :
      Does P H σ n%"StringNumericValue" t (.node i₄ n%"StrUnsignedDecimalLiteral.4" p₄ s₄ x₄ y₄ [.node i₅ a₅ p₅ s₅ x₅ y₅ ks₅ [], .absent] []) fun w _ => w = .num (M.numOf (.int v)) := by
    refine does_rule has.names (proc := n%"StringNumericValue@StrUnsignedDecimalLiteral.4") (kids := [0, 1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
    refine .sdo (at_ 0) rfl (digits σ t) fun w σ₁ _ e => ?_
    subst e
    refine .no (at_ 1) (fun E => rfl) (.eval (at_ 4) (v := Dates.int 0) (fun E => rfl) (.refl _) ?_)
    refine .call (at_ 5) (vs := [Dates.int v]) (fun E => ?_) (has.steps n%"RoundMVResult" (by decide)) rfl ⟨rfl, rounded σ₁⟩ fun w σ₂ _ e => ?_
    · refine evalArgs_one ?_ rfl
      have : (Dates.int (v : Int) : Value M) = Dates.int ((v : Int) * 10 ^ 0) := by rw [Int.pow_zero, Int.mul_one]
      rw [this]
      exact eval_mul rfl (eval_pow (a := 10) (n := 0) (by decide) bits rfl rfl)
    · subst e
      exact .ret (at_ 6) (fun E => rfl) (.refl _) rfl
  have at₂ := has.names.fetch (a := n%"StringNumericValue@StringNumericLiteral.2") (by decide)
  refine does_rule has.names (proc := n%"StringNumericValue@StringNumericLiteral.2") (kids := [1]) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl ?_
  refine .sdo (at₂ 0) rfl (does_only has.names (by decide) (by decide) rfl (.inl rfl) (does_only has.names (by decide) (by decide) rfl (.inl rfl) (unsigned σ digits))) fun w σ₁ _ e => ?_
  subst e
  exact .ret (at₂ 1) (fun E => rfl) (.refl _) rfl

/-! ## ParseText of an array index (§11.1.6) -/

theorem digits_of_decimal : ∀ (us : List Nat) (n m : Nat), Prim.decimal n us = some m → ∀ u ∈ us, 48 ≤ u ∧ u ≤ 57
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | u :: us, n, m, h, v, hv => by
    unfold Prim.decimal at h
    split at h
    · next hb =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hb
      · exact digits_of_decimal us _ m h v hv
    · cases h

/-- An array index is written in decimal digits. -/
theorem digits_of_index {s : M.Str} {i : Nat} (h : Prim.arrayIndex? s = some i) : ∀ u ∈ M.strUnits s, 48 ≤ u ∧ u ≤ 57 := by
  unfold Prim.arrayIndex? Prim.indexBelow? at h
  split at h
  · cases h
  · split at h
    · cases h
    · next u us hs =>
      rw [hs]
      split at h
      · next hu => rw [Nat.beq_eq] at hu; subst hu; simp
      · cases h
      · split at h
        · next hd => exact digits_of_decimal _ _ _ hd
        · cases h

theorem encode_digits : ∀ us : List Nat, (∀ u ∈ us, 48 ≤ u ∧ u ≤ 57) → Prim.encode us = us ∧ Prim.codePointsOf us = us
  | [], _ => ⟨rfl, rfl⟩
  | u :: us, h => by
    have hu := h u List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := encode_digits us fun v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨?_, ?_⟩
    · unfold Prim.encode; rw [ble_of (by omega), h₁]
    · cases us with
      | nil => rfl
      | cons v vs =>
        have : Nat.beq (Nat.div u 1024) 54 = false := by
          have : Nat.div u 1024 = 0 := Nat.div_eq_of_lt (by omega)
          rw [this]; rfl
        unfold Prim.codePointsOf
        simp only [this, Bool.false_and, h₂]

section
variable (has : HasKeys P)
include has

/-- CodePointAt (§11.1.4), where a decimal digit is. -/
theorem point_at {s : M.Str} {i u : Nat} (h : (M.strUnits s)[i]? = some u) (hu : 48 ≤ u ∧ u ≤ 57) : EndsIn P H cx σ n%"CodePointAt" [.str s, Prim.nat i] fun v σ' =>
    Keeps σ σ' ∧ ∃ r, v = .record r ∧ M.field σ' r n%"CodePoint" = Prim.nat u ∧ M.field σ' r n%"CodeUnitCount" = Prim.nat 1 := by
  have at_ := has.fetch (a := n%"CodePointAt") (by decide)
  have less : i < (M.strUnits s).length := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨_, has.steps n%"CodePointAt" (by decide), rfl, rfl, .eval (at_ 0) (v := Prim.nat (M.strLength s)) (fun E _ => rfl) (.assert (at_ 1) (fun E _ => ?_) ?_)⟩
  · refine test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) ?_ (fun _ => ?_) nofun
    · exact (test_compare .ge (a := i) (b := 0) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))
    · exact (test_compare .lt (a := i) (b := M.strLength s) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by rw [M.laws.strLength_eq]; omega)))
  refine .eval (at_ 2) (v := Prim.nat u) (fun E _ => ?_) (.eval (at_ 3) (v := Prim.nat u) (fun E _ => rfl) (.yes (at_ 4) (fun E _ => ?_) (.ret (at_ 5) (fun E _ =>
    eval_record (vs := [Prim.nat u, Prim.nat 1, .bool false]) rfl rfl) ⟨.alloc _ _ _, _, rfl, ?_, ?_⟩)))
  · show (match M.strUnit s i with | some u => Prim.pure (Prim.nat u) σ | none => _) = _
    rw [M.laws.strUnit_eq, h]; rfl
  · refine test_not (b := false) ?_
    show Res.ok (match Nat.ble 0xD800 u && Nat.ble u 0xDBFF with | true => true | false => match Nat.ble 0xDC00 u && Nat.ble u 0xDFFF with | true => true | false => false) σ = _
    have h₁ : Nat.ble 0xD800 u = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    have h₂ : Nat.ble 0xDC00 u = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    rw [h₁, h₂]; rfl
  · exact field_new (names := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]) (vs := [Prim.nat u, Prim.nat 1, .bool false]) (by decide) (Nat.le_refl 3) _
  · exact field_new (names := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]) (vs := [Prim.nat u, Prim.nat 1, .bool false]) (by decide) (Nat.le_refl 3) _

/-- The loop of StringToCodePoints (§11.1.5): the List `r` has the digits before `i`, and nothing that was in the store `σ₀` is another one. -/
theorem points_loop {σ₀ : M.Store} {s : M.Str} {r : Ref} (new : M.contents σ₀ r = .none M.toSorts) (hu : ∀ u ∈ M.strUnits s, 48 ≤ u ∧ u ≤ 57) : ∀ (left i : Nat) (σ : M.Store) (L : Locals M),
    i + left = (M.strUnits s).length → Keeps σ₀ σ → M.kind σ r ≠ none → M.elems σ r = ((M.strUnits s).take i).map Prim.nat → L.size = 6 → local? L 0 = .str s → local? L 1 = .list r →
    local? L 2 = Prim.nat (M.strLength s) → local? L 3 = Prim.nat i →
    Ends P H cx K σ n%"StringToCodePoints" 3 L fun v σ' => Keeps σ₀ σ' ∧ v = .list r ∧ IsList σ' r ((M.strUnits s).map Prim.nat)
  | 0, i, σ, L, hi, hk, hr, he, _, _, h1, h2, h3 => by
    have at_ := has.fetch (a := n%"StringToCodePoints") (by decide)
    refine .no (at_ 3) (fun E _ => ?_) (.ret (at_ 8) (fun E _ => eval_var h1 nofun) ⟨hk, rfl, fun e => hr (congrArg Contents.kind e), ?_⟩)
    · exact (test_compare .lt (a := i) (b := M.strLength s) (eval_var h3 nofun) (eval_var h2 nofun)).trans (congrArg (Res.ok · σ) (decide_eq_false (by rw [M.laws.strLength_eq]; omega)))
    · rw [he, List.take_of_length_le (by omega)]
  | left + 1, i, σ, L, hi, hk, hr, he, hs, h0, h1, h2, h3 => by
    have at_ := has.fetch (a := n%"StringToCodePoints") (by decide)
    have there : (M.strUnits s)[i]? = some (M.strUnits s)[i] := List.getElem?_eq_getElem (by omega)
    refine .yes (at_ 3) (fun E _ => ?_) ?_
    · exact (test_compare .lt (a := i) (b := M.strLength s) (eval_var h3 nofun) (eval_var h2 nofun)).trans (congrArg (Res.ok · σ) (decide_eq_true (by rw [M.laws.strLength_eq]; omega)))
    refine .gives (at_ 4) (vs := [.str s, Prim.nat i]) (fun E _ => ?_) (point_at has there (hu _ (List.getElem_mem _))) fun v σ₁ ⟨hk₁, d, e, hc, hn⟩ => ?_
    · show prependTo (local? L 0) (prependTo (local? L 3) (.ok [] σ)) = _
      rw [h0, h3]; rfl
    subst e
    have old : M.contents σ r ≠ .none M.toSorts := fun e => hr (congrArg Contents.kind e)
    have same := hk₁ r old
    have hr₁ : M.kind σ₁ r ≠ none := by rw [show M.kind σ₁ r = M.kind σ r from congrArg Contents.kind same]; exact hr
    have pushed := M.laws.push_eq σ₁ r (Prim.nat (M.strUnits s)[i]) hr₁
    have at_r : M.contents (M.push σ₁ r (Prim.nat (M.strUnits s)[i])) r = { M.contents σ₁ r with elems := M.elems σ₁ r ++ [Prim.nat (M.strUnits s)[i]] } := by
      rw [pushed r, ite_eq_left rfl]
    have h1' : local? (setLocal L 4 (.record d)) 1 = .list r := (local?_apart _ (by decide)).trans h1
    have h4 : local? (setLocal L 4 (.record d)) 4 = .record d := local?_same _ (by rw [hs]; decide)
    refine .act (at_ 5) (vs := [Prim.nat (M.strUnits s)[i], .list r]) (σ' := M.push σ₁ r (Prim.nat (M.strUnits s)[i])) (fun E _ => ?_) (fun E _ => rfl) ?_
    · refine evalArgs_one (eval_field (eval_var h4 nofun) hc nofun) ?_
      show prependTo (local? (setLocal L 4 (.record d)) 1) (.ok [] σ₁) = _
      rw [h1']; rfl
    have hd : M.field (M.push σ₁ r (Prim.nat (M.strUnits s)[i])) d n%"CodeUnitCount" = Prim.nat 1 := by
      have : M.fields (M.push σ₁ r (Prim.nat (M.strUnits s)[i])) d = M.fields σ₁ d := by
        show (M.contents _ d).fields = _
        rw [pushed d]; split
        · next e => subst e; rfl
        · rfl
      rw [M.laws.fields_eq, this, ← M.laws.fields_eq]; exact hn
    refine .eval (at_ 6) (v := Prim.nat (i + 1)) (σ' := M.push σ₁ r (Prim.nat (M.strUnits s)[i])) (fun E _ => ?_) (.loop (at_ 7) ?_)
    · exact eval_add (a := i) (b := 1) (eval_var ((local?_apart _ (by decide)).trans h3) nofun) (eval_field (eval_var h4 nofun) hd nofun)
    refine points_loop new hu left (i + 1) _ _ (by omega) ?_ ?_ ?_ (by rw [size_setLocal, size_setLocal, hs]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pushed x, ite_eq_right (by rintro rfl; exact hx new)]
      exact (hk.trans hk₁) x hx
    · show (M.contents _ r).kind ≠ none
      rw [at_r]; exact hr₁
    · show (M.contents _ r).elems = _
      rw [at_r]
      show M.elems σ₁ r ++ _ = _
      rw [show M.elems σ₁ r = M.elems σ r from congrArg Contents.elems same, he, List.take_add_one, there, List.map_append]; rfl
    · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h0)
    · exact (local?_apart _ (by decide)).trans h1'
    · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h2)
    · exact local?_same _ (by rw [size_setLocal, hs]; decide)

/-- StringToCodePoints (§11.1.5) of decimal digits. -/
theorem points_of {s : M.Str} (hu : ∀ u ∈ M.strUnits s, 48 ≤ u ∧ u ≤ 57) :
    EndsIn P H cx σ n%"StringToCodePoints" [.str s] fun v σ' => Keeps σ σ' ∧ ∃ r, v = .list r ∧ IsList σ' r ((M.strUnits s).map Prim.nat) := by
  have at_ := has.fetch (a := n%"StringToCodePoints") (by decide)
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ ([] : List (Value M))
  have isL := IsList.of l₁
  refine ⟨_, has.steps n%"StringToCodePoints" (by decide), rfl, rfl, .eval (at_ 0) (v := .list r) (σ' := σ₁) (fun E _ => h₁) (.eval (at_ 1) (v := Prim.nat (M.strLength s)) (fun E _ => rfl)
    (.eval (at_ 2) (v := Prim.nat 0) (fun E _ => rfl) ?_))⟩
  have hk : M.kind σ₁ r ≠ none := by
    have := l₁.2 r
    rw [ite_eq_left rfl] at this
    show (M.contents σ₁ r).kind ≠ none
    rw [this]; exact nofun
  exact (points_loop (K := anywhere) has l₁.1 hu _ 0 σ₁ _ (Nat.zero_add _) (.list l₁) hk isL.2 rfl rfl rfl rfl rfl).imp fun v σ' ⟨hk, e, hl⟩ => ⟨hk, r, e, hl⟩
end

/-- The text that is parsed is not that of a direct eval in strict mode code, for what is below ParseText. -/
def noStrictEval (P : Machine.Program) (fs : List (Frame M.toSorts)) : Prop := isStrictEval P fs = false

section
variable (has : HasKeys P)
include has

/-- ParseText (§11.1.6) of an array index, which the parser finds to be decimal digits. -/
theorem parses {s : M.Str} {i n : Nat} {root : ParseNode} (hi : Prim.arrayIndex? s = some i) (hp : P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root)
    (hw : wholeOf root = some n) :
    Ends P H cx (noStrictEval P) σ n%"ParseText" 0 (initialLocals [.str s, .enum n%"StringNumericLiteral"] 8) fun v σ' => Keeps σ σ' ∧ ∃ t, v = .node t root := by
  have at_ := has.fetch (a := n%"ParseText") (by decide)
  have digits := digits_of_index hi
  obtain ⟨same₁, same₂⟩ := encode_digits _ digits
  refine .yes (at_ 0) (fun E _ => rfl) (.gives (at_ 1) (vs := [.str s]) (fun E _ => rfl) (points_of has digits) fun v σ₁ ⟨hk, r, e, hl⟩ => ?_)
  subst e
  let t := (M.alloc σ₁ n%"Source Text" [(n%"Text", .text (M.strOfUnits (M.strUnits s)))]).1
  let σ₂ := (M.alloc σ₁ n%"Source Text" [(n%"Text", .text (M.strOfUnits (M.strUnits s)))]).2
  let σ₃ := M.setField σ₂ t n%"Root" (.node t root)
  have new : M.contents σ₁ t = .none M.toSorts := M.laws.alloc_new ..
  have made : M.contents σ₂ t = { Contents.none M.toSorts with kind := some n%"Source Text", fields := present [(n%"Text", .text (M.strOfUnits (M.strUnits s)))] } := by
    rw [M.laws.alloc_contents ..]; exact ite_eq_left rfl
  have hk₃ : Keeps σ₁ σ₃ := fun x hx => by
    have ne : x ≠ t := by rintro rfl; exact hx new
    rw [M.laws.setField_eq σ₂ t _ _ (by rw [show M.kind σ₂ t = _ from congrArg Contents.kind made]; exact nofun) x, ite_eq_right ne]
    exact (M.laws.alloc_contents ..).trans (ite_eq_right ne)
  refine .eval (at_ 2) (v := .node t root) (σ' := σ₃) (fun E hE => ?_) ?_
  · show (match Prim.codePointsVal σ₁ (.list r) with
      | some cps => match isUnitPattern n%"StringNumericLiteral" || Prim.codePointsOf (Prim.encode cps) == cps with
        | true => parseText E (M.strOfUnits (Prim.encode cps)) n%"StringNumericLiteral" σ₁
        | false => _
      | none => _) = _
    rw [show Prim.codePointsVal σ₁ (.list r) = some (M.strUnits s) from (congrArg Prim.unitsOfVals hl.2).trans (unitsOfVals_nat _)]
    simp only [same₁, same₂, beq_self_eq_true, Bool.or_true]
    unfold parseText
    rw [M.laws.strUnits_of _ (M.laws.strUnits_lt s), hE.prog, show isStrictEval P E.callers = false from hE.callers]
    show (match P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) with | .ok root => _ | .error (.syntaxError _) => _ | .error (.unsupported what) => _ | .error .limit => _) = _
    rw [hp]
  refine .no (at_ 3) (fun E _ => rfl) (.eval (at_ 6) (v := .rest []) (σ' := σ₃) (fun E hE => ?_) ?_)
  · show Res.ok (Val.rest (earlyErrorClosures E.prog t (root.earlyErrorNodes false []))) σ₃ = _
    rw [hE.prog, no_errors_in_whole has t hw]
  obtain ⟨r₂, σ₄, h₄, l₄⟩ := newList_makes σ₃ ([] : List (Value M))
  refine .eval (at_ 7) (v := .list r₂) (σ' := σ₄) (fun E _ => h₄) (.past (at_ 8) rfl (.yes (at_ 13) (fun E _ => ?_) (.jump (at_ 14) (.eval (at_ 16) (v := .node t root) (σ' := σ₄) (fun E _ => rfl)
    (.yes (at_ 17) (fun E _ => rfl) (.ret (at_ 18) (σ' := σ₄) (fun E _ => rfl) ⟨(hk.trans hk₃).trans (.list l₄), t, rfl⟩))))))
  show Res.ok (Nat.beq (M.length σ₄ r₂) 0) σ₄ = _
  rw [M.laws.length_eq, (IsList.of l₄).2]; rfl

/-- StringToNumber (§7.1.4.1.1) of an array index. -/
theorem number_of {s : M.Str} {i n : Nat} {root : ParseNode} (bits : 64 ≤ M.limits.bigIntBits) (hi : Prim.arrayIndex? s = some i)
    (hp : P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root) (hw : wholeOf root = some n) (hn : n < 4294967296) :
    EndsIn P H cx σ n%"StringToNumber" [.str s] fun v σ' => Keeps σ σ' ∧ v = .num (M.numOf (.int n)) := by
  have at_ := has.fetch (a := n%"StringToNumber") (by decide)
  refine ⟨_, has.steps n%"StringToNumber" (by decide), rfl, rfl, .call (K' := noStrictEval P) (at_ 0) (vs := [.str s, .enum n%"StringNumericLiteral"]) (fun E _ => rfl)
    (has.steps n%"ParseText" (by decide)) rfl rfl (fun _ _ _ => rfl) (parses has hi hp hw) fun v σ₁ ⟨hk, t, e⟩ => ?_⟩
  subst e
  refine .no (at_ 1) (fun E _ => rfl) (.sdo (at_ 3) (n := root) rfl (whole_gives has bits hw hn σ₁ t) fun v σ₂ hk₂ e => ?_)
  subst e
  exact .ret (at_ 4) (fun E _ => rfl) ⟨hk.trans hk₂, rfl⟩

/-- ToNumber (§7.1.4) of an array index. -/
theorem to_number {s : M.Str} {i n : Nat} {root : ParseNode} (bits : 64 ≤ M.limits.bigIntBits) (hi : Prim.arrayIndex? s = some i)
    (hp : P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root) (hw : wholeOf root = some n) (hn : n < 4294967296) :
    EndsIn P H cx σ n%"ToNumber" [.str s] fun v σ' => Keeps σ σ' ∧ v = .normal (.num (M.numOf (.int n))) := by
  have at_ := has.fetch (a := n%"ToNumber") (by decide)
  refine ⟨_, has.steps n%"ToNumber" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.no (at_ 6) (fun E _ => rfl)
    (.no (at_ 8) (fun E _ => rfl) (.yes (at_ 10) (fun E _ => rfl) (.gives (at_ 11) (fun E _ => rfl) (number_of has bits hi hp hw hn) fun v σ₁ ⟨hk, e⟩ => ?_))))))⟩
  subst e
  exact .ret (at_ 12) (fun E _ => rfl) ⟨hk, rfl⟩

omit has in
/-- What `parsedIndex` has found. -/
theorem parsedIndex_is {s : M.Str} {n : Nat} (h : parsedIndex P s = some n) : 64 ≤ M.limits.bigIntBits ∧ n < 4294967296 ∧
    ∃ i root, Prim.arrayIndex? s = some i ∧ P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) = .ok root ∧ wholeOf root = some n := by
  unfold parsedIndex at h
  split at h
  · next i hi hb =>
    split at h
    · next root hp =>
      split at h
      · next m hw =>
        split at h
        · next hm => cases h; rw [Nat.blt_eq] at hm; rw [Nat.ble_eq] at hb; exact ⟨hb, hm, _, _, hi, hp, hw⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- spec 011 FR4 (§7.1.7): ToUint32 of an array index is the Number of the index that `parsedIndex` finds. -/
theorem index_of {s : M.Str} {n : Nat} (h : parsedIndex P s = some n) :
    EndsIn P H cx σ n%"ToUint32" [.str s] fun v σ' => Keeps σ σ' ∧ v = .normal (.num (M.numOf (.int n))) := by
  obtain ⟨bits, hn, i, root, hi, hp, hw⟩ := parsedIndex_is h
  have at_ := has.fetch (a := n%"ToUint32") (by decide)
  have small : (n : Int).natAbs ≤ 2 ^ 53 := by rw [Int.natAbs_natCast]; exact Nat.le_trans (Nat.le_of_lt hn) (by decide)
  refine ⟨_, has.steps n%"ToUint32" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.str s]) (fun E _ => rfl) (to_number has bits hi hp hw hn) fun v σ₁ ⟨hk, e⟩ => ?_⟩
  subst e
  refine .unwrap (at_ 1) rfl (.branch (at_ 2) (b := isZero (M.numOf (.int n))) (fun E _ => ?_) (fun zero => ?_) fun _ => ?_)
  · refine (test_or (b := false) (b' := isZero (M.numOf (.int n))) (test_not (b := true) ?_) ?_).trans (by rw [Bool.false_or])
    · show Res.ofExcept σ₁ (match M.numView (M.numOf (.int n)) with | .real _ | .negZero => Except.ok true | _ => _) = _
      rw [view_int small]; rfl
    · exact congrArg (Res.ok · σ₁) (isAmong_zeros _)
  · have : (n : Int) = 0 := by
      unfold isZero at zero
      rw [Bool.or_eq_true, M.laws.numIs_iff, M.laws.numIs_iff, view_int small, view_int (n := 0) (by decide), M.laws.numView_negZero] at zero
      rcases zero with zero | zero
      · injection zero with zero; exact Rat.intCast_inj.1 zero
      · cases zero
    exact .ret (at_ 3) (fun E _ => rfl) ⟨hk, by rw [this]; rfl⟩
  · refine .eval (at_ 4) (v := Dates.int n) (σ' := σ₁) (fun E _ => ?_) (.eval (at_ 5) (v := Dates.int n) (σ' := σ₁) (fun E _ => ?_) (.ret (at_ 6) (σ' := σ₁) (fun E _ => rfl) ⟨hk, rfl⟩))
    · have whole : eval E (setLocal (setLocal (initialLocals [.str s] 5) 4 (.normal (.num (M.numOf (.int n))))) 1 (.num (M.numOf (.int n)))) (.prim .toMath [.var 1]) σ₁ = .ok (Dates.int n) σ₁ := by
        show Prim.defined (M.numMath (M.numOf (.int n))) σ₁ = _
        rw [math_int small]; rfl
      rw [eval_prim (evalArgs_one whole rfl)]; rfl
    · refine (eval_modulo (a := n) (b := 4294967296) (by decide) rfl (eval_pow (a := 2) (n := 32) (by decide) bits rfl rfl)).trans ?_
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
end

end EcmaEngine.ShortcutCorrect.Keys
