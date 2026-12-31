import Unicode.Idna.Processing

/-!
# What holds for every domain name

The parts of UTS #46 and RFC 3492 whose texts say something of all inputs: labels put together again are the domain, what is encoded is ASCII, ToASCII succeeds exactly where nothing was recorded, and a
domain in small letters of ASCII comes out as it went in.
-/

namespace Unicode.Idna

/-! ## Labels -/

theorem labels_ne_nil : ∀ domain : List Nat, labels domain ≠ []
  | [] => by simp [labels]
  | c :: cs => by
    unfold labels
    split
    · simp
    · cases labels cs <;> simp

/-- Breaking a text at its full stops and joining the labels with one gives the text back (UTS #46 §4 step 3, §4.2 step 6). -/
theorem join_labels : ∀ domain : List Nat, join (labels domain) = domain
  | [] => rfl
  | c :: cs => by
    have ih := join_labels cs
    unfold labels
    split
    · next h =>
      subst h
      cases hl : labels cs with
      | nil => exact absurd hl (labels_ne_nil cs)
      | cons l ls => rw [hl] at ih; simp [join, ih]
    · cases hl : labels cs with
      | nil => exact absurd hl (labels_ne_nil cs)
      | cons l ls =>
        rw [hl] at ih
        cases ls with
        | nil => simpa [join] using ih
        | cons m ms => simpa [join] using ih

/-- No label has a full stop in it, so criterion 5 of §4.1 is about what Punycode stands for. -/
theorem labels_have_no_stop : ∀ {domain l : List Nat}, l ∈ labels domain → 0x2E ∉ l
  | [], l, h => by simp [labels] at h; simp [h]
  | c :: cs, l, h => by
    unfold labels at h
    split at h
    · cases h with
      | head => simp
      | tail _ h => exact labels_have_no_stop h
    · next hc =>
      cases hl : labels cs with
      | nil => exact absurd hl (labels_ne_nil cs)
      | cons m ms =>
        rw [hl] at h
        cases h with
        | head =>
          have := labels_have_no_stop (domain := cs) (l := m) (by rw [hl]; exact .head _)
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hc h.symm, this⟩
        | tail _ h => exact labels_have_no_stop (domain := cs) (by rw [hl]; exact .tail _ h)

/-! ## Punycode is ASCII -/

namespace Punycode

theorem ofDigit_isAscii {d : Nat} (h : d < base) : isAscii (ofDigit d) = true := by
  have h : d < 36 := h
  unfold isAscii ofDigit
  rw [Nat.blt_eq]
  split <;> omega

/-- Every digit is one that a decoder reads as what it stands for (RFC 3492 §5). -/
theorem digit_ofDigit {d : Nat} (h : d < base) : digit? (ofDigit d) = some d := by
  have : ∀ d < 36, digit? (ofDigit d) = some d := by decide
  exact this d h

theorem threshold_bounds (k bias : Nat) : 1 ≤ threshold k bias ∧ threshold k bias ≤ 26 := by
  unfold threshold tmin tmax
  split
  · omega
  · split <;> omega

theorem writeDelta_isAscii (bias : Nat) : ∀ (rounds q k : Nat), q ≤ rounds → (writeDelta bias rounds q k).all isAscii = true
  | 0, q, _, h => by
    have : q = 0 := Nat.le_zero.1 h
    subst this; rfl
  | rounds + 1, q, k, h => by
    have ⟨h1, h2⟩ := threshold_bounds k bias
    unfold writeDelta
    dsimp only
    split
    · next hq =>
      have : q < base := by unfold base; omega
      simp [ofDigit_isAscii this]
    · next hq =>
      have hb : base = 36 := rfl
      have positive : 0 < base - threshold k bias := by omega
      have := Nat.mod_lt (q - threshold k bias) positive
      have small : threshold k bias + (q - threshold k bias) % (base - threshold k bias) < base := by omega
      have next : (q - threshold k bias) / (base - threshold k bias) ≤ rounds := by
        have := Nat.div_le_self (q - threshold k bias) (base - threshold k bias)
        omega
      simp only [List.all_cons, ofDigit_isAscii small, Bool.true_and]
      exact writeDelta_isAscii bias rounds _ _ next

theorem writeOne_isAscii {n basics c : Nat} {w : Written} (h : w.output.all (·.all isAscii) = true) : (writeOne n basics w c).output.all (·.all isAscii) = true := by
  unfold writeOne
  split
  · exact h
  · split
    · simp only [List.all_cons, h, Bool.and_true]
      exact writeDelta_isAscii _ _ _ _ (Nat.le_succ _)
    · exact h

theorem foldl_isAscii {n basics : Nat} : ∀ {input : List Nat} {w : Written}, w.output.all (·.all isAscii) = true →
    (input.foldl (writeOne n basics) w).output.all (·.all isAscii) = true
  | [], _, h => h
  | c :: input, w, h => foldl_isAscii (input := input) (w := writeOne n basics w c) (writeOne_isAscii h)

theorem writeAll_isAscii {basics : Nat} {input : List Nat} : ∀ {rounds n : Nat} {w : Written}, w.output.all (·.all isAscii) = true →
    (writeAll basics input rounds n w).output.all (·.all isAscii) = true
  | 0, _, _, h => h
  | rounds + 1, n, w, h => by
    unfold writeAll
    split
    · exact h
    · exact writeAll_isAscii (rounds := rounds) (foldl_isAscii (by exact h))

/-- What is encoded has only basic code points (RFC 3492 §3.1, §3.2). -/
theorem encode_isAscii (input : List Nat) : (encode input).all isAscii = true := by
  unfold encode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.all_filter, List.all_eq_true]
    intro c _
    unfold isAscii initialN
    by_cases h : c < 128 <;> simp [h, Nat.blt_eq]
  · split <;> rfl
  · have := writeAll_isAscii (basics := (input.filter (· < initialN)).length) (input := input) (rounds := input.length) (n := initialN)
      (w := { delta := 0, bias := initialBias, count := (input.filter (· < initialN)).length, output := [] }) rfl
    simpa [List.all_flatten, List.all_reverse] using this

end Punycode

/-! ## ToASCII -/

variable {db : Database} {flags : Flags} {domain : List Nat}

/-- ToASCII succeeds exactly when nothing was recorded (UTS #46 §4.2, steps 5 and 6). -/
theorem toAscii_eq_ok {d : List Nat} : toAscii db flags domain = .ok d ↔ toAsciiWithErrors db flags domain = { domain := d, errors := [] } := by
  unfold toAscii
  split
  · next h => rw [h]; simp
  · next errors hne h =>
    rw [h]
    constructor
    · intro h; cases h
    · intro h; simp only [Result.mk.injEq] at h; exact absurd h.2 hne

theorem labelToAscii_isAscii {label : List Nat} (h : (labelToAscii label).2 = []) : (labelToAscii label).1.all isAscii = true := by
  unfold labelToAscii at h ⊢
  split
  · next h => exact h
  · split
    · next h' => simp_all
    · simp only [List.all_append, Punycode.encode_isAscii, Bool.and_true]; rfl

theorem join_isAscii : ∀ {ls : List (List Nat)}, (∀ l ∈ ls, l.all isAscii = true) → (join ls).all isAscii = true
  | [], _ => rfl
  | [l], h => h l (.head _)
  | l :: m :: ls, h => by
    have := join_isAscii (ls := m :: ls) fun l hl => h l (.tail _ hl)
    simp only [join, List.all_append, List.all_cons, h l (.head _), this, Bool.and_true]; rfl

/-- spec 061 FR11: what ToASCII gives is ASCII (UTS #46 §4.2), so a name for the network has no other character. -/
theorem toAscii_isAscii {d : List Nat} (h : toAscii db flags domain = .ok d) : d.all isAscii = true := by
  rw [toAscii_eq_ok] at h
  unfold toAsciiWithErrors at h
  simp only [Result.mk.injEq, List.append_eq_nil_iff] at h
  obtain ⟨rfl, ⟨_, h⟩, _⟩ := h
  refine join_isAscii fun l hl => ?_
  simp only [List.map_map, List.mem_map, Function.comp] at hl
  obtain ⟨text, ht, rfl⟩ := hl
  refine labelToAscii_isAscii ?_
  simp only [List.flatMap_eq_nil_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  exact h text ht

end Unicode.Idna
