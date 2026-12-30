import Wasm.Gen.TextModules
import Wasm.Numbers

/-!
# Characters and strings of the text format

What a grammar of characters derives, and how it is read (spec 016 FR2). A string ends at the first quotation mark that no backslash stands before, so a reader
of strings gives what stands behind one, too.
-/

namespace Wasm.Text

/-! ## Characters -/

/-- spec 016 FR2: every character that Lean has can stand in a text. -/
theorem char_iff {s : List Char} {c : Char} : Spec.Tchar s c ↔ s = [c] := by
  constructor
  · intro h; cases h <;> rfl
  · rintro rfl
    rcases c.valid with h | h
    · exact .mk (Nat.le_of_lt_succ h)
    · exact .mk_2 (Nat.succ_le_of_lt h.1)

/-- The characters of identifiers, keywords and numbers. -/
def isIdchar (c : Char) : Bool :=
  let n := c.toNat
  (0x61 ≤ n && n ≤ 0x7A) || (0x30 ≤ n && n ≤ 0x39) || (0x41 ≤ n && n ≤ 0x5A) || n == 0x21 || (0x23 ≤ n && n ≤ 0x27) || (0x2A ≤ n && n ≤ 0x2B) ||
    (0x2D ≤ n && n ≤ 0x2F) || n == 0x3A || (0x3C ≤ n && n ≤ 0x40) || n == 0x5C || (0x5E ≤ n && n ≤ 0x60) || n == 0x7C || n == 0x7E

theorem of_toNat {c : Char} {n : Nat} (h : c.toNat = n) : c = Char.ofNat n := by rw [← h, Char.ofNat_toNat]

/-- spec 016 FR2: an identifier's character is the one that is written. -/
theorem idchar_iff {s : List Char} {c : Char} : Spec.Tidchar s c ↔ s = [c] ∧ isIdchar c = true := by
  constructor
  · intro h
    cases h
    case mk h_1 h_2 => exact ⟨rfl, by simp only [isIdchar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega⟩
    case mk_2 h_1 h_2 => exact ⟨rfl, by simp only [isIdchar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega⟩
    case mk_3 h_1 h_2 => exact ⟨rfl, by simp only [isIdchar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega⟩
    all_goals
      rename_i v is h
      subst is
      have := of_toNat (Char.mk?_eq_some.mp h)
      subst this
      exact ⟨rfl, by decide⟩
  · rintro ⟨rfl, h⟩
    simp only [isIdchar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have sign {n : Nat} (hn : c.toNat = n) (g : Spec.Tidchar [Char.ofNat n] c) : Spec.Tidchar [c] c := by
      have := of_toNat hn
      rw [← this] at g; exact g
    have is {n : Nat} (hn : c.toNat = n) : Char.mk? n = some c := Char.mk?_eq_some.mpr hn
    have all : (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A) ∨ c.toNat = 0x21 ∨ c.toNat = 0x23 ∨
        c.toNat = 0x24 ∨ c.toNat = 0x25 ∨ c.toNat = 0x26 ∨ c.toNat = 0x27 ∨ c.toNat = 0x2A ∨ c.toNat = 0x2B ∨ c.toNat = 0x2D ∨ c.toNat = 0x2E ∨ c.toNat = 0x2F ∨
        c.toNat = 0x3A ∨ c.toNat = 0x3C ∨ c.toNat = 0x3D ∨ c.toNat = 0x3E ∨ c.toNat = 0x3F ∨ c.toNat = 0x40 ∨ c.toNat = 0x5C ∨ c.toNat = 0x5E ∨ c.toNat = 0x5F ∨
        c.toNat = 0x60 ∨ c.toNat = 0x7C ∨ c.toNat = 0x7E := by omega
    rcases all with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact .mk h.1 h.2
    · exact .mk_2 h.1 h.2
    · exact .mk_3 h.1 h.2
    · exact sign h (.mk_4 rfl (is h))
    · exact sign h (.mk_5 rfl (is h))
    · exact sign h (.mk_6 rfl (is h))
    · exact sign h (.mk_7 rfl (is h))
    · exact sign h (.mk_8 rfl (is h))
    · exact sign h (.mk_9 rfl (is h))
    · exact sign h (.mk_10 rfl (is h))
    · exact sign h (.mk_11 rfl (is h))
    · exact sign h (.mk_12 rfl (is h))
    · exact sign h (.mk_13 rfl (is h))
    · exact sign h (.mk_14 rfl (is h))
    · exact sign h (.mk_15 rfl (is h))
    · exact sign h (.mk_16 rfl (is h))
    · exact sign h (.mk_17 rfl (is h))
    · exact sign h (.mk_18 rfl (is h))
    · exact sign h (.mk_19 rfl (is h))
    · exact sign h (.mk_20 rfl (is h))
    · exact sign h (.mk_21 rfl (is h))
    · exact sign h (.mk_22 rfl (is h))
    · exact sign h (.mk_23 rfl (is h))
    · exact sign h (.mk_24 rfl (is h))
    · exact sign h (.mk_25 rfl (is h))
    · exact sign h (.mk_26 rfl (is h))

/-! ## Digits and numbers in strings -/

/-- The number that a hexadecimal digit stands for. -/
def hexdigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if 0x30 ≤ n ∧ n ≤ 0x39 then some (n - 0x30) else if 0x41 ≤ n ∧ n ≤ 0x46 then some (n - 0x37) else if 0x61 ≤ n ∧ n ≤ 0x66 then some (n - 0x57) else none

theorem hexdigit_iff {s : List Char} {n : Nat} : Spec.Thexdigit s n ↔ ∃ c, s = [c] ∧ hexdigit? c = some n := by
  constructor
  · intro h
    cases h with
    | digit h => cases h <;> exact ⟨_, rfl, by decide⟩
    | _ => exact ⟨_, rfl, by decide⟩
  · rintro ⟨c, rfl, h⟩
    simp only [hexdigit?] at h
    have at_ {k : Nat} (hk : c.toNat = k) {m : Nat} (g : Spec.Thexdigit [Char.ofNat k] m) (e : m = n) : Spec.Thexdigit [c] n := by
      rw [of_toNat hk]; exact e ▸ g
    split at h
    · next r =>
      cases h
      have all : c.toNat = 0x30 ∨ c.toNat = 0x31 ∨ c.toNat = 0x32 ∨ c.toNat = 0x33 ∨ c.toNat = 0x34 ∨ c.toNat = 0x35 ∨ c.toNat = 0x36 ∨ c.toNat = 0x37 ∨ c.toNat = 0x38 ∨
        c.toNat = 0x39 := by omega
      rcases all with e | e | e | e | e | e | e | e | e | e
      · exact at_ e (.digit .mk) (by rw [e])
      · exact at_ e (.digit .mk_2) (by rw [e])
      · exact at_ e (.digit .mk_3) (by rw [e])
      · exact at_ e (.digit .mk_4) (by rw [e])
      · exact at_ e (.digit .mk_5) (by rw [e])
      · exact at_ e (.digit .mk_6) (by rw [e])
      · exact at_ e (.digit .mk_7) (by rw [e])
      · exact at_ e (.digit .mk_8) (by rw [e])
      · exact at_ e (.digit .mk_9) (by rw [e])
      · exact at_ e (.digit .mk_10) (by rw [e])
    · split at h
      · next r =>
        cases h
        have all : c.toNat = 0x41 ∨ c.toNat = 0x42 ∨ c.toNat = 0x43 ∨ c.toNat = 0x44 ∨ c.toNat = 0x45 ∨ c.toNat = 0x46 := by omega
        rcases all with e | e | e | e | e | e
        · exact at_ e .mk (by rw [e])
        · exact at_ e .mk_2 (by rw [e])
        · exact at_ e .mk_3 (by rw [e])
        · exact at_ e .mk_4 (by rw [e])
        · exact at_ e .mk_5 (by rw [e])
        · exact at_ e .mk_6 (by rw [e])
      · split at h
        · next r =>
          cases h
          have all : c.toNat = 0x61 ∨ c.toNat = 0x62 ∨ c.toNat = 0x63 ∨ c.toNat = 0x64 ∨ c.toNat = 0x65 ∨ c.toNat = 0x66 := by omega
          rcases all with e | e | e | e | e | e
          · exact at_ e .mk_7 (by rw [e])
          · exact at_ e .mk_8 (by rw [e])
          · exact at_ e .mk_9 (by rw [e])
          · exact at_ e .mk_10 (by rw [e])
          · exact at_ e .mk_11 (by rw [e])
          · exact at_ e .mk_12 (by rw [e])
        · cases h

/-- Go on with a number, digit by digit. One `_` can stand before a digit. -/
def digitsFrom (base : Nat) (digit? : Char → Option Nat) (n : Nat) : List Char → Option Nat
  | [] => some n
  | '_' :: c :: cs => (digit? c).bind fun d => digitsFrom base digit? (base * n + d) cs
  | c :: cs => (digit? c).bind fun d => digitsFrom base digit? (base * n + d) cs

/-- The number that a whole text is. -/
def number? (base : Nat) (digit? : Char → Option Nat) : List Char → Option Nat
  | [] => none
  | c :: cs => (digit? c).bind fun d => digitsFrom base digit? d cs

/-- A grammar of numbers that is written as `Tnum` and `Thexnum` are: a digit, or a number with one more. -/
structure IsNumber (base : Nat) (digit? : Char → Option Nat) (G : List Char → Nat → Prop) : Prop where
  one {c : Char} {d : Nat} : digit? c = some d → G [c] d
  more {s : List Char} {n k : Nat} {c : Char} {d : Nat} : G s n → k ≤ 1 → digit? c = some d → G (s ++ (List.replicate k ['_']).flatten ++ [c]) (base * n + d)
  cases {s : List Char} {n : Nat} : G s n → (∃ c, s = [c] ∧ digit? c = some n) ∨
    ∃ s' n' k c d, G s' n' ∧ k ≤ 1 ∧ digit? c = some d ∧ s = s' ++ (List.replicate k ['_']).flatten ++ [c] ∧ n = base * n' + d

theorem digitsFrom_snoc {base : Nat} {digit? : Char → Option Nat} (no : digit? '_' = none) {c : Char} {d k : Nat} (hc : digit? c = some d) (hk : k ≤ 1) (n : Nat) (s : List Char) :
    ∀ m, digitsFrom base digit? n s = some m → digitsFrom base digit? n (s ++ (List.replicate k ['_']).flatten ++ [c]) = some (base * m + d) := by
  have ne : c ≠ '_' := by rintro rfl; rw [no] at hc; cases hc
  induction n, s using digitsFrom.induct (base := base) with
  | case1 n =>
    intro m h
    cases h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp [digitsFrom, hc]
    · simp [digitsFrom, hc]
  | case2 n c' cs ih =>
    intro m h
    simp only [digitsFrom, Option.bind_eq_some_iff] at h
    obtain ⟨d', hd, h⟩ := h
    simp only [List.cons_append, digitsFrom, hd, Option.bind_some]
    simpa using ih d' m h
  | case3 n c' cs not ih =>
    intro m h
    have plain {t : List Char} (ht : ∀ x y, c' = '_' → t = x :: y → False) : digitsFrom base digit? n (c' :: t) = (digit? c').bind fun d => digitsFrom base digit? (base * n + d) t := by
      rw [digitsFrom]; exact ht
    rw [plain not] at h
    obtain ⟨d', hd, h⟩ := Option.bind_eq_some_iff.mp h
    have ne' : c' ≠ '_' := by rintro rfl; rw [no] at hd; cases hd
    rw [List.append_assoc, List.cons_append, plain (fun _ _ e _ => ne' e), hd, Option.bind_some, ← List.append_assoc]
    exact ih d' m h

/-- spec 016 FR2: a number is read exactly as its grammar has it. -/
theorem number_iff {base : Nat} {digit? : Char → Option Nat} {G : List Char → Nat → Prop} (no : digit? '_' = none) (hG : IsNumber base digit? G) {s : List Char} {n : Nat} :
    number? base digit? s = some n ↔ G s n := by
  constructor
  · have go : ∀ (m : Nat) (s : List Char) (p : List Char), G p m → digitsFrom base digit? m s = some n → G (p ++ s) n := by
      intro m s
      induction m, s using digitsFrom.induct (base := base) with
      | case1 m => intro p g h; cases h; simpa using g
      | case2 m c cs ih =>
        intro p g h
        simp only [digitsFrom, Option.bind_eq_some_iff] at h
        obtain ⟨d, hd, h⟩ := h
        simpa using ih d _ (hG.more g (Nat.le_refl 1) hd) h
      | case3 m c cs not ih =>
        intro p g h
        rw [digitsFrom] at h
        · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
          simpa using ih d _ (hG.more g (Nat.zero_le 1) hd) h
        · exact not
    cases s with
    | nil => intro h; cases h
    | cons c cs =>
      intro h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp (show (digit? c).bind _ = _ from h)
      exact go d cs [c] (hG.one hd) h
  · have go : ∀ (l : Nat) (s : List Char) (n : Nat), s.length ≤ l → G s n → number? base digit? s = some n := by
      intro l
      induction l with
      | zero =>
        intro s n short g
        rcases hG.cases g with ⟨c, rfl, _⟩ | ⟨s', n', k, c, d, _, _, _, rfl, _⟩ <;> simp at short
      | succ l ih =>
        intro s n short g
        rcases hG.cases g with ⟨c, rfl, h⟩ | ⟨s', n', k, c, d, g', hk, hd, rfl, rfl⟩
        · simp [number?, h, digitsFrom]
        · have before := ih s' n' (by simp at short; omega) g'
          cases s' with
          | nil => cases before
          | cons a s' =>
            obtain ⟨d', hd', h⟩ := Option.bind_eq_some_iff.mp (show (digit? a).bind _ = _ from before)
            show (digit? a).bind (fun d => digitsFrom base digit? d (s' ++ _ ++ [c])) = _
            rw [hd', Option.bind_some]
            exact digitsFrom_snoc no hd hk d' s' n' h
    exact go s.length s n (Nat.le_refl _)

theorem hexnum_is_number : IsNumber 16 hexdigit? Spec.Thexnum where
  one h := .hexdigit (hexdigit_iff.mpr ⟨_, rfl, h⟩)
  more g hk h := .hexdigit_2 g hk (hexdigit_iff.mpr ⟨_, rfl, h⟩)
  cases g := by
    cases g with
    | hexdigit g => exact .inl (hexdigit_iff.mp g)
    | hexdigit_2 g hk g' => obtain ⟨c, rfl, h⟩ := hexdigit_iff.mp g'; exact .inr ⟨_, _, _, _, _, g, hk, h, rfl, rfl⟩

/-- spec 016 FR2: hexadecimal numbers. -/
theorem hexnum_iff {s : List Char} {n : Nat} : number? 16 hexdigit? s = some n ↔ Spec.Thexnum s n := number_iff (by decide) hexnum_is_number

/-! ## Strings -/

/-- What a backslash and a character stand for, where that is one character. -/
def escape? : Char → Option Char
  | 't' => some (Char.ofNat 0x09)
  | 'n' => some (Char.ofNat 0x0A)
  | 'r' => some (Char.ofNat 0x0D)
  | '"' => some (Char.ofNat 0x22)
  | '\'' => some (Char.ofNat 0x27)
  | '\\' => some (Char.ofNat 0x5C)
  | _ => none

/-- The characters up to a closing brace, and those behind it. -/
def toBrace : List Char → Option (List Char × List Char)
  | [] => none
  | '}' :: cs => some ([], cs)
  | c :: cs => (toBrace cs).map fun (a, b) => (c :: a, b)

/-- The bytes that the first element of a string stands for, and what stands behind it. -/
def element? : List Char → Option (List Byte × List Char)
  | [] => none
  | '\\' :: 'u' :: '{' :: cs => do
    let (digits, rest) ← toBrace cs
    let n ← number? 16 hexdigit? digits
    let c ← Char.mk? n
    return (Spec.utf8 [c], rest)
  | '\\' :: c :: cs => match escape? c with
    | some e => some (Spec.utf8 [e], cs)
    | none => match cs with
      | [] => none
      | d :: cs => do
        let h_1 ← hexdigit? c
        let h_2 ← hexdigit? d
        return ([UInt8.ofNat (16 * h_1 + h_2)], cs)
  | c :: cs => if 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ c ≠ '"' ∧ c ≠ '\\' then some (Spec.utf8 [c], cs) else none

theorem toBrace_iff {s a b : List Char} : toBrace s = some (a, b) ↔ s = a ++ '}' :: b ∧ '}' ∉ a := by
  induction s generalizing a with
  | nil => simp [toBrace]
  | cons c cs ih =>
    by_cases h : c = '}'
    · subst h
      simp only [toBrace, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
      · rintro ⟨e, no⟩
        cases a with
        | nil => cases e; exact ⟨rfl, rfl⟩
        | cons x a => cases e; exact absurd (List.mem_cons_self ..) no
    · have unfold_ : toBrace (c :: cs) = (toBrace cs).map fun (a, b) => (c :: a, b) := by
        rw [toBrace]; exact h
      rw [unfold_, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨a', b'⟩, h', e⟩
        cases e
        obtain ⟨rfl, no⟩ := ih.mp h'
        exact ⟨rfl, by simp only [List.mem_cons, not_or]; exact ⟨fun e => h e.symm, no⟩⟩
      · rintro ⟨e, no⟩
        cases a with
        | nil => cases e; exact absurd rfl h
        | cons x a => cases e; exact ⟨(a, b), ih.mpr ⟨rfl, fun m => no (List.mem_cons_of_mem _ m)⟩, rfl⟩

theorem number_has_no_brace {s : List Char} {n : Nat} (h : Spec.Thexnum s n) : '}' ∉ s := by
  have digit {t : List Char} {d : Nat} (g : Spec.Thexdigit t d) : '}' ∉ t := by
    obtain ⟨c, rfl, h⟩ := hexdigit_iff.mp g
    rw [List.mem_singleton]; rintro rfl; rw [show hexdigit? '}' = none by decide] at h; cases h
  induction h with
  | hexdigit g => exact digit g
  | @hexdigit_2 _ _ _ k _ _ hk g ih =>
    simp only [List.mem_append, not_or]
    refine ⟨⟨ih, ?_⟩, digit g⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> decide

theorem hexdigit_small {c : Char} {n : Nat} (h : hexdigit? c = some n) : n < 16 := by
  simp only [hexdigit?] at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h

/-- spec 016 FR2: an element of a string is read exactly as its grammar has it, whatever stands behind it. -/
theorem element_iff {s : List Char} {bs : List Byte} {rest : List Char} : element? s = some (bs, rest) ↔ ∃ t, s = t ++ rest ∧ Spec.Tstringelem t bs := by
  constructor
  · intro h
    unfold element? at h
    split at h
    · cases h
    · next cs =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨digits, rest'⟩, h_1, n, h_2, c, h_3, rfl, rfl⟩ := h
      obtain ⟨rfl, -⟩ := toBrace_iff.mp h_1
      have value := Char.mk?_eq_some.mp h_3
      have range : n < 55296 ∨ 57344 ≤ n ∧ n < 1114112 := by
        rw [← value]; rcases c.valid with h | h
        · exact .inl h
        · exact .inr ⟨Nat.succ_le_of_lt h.1, h.2⟩
      exact ⟨"\\u{".toList ++ digits ++ "}".toList, by simp, .stringchar (.hexnum (hexnum_iff.mp h_2) range h_3)⟩
    · next c cs notU =>
      split at h
      · next e he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold escape? at he
        split at he <;> first | cases he; done | skip
        · cases he; exact ⟨"\\t".toList, rfl, .stringchar .mk⟩
        · cases he; exact ⟨"\\n".toList, rfl, .stringchar .mk_2⟩
        · cases he; exact ⟨"\\r".toList, rfl, .stringchar .mk_3⟩
        · cases he; exact ⟨"\\\"".toList, rfl, .stringchar .mk_4⟩
        · cases he; exact ⟨"\\'".toList, rfl, .stringchar .mk_5⟩
        · cases he; exact ⟨"\\\\".toList, rfl, .stringchar .mk_6⟩
      · split at h
        · cases h
        · rename_i d cs
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h_1, e_1, h_2, e_2, rfl, rfl⟩ := h
          have := hexdigit_small e_1
          have := hexdigit_small e_2
          exact ⟨['\\', c, d], rfl, .hexdigit (bs := [c]) (bs_1 := [d]) (hexdigit_iff.mpr ⟨_, rfl, e_1⟩) (hexdigit_iff.mpr ⟨_, rfl, e_2⟩)
            (Byte.mk?_eq_some.mpr (by rw [UInt8.toNat_ofNat']; omega))⟩
    · next c cs _ _ =>
      split at h
      · next plain =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[c], rfl, .stringchar (.char (char_iff.mpr rfl) plain.1 plain.2.1 plain.2.2.1 plain.2.2.2)⟩
      · cases h
  · rintro ⟨t, rfl, g⟩
    cases g with
    | stringchar g =>
      cases g with
      | char g h_1 h_2 h_3 h_4 =>
        cases char_iff.mp g
        rename_i c
        have h_4 : c ≠ '\\' := h_4
        show element? (c :: rest) = _
        rw [element?]
        · rw [ite_eq_left ⟨h_1, h_2, h_3, h_4⟩]
        · rintro _ rfl; exact absurd rfl h_4
        · rintro _ _ rfl; exact absurd rfl h_4
      | hexnum g range h =>
        rename_i c n digits
        show element? ('\\' :: 'u' :: '{' :: (digits ++ "}".toList ++ rest)) = _
        rw [element?, show digits ++ "}".toList ++ rest = digits ++ '}' :: rest by simp, toBrace_iff.mpr ⟨rfl, number_has_no_brace g⟩]
        simp only [Option.bind_eq_bind, Option.bind_some, hexnum_iff.mpr g, h]
        rfl
      | _ => rfl
    | hexdigit g_1 g_2 h =>
      obtain ⟨c, rfl, h_1⟩ := hexdigit_iff.mp g_1
      obtain ⟨d, rfl, h_2⟩ := hexdigit_iff.mp g_2
      rename_i a b byte
      have not {x : Char} (hx : hexdigit? x = none) : c ≠ x := by rintro rfl; rw [hx] at h_1; cases h_1
      have none_ : escape? c = none := by
        unfold escape?
        split <;> first | rfl | exact absurd rfl (not (by decide))
      show element? ('\\' :: c :: d :: rest) = _
      rw [element?]
      · simp only [none_, h_1, h_2, Option.bind_eq_bind, Option.bind_some]
        have := Byte.mk?_eq_some.mp h
        rw [← this]
        simp
      · rintro cs rfl _; exact absurd rfl (not (by decide))

/-- An element begins with no quotation mark, and is not empty. -/
theorem element_begins {t : List Char} {bs : List Byte} (g : Spec.Tstringelem t bs) : ∃ c cs, t = c :: cs ∧ c ≠ '"' := by
  cases g with
  | hexdigit => exact ⟨_, _, rfl, by decide⟩
  | stringchar g =>
    cases g with
    | char g _ _ h _ => cases char_iff.mp g; exact ⟨_, _, rfl, h⟩
    | _ => exact ⟨_, _, rfl, by decide⟩

theorem element_shorter {s : List Char} {bs : List Byte} {rest : List Char} (h : element? s = some (bs, rest)) : rest.length < s.length := by
  obtain ⟨t, rfl, g⟩ := element_iff.mp h
  obtain ⟨c, cs, rfl, _⟩ := element_begins g
  simp only [List.length_append, List.length_cons]
  omega

/-- The elements of a string up to its end, with at most so many characters: their bytes, and what stands behind the quotation mark. -/
def elements? : (fuel : Nat) → List Char → Option (List Byte × List Char)
  | 0, _ => none
  | fuel + 1, s => if s.head? = some '"' then some ([], s.tail) else match element? s with
    | none => none
    | some (bs, rest) => (elements? fuel rest).map fun (more, rest) => (bs ++ more, rest)

theorem elements_iff {fuel : Nat} {s : List Char} {bs : List Byte} {rest : List Char} (enough : s.length < fuel) : elements? fuel s = some (bs, rest) ↔
    ∃ (bss : List (List Byte)) (ts : List (List Char)), s = ts.flatten ++ '"' :: rest ∧ bs = bss.flatten ∧ bss.length = ts.length ∧
      ∀ b t, (b, t) ∈ List.zip bss ts → Spec.Tstringelem t b := by
  induction fuel generalizing s bs with
  | zero => omega
  | succ fuel ih =>
    unfold elements?
    constructor
    · intro h
      split at h
      · next first =>
        cases s with
        | nil => cases first
        | cons c s =>
          cases first
          cases h
          exact ⟨[], [], rfl, rfl, rfl, nofun⟩
      · split at h
        · cases h
        · next b rest' found =>
          obtain ⟨⟨more, last⟩, h, e⟩ := Option.map_eq_some_iff.mp h
          cases e
          have shorter := element_shorter found
          obtain ⟨bss, ts, e, rfl, same, each⟩ := (ih (by omega)).mp h
          obtain ⟨t, rfl, g⟩ := element_iff.mp found
          refine ⟨b :: bss, t :: ts, by rw [e, List.flatten_cons, List.append_assoc], rfl, by simp [same], ?_⟩
          intro b' t' m
          rcases List.mem_cons.mp (show _ ∈ _ :: _ from m) with m | m
          · cases m; exact g
          · exact each b' t' m
    · rintro ⟨bss, ts, rfl, rfl, same, each⟩
      cases ts with
      | nil => cases List.length_eq_zero_iff.mp same; rfl
      | cons t ts => cases bss with
        | nil => cases same
        | cons b bss =>
          have g := each b t (List.mem_cons_self ..)
          have found : element? ((t :: ts).flatten ++ '"' :: rest) = some (b, ts.flatten ++ '"' :: rest) := element_iff.mpr ⟨t, by simp, g⟩
          have shorter := element_shorter found
          obtain ⟨c, cs, e, ne⟩ := element_begins g
          have first : ¬((t :: ts).flatten ++ '"' :: rest).head? = some '"' := by
            rw [e]; simpa using ne
          rw [ite_eq_right first, found]
          show (elements? fuel _).map _ = _
          rw [(ih (by omega)).mpr ⟨bss, ts, rfl, rfl, by simpa using same, fun b' t' m => each b' t' (List.mem_cons_of_mem _ m)⟩]
          rfl

/-- The string that a text begins with: its bytes, and what stands behind it. -/
def string? : List Char → Option (List Byte × List Char)
  | '"' :: cs => (elements? (cs.length + 1) cs).filter fun (bs, _) => bs.length < 2 ^ 32
  | _ => none

/-- spec 016 FR2: a string is read exactly as its grammar has it, whatever stands behind it. So no string begins another one. -/
theorem string_iff {s : List Char} {bs : List Byte} {rest : List Char} : string? s = some (bs, rest) ↔ ∃ t, s = t ++ rest ∧ Spec.Tstring t bs := by
  constructor
  · intro h
    unfold string? at h
    split at h
    · next cs =>
      obtain ⟨h, short⟩ := Option.filter_eq_some_iff.mp h
      obtain ⟨bss, ts, rfl, rfl, same, each⟩ := (elements_iff (Nat.lt_succ_self _)).mp h
      refine ⟨"\"".toList ++ ts.flatten ++ "\"".toList, by simp, ?_⟩
      have g := Spec.Tstring.mk same each (by rw [Numbers.concat_eq]; exact of_decide_eq_true short)
      rwa [Numbers.concat_eq] at g
    · cases h
  · rintro ⟨t, rfl, g⟩
    cases g with
    | mk same each short =>
      rename_i bss ts
      have e : "\"".toList ++ ts.flatten ++ "\"".toList ++ rest = '"' :: (ts.flatten ++ '"' :: rest) := by simp
      rw [e, string?]
      exact Option.filter_eq_some_iff.mpr ⟨(elements_iff (Nat.lt_succ_self _)).mpr ⟨bss, ts, rfl, Numbers.concat_eq _, same, each⟩, decide_eq_true short⟩

end Wasm.Text
