import Wasm.Text.Strings

/-!
# Comments of the text format

A block comment ends at the first `;)` that no `(;` inside of it takes. The reader counts how many are open, so a comment in a comment takes no frame of the
stack. The two signs that it looks at are read from the left: in `;(;` the bracket begins a comment, and in `(;;)` the second semicolon ends one (spec 016 FR2).
-/

namespace Wasm.Text

/-! ## Block comments -/

/-- What stands behind the end of a block comment, where `depth + 1` of them are open. -/
def behindBlock : (depth : Nat) → List Char → Option (List Char)
  | _, [] => none
  | d, ';' :: ')' :: cs => match d with
    | 0 => some cs
    | d + 1 => behindBlock d cs
  | d, '(' :: ';' :: cs => behindBlock (d + 1) cs
  | d, _ :: cs => behindBlock d cs

/-- What the reader does at a character that begins no end and no comment. -/
theorem behindBlock_other {d : Nat} {c : Char} {cs : List Char} (h_1 : c = ';' → cs.head? ≠ some ')') (h_2 : c = '(' → cs.head? ≠ some ';') :
    behindBlock d (c :: cs) = behindBlock d cs := by
  rw [behindBlock]
  · intro x e_1 e_2; subst e_1 e_2; exact h_1 rfl rfl
  · intro x e_1 e_2; subst e_1 e_2; exact h_2 rfl rfl

/-- Something that a reader passes over at any depth, whatever stands behind it. -/
def Passed (t : List Char) : Prop := ∀ d rest, behindBlock d (t ++ rest) = behindBlock d rest

theorem Passed.flatten {bss : List (List Char)} (h : ∀ bs ∈ bss, Passed bs) : Passed bss.flatten := by
  induction bss with
  | nil => exact fun _ _ => rfl
  | cons bs bss ih =>
    intro d rest
    rw [List.flatten_cons, List.append_assoc, h bs (by simp), ih fun b hb => h b (by simp [hb])]

theorem signs {c : Char} {k : Nat} : (List.replicate k [c]).flatten = List.replicate k c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

/-- Semicolons before something that is no closing bracket. -/
theorem behindBlock_semicolons {d k : Nat} {cs : List Char} (h : cs.head? ≠ some ')') : behindBlock d (List.replicate k ';' ++ cs) = behindBlock d cs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, behindBlock_other (fun _ => ?_) (fun e => absurd e (by decide)), ih]
    cases k with
    | zero => exact h
    | succ k => simp [List.replicate_succ]

/-- Opening brackets before something that is no semicolon. -/
theorem behindBlock_brackets {d k : Nat} {cs : List Char} (h : cs.head? ≠ some ';') : behindBlock d (List.replicate k '(' ++ cs) = behindBlock d cs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, behindBlock_other (fun e => absurd e (by decide)) (fun _ => ?_), ih]
    cases k with
    | zero => exact h
    | succ k => simp [List.replicate_succ]

theorem brackets_head {k : Nat} {cs : List Char} {c : Char} (h : cs.head? ≠ some c) (hc : c ≠ '(') : (List.replicate k '(' ++ cs).head? ≠ some c := by
  cases k with
  | zero => exact h
  | succ k => rw [List.replicate_succ, List.cons_append, List.head?_cons]; intro e; cases e; exact hc rfl

/-- What a block comment has in it: its characters and comments, and semicolons before its end. -/
def Inside (t : List Char) : Prop := ∃ (bss : List (List Char)) (k : Nat), (∀ bs ∈ bss, Spec.Tblockchar bs) ∧ t = bss.flatten ++ List.replicate k ';'

theorem blockcomment_iff {t : List Char} : Spec.Tblockcomment t ↔ ∃ u, Inside u ∧ t = '(' :: ';' :: (u ++ [';', ')']) := by
  constructor
  · rintro ⟨h⟩
    rename_i bss k
    exact ⟨_, ⟨bss, k, h, rfl⟩, by rw [show ";".toList = [';'] from rfl, signs]; simp⟩
  · rintro ⟨u, ⟨bss, k, h, rfl⟩, rfl⟩
    have := Spec.Tblockcomment.mk (k := k) h
    rw [show ";".toList = [';'] from rfl, signs] at this
    simpa using this

mutual
theorem blockcomment_passed {t : List Char} : Spec.Tblockcomment t → Passed t
  | .mk (bss := bss) (k := k) h => fun d rest => by
    have inside := Passed.flatten fun bs hb => blockchar_passed (h bs hb)
    rw [show ";".toList = [';'] from rfl, signs, show "(;".toList ++ bss.flatten ++ List.replicate k ';' ++ ";)".toList ++ rest =
      '(' :: ';' :: (bss.flatten ++ (List.replicate k ';' ++ ';' :: ')' :: rest)) by simp, behindBlock, inside, behindBlock_semicolons (by simp), behindBlock]
theorem blockchar_passed {t : List Char} : Spec.Tblockchar t → Passed t
  | .char (c := c) (bs := bs) g h_1 h_2 => fun d rest => by
    obtain rfl := char_iff.mp g
    exact behindBlock_other (fun e => absurd e h_1) fun e => absurd e h_2
  | .char_2 (c := c) (k := k) (bs := bs) _ g h_1 h_2 h_3 => fun d rest => by
    obtain rfl := char_iff.mp g
    rw [show ";".toList = [';'] from rfl, signs, List.append_assoc, behindBlock_semicolons (by simpa using h_2)]
    exact behindBlock_other (fun e => absurd e h_1) fun e => absurd e h_3
  | .char_3 (c := c) (k := k) (k_1 := j) (bs := bs) many g h_1 h_2 => fun d rest => by
    obtain rfl := char_iff.mp g
    have first : ([c] ++ rest).head? ≠ some ';' := by simpa using h_1
    have before : (List.replicate j '(' ++ ([c] ++ rest)).head? ≠ some ')' := by
      cases j with
      | zero => exact absurd rfl many
      | succ j => simp [List.replicate_succ]
    rw [show ";".toList = [';'] from rfl, show "(".toList = ['('] from rfl, signs, signs, List.append_assoc, List.append_assoc, behindBlock_semicolons before,
      behindBlock_brackets first]
    exact behindBlock_other (fun e => absurd e h_1) fun e => absurd e h_2
  | .blockcomment (k := k) (k_1 := j) (bs := bs) g => fun d rest => by
    have passed := blockcomment_passed g d rest
    obtain ⟨u, _, e⟩ := blockcomment_iff.mp g
    have first (c : Char) (hc : c ≠ '(') : (bs ++ rest).head? ≠ some c := by rw [e]; intro h; cases h; exact hc rfl
    rw [show ";".toList = [';'] from rfl, show "(".toList = ['('] from rfl, signs, signs, List.append_assoc, List.append_assoc,
      behindBlock_semicolons (brackets_head (first _ (by decide)) (by decide)), behindBlock_brackets (first _ (by decide)), passed]
end

/-! ### What is passed over is a comment -/

/-- One more thing in a comment. Signs that stand before it are a part of it. -/
theorem Inside.cons {t u : List Char} (ht : Spec.Tblockchar t) (hu : Inside u) : Inside (t ++ u) := by
  obtain ⟨bss, k, h, rfl⟩ := hu
  exact ⟨t :: bss, k, by simpa using ⟨ht, h⟩, by simp⟩

/-- A semicolon before what is in a comment, where no closing bracket follows it. -/
theorem Inside.semicolon {u : List Char} (h : Inside u) (first : u.head? ≠ some ')') : Inside (';' :: u) := by
  obtain ⟨bss, k, each, rfl⟩ := h
  cases bss with
  | nil => exact ⟨[], k + 1, by simp, by simp [List.replicate_succ]⟩
  | cons t bss =>
    refine ⟨(';' :: t) :: bss, k, ?_, by simp⟩
    have rest := fun bs hb => each bs (List.mem_cons_of_mem _ hb)
    have ht := each t (List.mem_cons_self ..)
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, rest⟩
    cases ht with
    | char g h_1 h_2 =>
      rename_i c
      obtain rfl := char_iff.mp g
      have g := Spec.Tblockchar.char_2 (k := 1) (by decide) g h_1 (by simpa using first) h_2
      simpa using g
    | char_2 many g h_1 h_2 h_3 =>
      rename_i c k' bs
      have g := Spec.Tblockchar.char_2 (k := k' + 1) (by omega) g h_1 h_2 h_3
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc] at g
      exact g
    | char_3 many g h_1 h_2 =>
      rename_i c k' j bs
      have g := Spec.Tblockchar.char_3 (k := k' + 1) many g h_1 h_2
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc] at g
      simpa using g
    | blockcomment g =>
      rename_i k' j bs
      have g := Spec.Tblockchar.blockcomment (k := k' + 1) (k_1 := j) g
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc] at g
      simpa using g

/-- A bracket before what is in a comment, where no semicolon follows it. -/
theorem Inside.bracket {u : List Char} (h : Inside u) (first : u.head? ≠ some ';') (some_ : u ≠ []) : Inside ('(' :: u) := by
  obtain ⟨bss, k, each, rfl⟩ := h
  cases bss with
  | nil => cases k with
    | zero => exact absurd rfl some_
    | succ k => exact absurd rfl first
  | cons t bss =>
    refine ⟨('(' :: t) :: bss, k, ?_, by simp⟩
    have rest := fun bs hb => each bs (List.mem_cons_of_mem _ hb)
    have ht := each t (List.mem_cons_self ..)
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, rest⟩
    cases ht with
    | char g h_1 h_2 =>
      rename_i c
      obtain rfl := char_iff.mp g
      simpa using Spec.Tblockchar.char_3 (k := 0) (k_1 := 1) (by decide) g h_1 h_2
    | char_2 many g h_1 h_2 h_3 =>
      rename_i c k' bs
      cases k' with
      | zero => exact absurd rfl many
      | succ k' => exact absurd (by simp [List.replicate_succ]) first
    | char_3 many g h_1 h_2 =>
      rename_i c k' j bs
      cases k' with
      | zero => simpa [List.replicate_succ] using Spec.Tblockchar.char_3 (k := 0) (k_1 := j + 1) (by omega) g h_1 h_2
      | succ k' => exact absurd (by simp [List.replicate_succ]) first
    | blockcomment g =>
      rename_i k' j bs
      cases k' with
      | zero => simpa [List.replicate_succ] using Spec.Tblockchar.blockcomment (k := 0) (k_1 := j + 1) g
      | succ k' => exact absurd (by simp [List.replicate_succ]) first

theorem Inside.nil : Inside [] := ⟨[], 0, by simp, rfl⟩

/-- What the reader passes over until `d + 1` comments are closed: the rest of the innermost one with its end, and then the same of those around it. -/
def Closes : (depth : Nat) → List Char → Prop
  | 0, t => ∃ u, Inside u ∧ t = u ++ [';', ')']
  | d + 1, t => ∃ u v, Inside u ∧ t = u ++ (';' :: ')' :: v) ∧ Closes d v

/-- Before the first end there can be anything that is allowed in a comment. -/
theorem Closes.change {d : Nat} {t : List Char} (h : Closes d t) :
    ∃ u w, Inside u ∧ t = u ++ (';' :: ')' :: w) ∧ ∀ u', Inside u' → Closes d (u' ++ (';' :: ')' :: w)) := by
  cases d with
  | zero => obtain ⟨u, hu, rfl⟩ := h; exact ⟨u, [], hu, rfl, fun u' h => ⟨u', h, rfl⟩⟩
  | succ d => obtain ⟨u, v, hu, rfl, hv⟩ := h; exact ⟨u, v, hu, rfl, fun u' h => ⟨u', v, h, rfl, hv⟩⟩

theorem closes_of_behindBlock {d : Nat} {s rest : List Char} (h : behindBlock d s = some rest) : ∃ t, s = t ++ rest ∧ Closes d t := by
  induction d, s using behindBlock.induct with
  | case1 d => simp [behindBlock] at h
  | case2 cs =>
    simp only [behindBlock, Option.some.injEq] at h
    exact ⟨[';', ')'], by rw [h]; rfl, [], .nil, rfl⟩
  | case3 cs d ih =>
    simp only [behindBlock] at h
    obtain ⟨t, rfl, closes⟩ := ih h
    exact ⟨';' :: ')' :: t, rfl, [], t, .nil, rfl, closes⟩
  | case4 d cs ih =>
    simp only [behindBlock] at h
    obtain ⟨t, rfl, u, v, hu, rfl, closes⟩ := ih h
    obtain ⟨u', w, hu', rfl, change⟩ := closes.change
    refine ⟨'(' :: ';' :: (u ++ (';' :: ')' :: (u' ++ (';' :: ')' :: w)))), rfl, ?_⟩
    have comment : Spec.Tblockchar ('(' :: ';' :: (u ++ [';', ')'])) := by
      simpa using Spec.Tblockchar.blockcomment (k := 0) (k_1 := 0) (blockcomment_iff.mpr ⟨u, hu, rfl⟩)
    simpa using change _ (hu'.cons comment)
  | case5 d c cs not_1 not_2 ih =>
    have h_1 : c = ';' → cs.head? ≠ some ')' := by
      rintro rfl e; cases cs with | nil => cases e | cons x cs => cases e; exact not_1 cs rfl rfl
    have h_2 : c = '(' → cs.head? ≠ some ';' := by
      rintro rfl e; cases cs with | nil => cases e | cons x cs => cases e; exact not_2 cs rfl rfl
    rw [behindBlock_other h_1 h_2] at h
    obtain ⟨t, rfl, closes⟩ := ih h
    obtain ⟨u, w, hu, rfl, change⟩ := closes.change
    refine ⟨c :: (u ++ (';' :: ')' :: w)), rfl, change (c :: u) ?_⟩
    by_cases e_1 : c = ';'
    · subst e_1
      refine hu.semicolon fun first => h_1 rfl ?_
      cases u with
      | nil => cases first
      | cons x u => exact first
    · by_cases e_2 : c = '('
      · subst e_2
        cases u with
        | nil => exact absurd rfl (h_2 rfl)
        | cons x u => exact hu.bracket (h_2 rfl) (by simp)
      · exact hu.cons (.char (char_iff.mpr rfl) e_1 e_2)

/-- spec 016 FR2: a block comment is read exactly as its grammar has it, whatever stands behind it: “the *look-ahead* restrictions on the productions for `Tblockchar`
disambiguate the grammar such that only well-bracketed uses of block comment delimiters are allowed.” -/
theorem behindBlock_iff {s rest : List Char} : behindBlock 0 s = some rest ↔ ∃ t, s = t ++ rest ∧ Spec.Tblockcomment ('(' :: ';' :: t) := by
  constructor
  · intro h
    obtain ⟨t, rfl, u, hu, rfl⟩ := closes_of_behindBlock h
    exact ⟨_, rfl, blockcomment_iff.mpr ⟨u, hu, rfl⟩⟩
  · rintro ⟨t, rfl, g⟩
    obtain ⟨u, ⟨bss, k, each, rfl⟩, e⟩ := blockcomment_iff.mp g
    obtain rfl := (List.cons.inj (List.cons.inj e).2).2
    rw [show bss.flatten ++ List.replicate k ';' ++ [';', ')'] ++ rest = bss.flatten ++ (List.replicate k ';' ++ ';' :: ')' :: rest) by simp,
      Passed.flatten fun bs hb => blockchar_passed (each bs hb), behindBlock_semicolons (by simp), behindBlock]

/-! ## Line comments -/

/-- What stands behind the end of a line. -/
def behindLine : List Char → List Char
  | [] => []
  | c :: cs => if c = '\n' then cs else if c = '\r' then (if cs.head? = some '\n' then cs.tail else cs) else behindLine cs

/-- spec 016 FR2: “a *line comment*, started with a double semicolon `;;` and extending to the end of the line”. The grammar has the end of the input as a string
without characters, `Teof`, so by it alone a comment could end anywhere (`Wasm.Test.TwoMeanings.line_comments_end_anywhere`). -/
def IsLine (t rest : List Char) : Prop :=
  ∃ cs, (∀ c ∈ cs, c ≠ '\n' ∧ c ≠ '\r') ∧ (t = cs ∧ rest = [] ∨ t = cs ++ ['\n'] ∨ t = cs ++ ['\r'] ∧ rest.head? ≠ some '\n' ∨ t = cs ++ ['\r', '\n'])

theorem behindLine_plain {c : Char} {cs : List Char} (h : c ≠ '\n' ∧ c ≠ '\r') : behindLine (c :: cs) = behindLine cs := by
  rw [behindLine, ite_eq_right h.1, ite_eq_right h.2]

theorem behindLine_iff {s rest : List Char} : behindLine s = rest ↔ ∃ t, s = t ++ rest ∧ IsLine t rest := by
  constructor
  · intro h
    induction s with
    | nil => cases h; exact ⟨[], rfl, [], by simp, .inl ⟨rfl, rfl⟩⟩
    | cons c cs ih =>
      by_cases n : c = '\n'
      · subst n; cases h; exact ⟨['\n'], rfl, [], by simp, .inr (.inl rfl)⟩
      · by_cases r : c = '\r'
        · subst r
          cases cs with
          | nil => cases h; exact ⟨['\r'], rfl, [], by simp, .inr (.inr (.inl ⟨rfl, by decide⟩))⟩
          | cons x xs =>
            by_cases e : x = '\n'
            · subst e; cases h; exact ⟨['\r', '\n'], rfl, [], by simp, .inr (.inr (.inr rfl))⟩
            · have : behindLine ('\r' :: x :: xs) = x :: xs := by
                rw [behindLine, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by simpa using e)]
              rw [this] at h
              subst h
              exact ⟨['\r'], rfl, [], by simp, .inr (.inr (.inl ⟨rfl, by simpa using e⟩))⟩
        · rw [behindLine_plain ⟨n, r⟩] at h
          obtain ⟨t, rfl, u, plain, end_⟩ := ih h
          refine ⟨c :: t, rfl, c :: u, ?_, ?_⟩
          · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨⟨n, r⟩, plain⟩
          · rcases end_ with ⟨rfl, e⟩ | rfl | ⟨rfl, e⟩ | rfl
            · exact .inl ⟨rfl, e⟩
            · exact .inr (.inl rfl)
            · exact .inr (.inr (.inl ⟨rfl, e⟩))
            · exact .inr (.inr (.inr rfl))
  · rintro ⟨t, rfl, cs, plain, end_⟩
    induction cs generalizing t with
    | nil =>
      rcases end_ with ⟨rfl, rfl⟩ | rfl | ⟨rfl, e⟩ | rfl
      · rfl
      · rfl
      · show behindLine ('\r' :: rest) = rest
        rw [behindLine, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right e]
      · rfl
    | cons c cs ih =>
      have first := plain c (List.mem_cons_self ..)
      have others := fun x hx => plain x (List.mem_cons_of_mem _ hx)
      rcases end_ with ⟨rfl, e⟩ | rfl | ⟨rfl, e⟩ | rfl <;> refine (behindLine_plain first).trans (ih _ others ?_)
      · exact .inl ⟨rfl, e⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl ⟨rfl, e⟩))
      · exact .inr (.inr (.inr rfl))

theorem flatten_chars (cs : List Char) : (cs.map fun c => [c]).flatten = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

/-- spec 016 FR2: a line comment is one of the grammar, too. -/
theorem IsLine.comment {t rest : List Char} (h : IsLine t rest) : Spec.Tlinecomment (';' :: ';' :: t) := by
  obtain ⟨cs, plain, end_⟩ := h
  have chars : ∀ bs ∈ cs.map fun c => [c], Spec.Tlinechar bs := by
    intro bs h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact .mk (char_iff.mpr rfl) (fun e => (plain c hc).1 (of_toNat e)) fun e => (plain c hc).2 (of_toNat e)
  have one {u : List Char} (h : Spec.Tlinecomment.or1 u) : Spec.Tlinecomment (';' :: ';' :: (cs ++ u)) := by
    have := Spec.Tlinecomment.mk chars h
    rw [flatten_chars] at this
    simpa using this
  rcases end_ with ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | rfl
  · simpa using one (.case_2 .mk)
  · exact one (.case_1 .mk)
  · exact one (.case_1 .mk_2)
  · exact one (.case_1 .mk_3)

end Wasm.Text
