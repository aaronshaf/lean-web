import EcmaParse.Lex.Lexer

/-!
# A whole text as an instance of a nonterminal

Algorithms also parse texts that are not source text: a numeric string (§7.1.4.1.1), a time zone
offset (§21.4.1.33.1), a pattern (§22.2.3.4). The whole text has to be an instance of the goal symbol.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Lexer

/-- The parse tree of the text `cs` as an instance of `nt` with the parameters `mask`, or that there is
none. The outer `none` when the compiled grammar has no such goal. -/
def whole (L : Lexer) (nt : Name) (mask : Nat) (cs : List Ch) : Option (Res (Option Raw)) :=
  match L.X.instId nt mask with
  | none => none
  | some A =>
    some <| match cs with
      | [] => .ok (L.X.empties.get? A)
      | cs =>
        match L.exactly [A] cs cs.length with
        | .ok (some s) => .ok (s.result A)
        | .ok none => .ok none
        | .ambiguous => .ambiguous
        | .limit => .limit

variable {L : Lexer} {G : Prods}

/-- After `readOn`, the state is right after exactly the code points asked for, or no instance of a goal
goes that far. -/
theorem readOn_spec (ok : L.Ok G) {goals : List Nat} {cs₀ : List Ch} :
    ∀ (n : Nat) {cs : List Ch} {s : St} {r : Option St}, L.readOn n cs s = .ok r →
      s.Right L.C (L.input cs₀) goals → cs = cs₀.drop s.i →
      (∀ s', r = some s' → s'.Right L.C (L.input cs₀) goals ∧ s'.i = s.i + n) ∧
      (r = none → ∀ A ∈ goals, ∀ t, ¬ Der L.C (L.input cs₀) A 0 (s.i + n) t) := by
  have hC : L.C.Ok := ok.compiled.ok
  intro n
  induction n with
  | zero =>
    intro cs s r h right _
    simp only [readOn, Res.ok.injEq] at h; subst h
    exact ⟨fun s' e => by cases e; exact ⟨right, rfl⟩, fun e => by cases e⟩
  | succ n ih =>
    intro cs s r h right hcs
    cases cs with
    | nil =>
      simp only [readOn, Res.ok.injEq] at h; subst h
      refine ⟨fun s' e => (by cases e), fun _ A hA t hd => ?_⟩
      have := hd.stuck hA (j := s.i) fun a t' hk => ?_
      · omega
      · obtain ⟨_, _, c, hc, _⟩ := hk
        have : cs₀[s.i]? = none := by
          rw [List.getElem?_eq_none_iff]
          have := congrArg List.length hcs
          simp only [List.length_nil, List.length_drop] at this; omega
        rw [this] at hc; cases hc
    | cons c cs =>
      have hc : cs₀[s.i]? = some c := by
        have := congrArg List.head? hcs
        rw [List.head?_drop] at this; exact this.symm
      have hcs' : cs = cs₀.drop (s.i + 1) := by
        have := congrArg List.tail hcs
        rw [List.tail_drop] at this; exact this
      have hk := gives ok hc goals
      simp only [readOn] at h
      split at h
      · rename_i hf
        simp only [Res.ok.injEq] at h; subst h
        refine ⟨fun s' e => (by cases e), fun _ A hA t hd => ?_⟩
        have := hd.stuck hA (right.refused hC hk hf)
        omega
      · rename_i s' hf
        obtain ⟨right', hi⟩ := St.feed_right hC right hk
          (fun c ks => by rw [hcs']; exact check_iff _ _ _ _) hf
        have := ih h right' (by rw [hi]; exact hcs')
        rw [hi, show s.i + 1 + n = s.i + (n + 1) by omega] at this
        exact this
      · cases h
      · cases h

/-- `whole` finds the parse tree of the whole text, and no other tree is one. -/
theorem whole_spec (ok : L.Ok G) {nt : Name} {mask : Nat} {cs : List Ch} {r : Option Raw}
    (h : L.whole nt mask cs = some (.ok r)) (t : Raw) :
    r = some t ↔ Derives G .codePoints (lexReading L.U cs) nt mask 0 cs.length t := by
  have hC : L.C.Ok := ok.compiled.ok
  unfold whole at h
  split at h
  · cases h
  · rename_i A hA
    rw [compile_correct ok.compiled hA]
    simp only [Option.some.injEq] at h
    split at h
    · -- the empty text
      simp only [Res.ok.injEq] at h; subst h
      constructor
      · exact fun h => .inr ⟨rfl, h⟩
      · rintro (h | ⟨_, h⟩)
        · have := Engine.Der.lt hC h; simp at this
        · exact h
    · rename_i hne
      have pos : 0 ≠ cs.length := fun e => hne (List.eq_nil_of_length_eq_zero e.symm)
      have only : (Der L.C (L.input cs) A 0 cs.length t ∨ 0 = cs.length ∧ L.X.empties.get? A = some t) ↔
          Der L.C (L.input cs) A 0 cs.length t := by
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact h
          · exact absurd h pos
        · exact .inl
      rw [show L.X.input (lexReading L.U cs) = L.input cs from rfl, only]
      split at h
      · rename_i s hs
        simp only [Res.ok.injEq] at h; subst h
        simp only [exactly] at hs
        split at hs
        · rename_i s₀ h₀
          obtain ⟨right, hi⟩ := St.init_right (I := L.input cs) hC (fun c ks => check_iff cs 0 c ks) h₀
          obtain ⟨h₁, _⟩ := readOn_spec ok cs.length hs right (by rw [hi]; rfl)
          obtain ⟨right', hi'⟩ := h₁ s rfl
          rw [hi, Nat.zero_add] at hi'
          rw [← hi']
          exact ⟨fun ht => (right'.result_sound List.mem_cons_self ht).1,
            fun hd => right'.result_complete List.mem_cons_self hd⟩
        · cases hs
        · cases hs
      · rename_i hs
        simp only [Res.ok.injEq] at h; subst h
        simp only [exactly] at hs
        split at hs
        · rename_i s₀ h₀
          obtain ⟨right, hi⟩ := St.init_right (I := L.input cs) hC (fun c ks => check_iff cs 0 c ks) h₀
          obtain ⟨_, h₂⟩ := readOn_spec ok cs.length hs right (by rw [hi]; rfl)
          rw [hi, Nat.zero_add] at h₂
          exact ⟨(nomatch ·), fun h => absurd h (h₂ rfl A List.mem_cons_self t)⟩
        · cases hs
        · cases hs
      · cases h
      · cases h

/-- `whole` ends at no limit for a text that the tables can index. -/
theorem whole_ends (ok : L.Ok G) {nt : Name} {mask : Nat} {cs : List Ch} (hl : cs.length < 2 ^ 63) :
    L.whole nt mask cs ≠ some .limit := by
  unfold whole
  split
  · exact nofun
  · simp only [ne_eq, Option.some.injEq]
    split
    · exact nofun
    · split
      · exact nofun
      · exact nofun
      · exact nofun
      · rename_i h; exact absurd h (exactly_ends ok hl)

end Lexer
end EcmaParse
