import EcmaParse.Syntax.Again
import EcmaParse.Syntax.Correct

/-!
# Parsing tokens again is right

`Parser.again_spec`: what `again` returns for a sequence of tokens is their parse tree with the other
goal symbol, and the only one; when it returns nothing there is none. `Derives.slice` says that this is
about the same tokens inside the whole source, so a covered node (§5.1.4) derives exactly the tokens of the
node that covers it.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Lexer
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

/-- What `exactly` finds: the state answers for the nonterminals `goals` about the first `n` code points,
or none of them derives those. -/
theorem exactly_spec (ok : L.Ok G) {goals : List Nat} {cs : List Ch} {n : Nat} {r : Option St}
    (h : L.exactly goals cs n = .ok r) :
    (∀ s, r = some s → s.i = n ∧ (∀ A, s.has A = true ↔ ∃ t, s.result A = some t) ∧
      ∀ nt A, L.Named nt A → A ∈ goals → ∀ t,
      s.result A = some t ↔ LexDerives G L.U nt cs n t) ∧
    (r = none → ∀ nt A, L.Named nt A → A ∈ goals → ∀ t, ¬ LexDerives G L.U nt cs n t) := by
  have hC : L.C.Ok := ok.compiled.ok
  simp only [exactly] at h
  split at h
  · rename_i s hs
    obtain ⟨right, hi⟩ := St.init_right (I := L.input cs) hC (fun c ks => check_iff cs 0 c ks) hs
    obtain ⟨h₁, h₂⟩ := readOn_spec ok n h right (by rw [hi]; rfl)
    rw [hi, Nat.zero_add] at h₁ h₂
    constructor
    · intro s' e
      obtain ⟨right', hi'⟩ := h₁ s' e
      refine ⟨hi', fun _ => right'.has_iff, fun nt A hA hm t => ?_⟩
      rw [lexDerives_iff ok hA, ← hi']
      exact ⟨fun ht => (right'.result_sound hm ht).1, fun hd => right'.result_complete hm hd⟩
    · intro e nt A hA hm t hd
      exact h₂ e A hm t ((lexDerives_iff ok hA).mp hd)
  · cases h
  · cases h

end Lexer

/-! ## The same tokens inside a source -/

theorem ReadsText.map {R R' : Reading} {f : Nat → Nat} {lo hi : Nat}
    (hf : ∀ x, lo ≤ x → f (x + 1) = f x + 1)
    (he : ∀ x, lo ≤ x → x < hi → ∀ e r, R.elem x e r → R'.elem (f x) e r) :
    ∀ {cs : List Nat} {x : Nat} {rs : List Raw}, ReadsText R cs x rs → lo ≤ x → x + cs.length ≤ hi →
      ReadsText R' cs (f x) rs ∧ f (x + cs.length) = f x + cs.length := by
  intro cs
  induction cs with
  | nil => intro x rs h _ _; exact ⟨h, rfl⟩
  | cons c cs ih =>
    intro x rs ⟨r, rs', h₁, h₂, h₃⟩ hx hy
    simp only [List.length_cons] at hy
    obtain ⟨h₂, h₄⟩ := ih h₂ (by omega) (by omega)
    rw [hf x hx] at h₂ h₄
    refine ⟨⟨r, rs', he x hx (by omega) _ _ h₁, h₂, h₃⟩, ?_⟩
    simp only [List.length_cons]
    rw [show x + (cs.length + 1) = x + 1 + cs.length by omega, h₄]; omega

theorem Parts.le {G : Prods} {lv : Level} {R : Reading} {env : Name → Bool} {ps : List Part}
    {x y : Nat} {ks ks' : List Raw} (h : Parts G lv R env ps x y ks ks') : x ≤ y := by
  induction h with
  | nil => exact Nat.le_refl _
  | elem _ _ ih => omega
  | text _ _ ih => omega
  | inst _ _ _ _ _ ih₁ ih₂ => omega
  | check _ _ ih => exact ih
  | absent _ ih => exact ih
  | present _ ih => exact ih

/-- A derivation depends only on what the elements and boundaries that it spans answer: when another
reading answers the same at the places `f` gives, it is a derivation there. -/
theorem Parts.map {G : Prods} {lv : Level} {R R' : Reading} {f : Nat → Nat} {lo hi : Nat}
    (hf : ∀ x, lo ≤ x → f (x + 1) = f x + 1)
    (he : ∀ x, lo ≤ x → x < hi → ∀ e r, R.elem x e r → R'.elem (f x) e r)
    (hh : ∀ x, lo ≤ x → x ≤ hi → ∀ c ks, R.holds x c ks → R'.holds (f x) c ks)
    {env : Name → Bool} {ps : List Part} {x y : Nat} {ks ks' : List Raw}
    (h : Parts G lv R env ps x y ks ks') : lo ≤ x → y ≤ hi → Parts G lv R' env ps (f x) (f y) ks ks' := by
  induction h with
  | nil => intro _ _; exact .nil
  | @elem _ _ _ x _ _ _ _ h₁ h₂ ih =>
    intro hx hy
    have := h₂.le
    refine .elem (he x hx (by omega) _ _ h₁) ?_
    rw [← hf x hx]; exact ih (by omega) hy
  | @text _ cs _ x _ _ _ _ h₁ h₂ ih =>
    intro hx hy
    have := h₂.le
    obtain ⟨h₁, h₃⟩ := h₁.map hf he hx (by omega)
    refine .text h₁ ?_
    rw [← h₃]; exact ih (by omega) hy
  | @inst _ _ _ _ _ _ _ x m _ _ _ _ h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hx hy
    have := h₄.le; have := h₅.le
    exact .inst h₁ h₂ h₃ (ih₁ hx (by omega)) (ih₂ (by omega) hy)
  | @check _ _ _ x _ _ _ h₁ h₂ ih =>
    intro hx hy
    have := h₂.le
    exact .check (hh x hx (by omega) _ _ h₁) (ih hx hy)
  | absent _ ih => intro hx hy; exact .absent (ih hx hy)
  | present _ ih => intro hx hy; exact .present (ih hx hy)

section slice
variable {G : Prods} {U : Unicode} {g : Name} {src : List Ch} {ts : List Token} {j n : Nat}

theorem getElem?_slice {x : Nat} (hx : x < n) : ((ts.drop j).take n)[x]? = ts[j + x]? := by
  rw [List.getElem?_take_of_lt hx, List.getElem?_drop]

theorem restAt_slice {x : Nat} (hx : x ≤ n) :
    restAt (restAt src ts j) ((ts.drop j).take n) x = restAt src ts (j + x) := by
  cases x with
  | zero => rfl
  | succ x =>
    simp only [restAt, getElem?_slice (show x < n by omega)]
    rfl

/-- The tokens from `j` to `j + n` are read in the same way when they are taken out of the source.
“The sequence of tokens originally matched by _P_” (§5.1.4) is such a part of the tokens. -/
theorem derives_slice {nt : Name} {mask : Nat} {t : Raw} :
    Derives G .tokens (tokenReading G U (if Nat.beq j 0 then g else n%"InputElementDiv")
      (restAt src ts j) ((ts.drop j).take n)) nt mask 0 n t ↔
    Derives G .tokens (tokenReading G U g src ts) nt mask j (j + n) t := by
  have elem : ∀ x, x < n → ∀ e r,
      (tokenReading G U (if Nat.beq j 0 then g else n%"InputElementDiv")
        (restAt src ts j) ((ts.drop j).take n)).elem x e r ↔
      (tokenReading G U g src ts).elem (j + x) e r := by
    intro x hx e r
    simp only [tokenReading, getElem?_slice hx]
  have holds : ∀ x, x ≤ n → ∀ c ks,
      (tokenReading G U (if Nat.beq j 0 then g else n%"InputElementDiv")
        (restAt src ts j) ((ts.drop j).take n)).holds x c ks ↔
      (tokenReading G U g src ts).holds (j + x) c ks := by
    intro x hx c ks
    simp only [tokenReading, restAt_slice hx]
    cases x with
    | zero => exact Iff.rfl
    | succ x => cases j <;> exact Iff.rfl
  constructor
  · rintro ⟨p, a, qs, ks, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨p, a, qs, ks, h₁, h₂, h₃, ?_, h₅⟩
    exact h₄.map (f := (j + ·)) (lo := 0) (hi := n) (fun x _ => rfl)
      (fun x _ hx e r => (elem x hx e r).mp) (fun x _ hx c ks => (holds x hx c ks).mp)
      (Nat.le_refl _) (Nat.le_refl _)
  · rintro ⟨p, a, qs, ks, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨p, a, qs, ks, h₁, h₂, h₃, ?_, h₅⟩
    have := h₄.map (f := (· - j)) (lo := j) (hi := j + n) (fun x hx => by show x + 1 - j = x - j + 1; omega)
      (fun x hx hy e r h => (elem (x - j) (by omega) e r).mpr
        (by rw [show j + (x - j) = x by omega]; exact h))
      (fun x hx hy c ks h => (holds (x - j) (by omega) c ks).mpr
        (by rw [show j + (x - j) = x by omega]; exact h))
      (Nat.le_refl _) (Nat.le_refl _)
    simpa using this

end slice

namespace Parser
variable {G : Prods} {P : Parser} {nt g₀ : Name} {mask A : Nat} {src : List Ch}

/-- `termsOf` gives what a token is. -/
theorem termsOf_gives (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P g₀ A src ts w)
    {k : Token} {terms : Tok} (hk : P.termsOf w.st k = .ok terms) :
    Engine.Gives P.C (inputOf G P g₀ src (ts ++ [k])) [A] ts.length terms := by
  cases k with
  | semicolon doWhile pos rest =>
    simp only [termsOf, Res.ok.injEq] at hk; subst hk
    exact semiTerms_gives ok ts doWhile pos rest
  | source s n =>
    have permits : ∀ e, Permits P.C (inputOf G P g₀ src (ts ++ [.source s n])) [A] ts.length e →
        w.st.permits P.C e = true := fun e hp =>
      ((h.snoc ok _).permits_iff ok.engine e).mpr (by rw [h.i]; exact hp)
    simp only [termsOf] at hk
    split at hk
    · -- nothing of the lexical grammar
      rename_i hx
      simp only [Res.ok.injEq] at hk; subst hk
      refine tokenTerms_gives ok (st := { w.st with i := n }) (fun a t => term_last) (by simp) (by simp)
        (by simp) fun e he hp nt' hN t hd => ?_
      refine absurd hd ((Lexer.exactly_spec ok.lexer hx).2 rfl nt' e.nt hN ?_ t)
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, permits _ hp⟩, rfl⟩
    · rename_i m hx
      simp only [Res.ok.injEq] at hk; subst hk
      obtain ⟨hi, has, answers⟩ := (Lexer.exactly_spec ok.lexer hx).1 m rfl
      subst hi
      refine tokenTerms_gives ok (fun a t => term_last) (fun e he => (List.mem_filter.mp he).1)
        (fun _ _ => has _)
        (fun e he nt' hN t => (answers nt' e.nt hN (List.mem_map.mpr ⟨e, he, rfl⟩) t).mp)
        fun e he hp nt' hN t hd => ?_
      have he : e ∈ P.toks.filter fun e => w.st.permits P.C e.id := List.mem_filter.mpr ⟨he, permits _ hp⟩
      exact ⟨he, (answers nt' e.nt hN (List.mem_map.mpr ⟨e, he, rfl⟩) t).mpr hd⟩
    · cases hk
    · cases hk

theorem getElem?_appended (ts ks : List Token) {j : Nat} (h : j < ts.length) :
    (ts ++ ks)[j]? = ts[j]? := List.getElem?_append_left h

theorem restAt_appended (ts ks : List Token) {j : Nat} (h : j ≤ ts.length) :
    restAt src (ts ++ ks) j = restAt src ts j := by
  cases j with
  | zero => rfl
  | succ j => simp only [restAt, getElem?_appended ts ks (show j < ts.length by omega)]

/-- When the token `k` does not fit after `ts`, no tree has the tokens `ts ++ k :: ks`. -/
theorem Right.no_tree (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts ks : List Token} {w : Work}
    (h : Right G P g₀ A src ts w) {k : Token} (hk : ¬ Fits G P g₀ src ts w k) (t : Raw) :
    ¬ Derives G .tokens (tokenReading G P.L.U g₀ src (ts ++ k :: ks)) nt mask 0
      (ts ++ k :: ks).length t := by
  intro hd
  rw [compile_correct ok.compiled hA] at hd
  rcases hd with hd | ⟨h0, _⟩
  · obtain ⟨θ, hi, _⟩ := Item.of_der (goals := [A]) List.mem_cons_self hd
    obtain ⟨a, t', hp, ht'⟩ := hi.through ts.length (by simp)
    apply hk
    have whole : w.st.Right P.C (inputOf G P g₀ src (ts ++ k :: ks)) [A] := by
      refine h.st.congr ok.engine (fun j hj a t => ?_) (fun j hj c ks' => ?_)
      · rw [h.i] at hj
        simp only [inputOf, Tables.input, tokenReading, getElem?_appended ts _ hj]
      · rw [h.i] at hj
        simp only [inputOf, Tables.input, tokenReading, restAt_appended ts _ hj]
    refine ⟨a, t', ?_, (whole.permits_iff ok.engine a).mpr (by rw [h.i]; exact hp)⟩
    rw [term_last]
    obtain ⟨e, he, k', hk', hh⟩ := ht'
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hk'
    subst hk'
    exact ⟨e, he, hh⟩
  · simp at h0

theorem readTokens_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) :
    ∀ (ks : List Token) {ts : List Token} {w : Work} {r : Option Work},
      Right G P g₀ A src ts w → P.readTokens ks w = .ok r →
      (∀ w', r = some w' → Right G P g₀ A src (ts ++ ks) w') ∧
      (r = none → ∀ t, ¬ Derives G .tokens (tokenReading G P.L.U g₀ src (ts ++ ks)) nt mask 0
        (ts ++ ks).length t) := by
  intro ks
  induction ks with
  | nil =>
    intro ts w r h hr
    simp only [readTokens, Res.ok.injEq] at hr; subst hr
    simp only [List.append_nil]
    exact ⟨fun w' e => by cases e; exact h, fun e => by cases e⟩
  | cons k ks ih =>
    intro ts w r h hr
    simp only [readTokens] at hr
    split at hr
    · rename_i terms ht
      obtain ⟨p₁, p₂⟩ := push_fits ok h (termsOf_gives ok h ht)
      split at hr
      · rename_i hw
        simp only [Res.ok.injEq] at hr; subst hr
        exact ⟨fun w' e => (by cases e), fun _ => h.no_tree ok hA (p₂ hw)⟩
      · rename_i w' hw
        have := ih (p₁ w' hw).1 hr
        simpa only [List.append_assoc, List.singleton_append] using this
      · cases hr
      · cases hr
    · cases hr
    · cases hr

/-- What `again` returns is the parse tree of the tokens with the goal symbol `nt`, and the only one; when
it returns nothing, there is none. -/
theorem again_spec (ok : P.Ok G) {c : Lexer.Goal} (hc : P.LooksFor P.divTokens g₀ c) {ts : List Token}
    {r : Option Raw}
    (h : P.again nt mask c src ts = some (.ok r)) (t : Raw) :
    r = some t ↔ Derives G .tokens (tokenReading G P.L.U g₀ src ts) nt mask 0 ts.length t := by
  simp only [again] at h
  split at h
  · cases h
  · rename_i A hA
    simp only [Option.some.injEq] at h
    split at h
    · cases h
    · cases h
    · rename_i w hw
      have start := start_spec ok hc hw
      split at h
      · cases h
      · cases h
      · rename_i hr
        cases h
        obtain ⟨_, h₂⟩ := readTokens_spec ok hA ts start hr
        exact ⟨fun e => (by cases e), fun hd => absurd hd (h₂ rfl t)⟩
      · rename_i w' hr
        cases h
        obtain ⟨h₁, _⟩ := readTokens_spec ok hA ts start hr
        exact finish_derives ok hA (h₁ w' rfl) t

end Parser
end EcmaParse
