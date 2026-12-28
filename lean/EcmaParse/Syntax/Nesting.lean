import EcmaParse.Grammar.Every
import EcmaParse.Syntax.Ends
import EcmaParse.Syntax.NodesCorrect

/-!
# Nodes that cover others can be nested to any depth

The pass of `Finish.lean` parses a node again as what it covers, and goes over that in the same way. It is a recursion on the
number of tokens: what is inside of a covered node has fewer than the node. So `Parse.answers` says that the parser as a whole
stops at no limit for a source of less than 2 ^ 62 code points, however deep it is nested, and at nothing that it does not know.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Whether everything inside of an instance of `nt` that has to cover something has fewer tokens than the instance, by the form of
the alternatives: each begins with a token of its own, or it ends with a nonterminal of which this is known and asks for no cover. -/
def Roles.shrinks (G : Prods) (Ro : Roles) : Nat → Name → Bool
  | 0, _ => false
  | f + 1, nt => match G.find? nt with
    | none => false
    | some p => p.alternatives.all fun a => match a.symbols with
      | .terminal _ :: _ => true
      | ss => (Ro.role a.id).cover.isNone && match ss.getLast? with
        | some (.nonterminal nt' _) => shrinks G Ro f nt'
        | _ => false

/-- What the nodes of a program have to cover shrinks. -/
def Roles.allShrink (G : Prods) (Ro : Roles) : Bool :=
  every (fun _ r => match r.cover with
    | some c => Roles.shrinks G Ro 4 c.nt
    | none => true) Ro

/-- Whether everything that has to be covered is an instance that the grammar is compiled for, with all parameters it can have. -/
def Roles.knowsCovers (X : Tables) (Ro : Roles) : Bool :=
  every (fun _ r => match r.cover with
    | some c => (List.range (2 ^ c.given.length)).all fun args => (X.instId c.nt (Finish.coverMask c args)).isSome
    | none => true) Ro

/-- Only the bits of the parameters matter. -/
theorem isSet_mod (p : Name) : ∀ (ps : List Name) (mask : Nat), isSet ps (mask % 2 ^ ps.length) p = isSet ps mask p
  | [], _ => rfl
  | q :: ps, mask => by
    have h₁ : mask % 2 ^ (q :: ps).length % 2 = mask % 2 := by
      rw [List.length_cons, Nat.pow_succ, Nat.mod_mul_left_mod]
    have h₂ : mask % 2 ^ (q :: ps).length / 2 = mask / 2 % 2 ^ ps.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    simp only [isSet, h₁, h₂, isSet_mod p ps (mask / 2)]

theorem Roles.knowsCovers_spec {X : Tables} {Ro : Roles} (h : Ro.knowsCovers X = true) {alt : Name} {r : Role} {c : Cover}
    (hr : Ro.find? alt = some r) (hc : r.cover = some c) (args : Nat) : X.instId c.nt (Finish.coverMask c args) ≠ none := by
  have := every_find? h hr
  rw [hc] at this
  have := List.all_eq_true.mp this (args % 2 ^ c.given.length) (List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
  have same : Finish.coverMask c (args % 2 ^ c.given.length) = Finish.coverMask c args := by
    unfold Finish.coverMask
    congr 1
    funext p
    exact isSet_mod p _ _
  rw [same] at this
  exact Option.isSome_iff_ne_none.mp this

/-- A reason that is an answer: the text is not in the language, or a nonterminal has two derivations over the same part of it. -/
def _root_.Ecma.ParseFailure.IsAnswer : ParseFailure → Prop
  | .syntaxError _ => True
  | .unsupported what => what = n%"ambiguous"
  | .limit => False

namespace Nodes
variable {G : Prods} {P : Parser} {Ro : Roles} {R : Reading} {n : Nat}

mutual
/-- Each node inside of a tree that has to cover something has at most `m` tokens. -/
def Below (Ro : Roles) (m : Nat) : Raw → Prop
  | .node alt _ ks => alt = 0 ∨ BelowAll Ro m (Ro.role alt).cover 0 ks
  | _ => True
/-- The same for the children from number `i` on of a node whose alternative asks for the cover `c`. -/
def BelowAll (Ro : Roles) (m : Nat) (c : Option Cover) (i : Nat) : List Raw → Prop
  | [] => True
  | k :: ks => Below Ro m k ∧ ((Finish.need c i k).isSome = true → k.tokens ≤ m) ∧ BelowAll Ro m c (i + 1) ks
end

mutual
theorem Below.mono {m m' : Nat} (h : m ≤ m') : ∀ {t : Raw}, Below Ro m t → Below Ro m' t
  | .node _ _ _, .inl h0 => .inl h0
  | .node _ _ _, .inr hs => .inr (BelowAll.mono h hs)
  | .absent, _ => trivial
  | .leaf _ _ _, _ => trivial
theorem BelowAll.mono {m m' : Nat} (h : m ≤ m') : ∀ {ks : List Raw} {c : Option Cover} {i : Nat},
    BelowAll Ro m c i ks → BelowAll Ro m' c i ks
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨h₁, h₂, h₃⟩ => ⟨h₁.mono h, fun hn => Nat.le_trans (h₂ hn) h, h₃.mono h⟩
end

mutual
/-- A tree has all of its nodes' tokens. -/
theorem below_tokens : ∀ t : Raw, Below Ro t.tokens t
  | .absent => trivial
  | .leaf _ _ _ => trivial
  | .node alt args ks => by
    by_cases h0 : alt = 0
    · exact .inl h0
    · have hb : Nat.beq alt 0 = false := by
        cases hb : Nat.beq alt 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      refine .inr ?_
      simp only [Raw.tokens, hb, Bool.false_eq_true, ite_false]
      exact belowAll_tokens ks _ _
theorem belowAll_tokens : ∀ (ks : List Raw) (c : Option Cover) (i : Nat), BelowAll Ro (Raw.tokensAll ks) c i ks
  | [], _, _ => trivial
  | k :: ks, c, i => by
    simp only [Raw.tokensAll]
    exact ⟨(below_tokens k).mono (by omega), fun _ => by omega, (belowAll_tokens ks c (i + 1)).mono (by omega)⟩
end

theorem belowAll_append {m : Nat} : ∀ {xs ys : List Raw} {i i' : Nat}, BelowAll Ro m none i xs → BelowAll Ro m none i' ys →
    BelowAll Ro m none i (xs ++ ys)
  | [], [], _, _, _, _ => trivial
  | [], y :: ys, i, _, _, ⟨h₁, _, h₃⟩ => ⟨h₁, nofun, belowAll_append (xs := []) (i := i + 1) trivial h₃⟩
  | _ :: _, _, _, _, ⟨h₁, h₂, h₃⟩, h => ⟨h₁, h₂, belowAll_append h₃ h⟩

/-- The tree is at least a token long, and everything inside of it that has to cover something has fewer tokens. -/
def Shrinks (Ro : Roles) (t : Raw) : Prop := 1 ≤ t.tokens ∧ Below Ro (t.tokens - 1) t

/-- The trees of input elements. -/
theorem shrinks_token (hR : Tokens R n) {j : Nat} {e : Elem} {r : Raw} (h : R.elem j e r) :
    r.tokens = 1 ∧ Shrinks Ro r ∧ ∀ c i, Finish.need c i r = none := by
  obtain ⟨_, ⟨_, _, _, rfl⟩ | ⟨t, rfl⟩⟩ := hR j e r h
  · exact ⟨rfl, ⟨Nat.le_refl _, trivial⟩, fun c i => by cases c <;> rfl⟩
  · exact ⟨rfl, ⟨Nat.le_refl _, .inl rfl⟩, fun c i => by cases c <;> simp [Finish.need, Token.tokenTree]⟩

theorem parts_append {env : Name → Bool} : ∀ {ps qs : List Part} {j i : Nat} {ks ks' : List Raw},
    Parts G .tokens R env (ps ++ qs) j i ks ks' →
      ∃ m ks₁, Parts G .tokens R env ps j m ks ks₁ ∧ Parts G .tokens R env qs m i ks₁ ks' := by
  intro ps qs j i ks ks' h
  generalize hq : ps ++ qs = rs at h
  induction h generalizing ps with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hq
    exact ⟨_, _, .nil, .nil⟩
  | elem h₁ h₂ ih =>
    cases ps with
    | nil => subst hq; exact ⟨_, _, .nil, .elem h₁ h₂⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨m, ks₁, h, h'⟩ := ih hq
      exact ⟨m, ks₁, .elem h₁ h, h'⟩
  | text h₁ h₂ ih =>
    cases ps with
    | nil => subst hq; exact ⟨_, _, .nil, .text h₁ h₂⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨m, ks₁, h, h'⟩ := ih hq
      exact ⟨m, ks₁, .text h₁ h, h'⟩
  | inst h₁ h₂ h₃ h₄ h₅ _ ih =>
    cases ps with
    | nil => subst hq; exact ⟨_, _, .nil, .inst h₁ h₂ h₃ h₄ h₅⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨m, ks₁, h, h'⟩ := ih hq
      exact ⟨m, ks₁, .inst h₁ h₂ h₃ h₄ h, h'⟩
  | check h₁ h₂ ih =>
    cases ps with
    | nil => subst hq; exact ⟨_, _, .nil, .check h₁ h₂⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨m, ks₁, h, h'⟩ := ih hq
      exact ⟨m, ks₁, .check h₁ h, h'⟩
  | absent h ih =>
    cases ps with
    | nil => subst hq; exact ⟨_, _, .nil, .absent h⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨m, ks₁, h, h'⟩ := ih hq
      exact ⟨m, ks₁, .absent h, h'⟩
  | @present _ q _ _ _ _ _ h ih =>
    cases ps with
    | nil => subst hq; exact ⟨_, _, .nil, .present h⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨m, ks₁, h, h'⟩ := ih (ps := q :: ps) (by rw [List.cons_append, hq])
      exact ⟨m, ks₁, .present h, h'⟩

theorem allSome_append {α β : Type} {f : α → Option β} : ∀ {as as' : List α} {bs : List β},
    allSome f (as ++ as') = some bs → ∃ xs ys, allSome f as = some xs ∧ allSome f as' = some ys ∧ bs = xs ++ ys
  | [], as', bs, h => ⟨[], bs, rfl, h, rfl⟩
  | a :: as, as', bs, h => by
    simp only [List.cons_append, allSome] at h ⊢
    split at h
    · rename_i b bs' hb hbs
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨xs, ys, h₁, h₂, rfl⟩ := allSome_append hbs
      exact ⟨b :: xs, ys, by rw [hb, h₁], h₂, rfl⟩
    · cases h

/-- What the last symbol of an alternative reads as comes last. -/
theorem read_last {p : Production} {mask : Nat} {a : Alternative} {ss : List Symbol} {s : Symbol} {qs : List Part}
    (hs : a.symbols = ss ++ [s]) (h : readAlternative G .tokens p mask a = some qs) :
    ∃ ps rs, readSymbol G .tokens s = some rs ∧ qs = ps ++ rs.map fun q => q.mark (semiOf p.nt (isSet p.params mask)) := by
  simp only [readAlternative, Part.at_tokens, hs] at h
  split at h
  · obtain ⟨rs, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [readSymbols] at h₁
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨as, bs, _, h₂, rfl⟩ := allSome_append hx
    simp only [allSome] at h₂
    split at h₂
    · rename_i b _ hb he
      simp only [Option.some.injEq] at he h₂; subst he; subst h₂
      exact ⟨as.flatten.map fun q => q.mark (semiOf p.nt (isSet p.params mask)), b, hb, by simp⟩
    · cases h₂
  · cases h

theorem mark_word (s : Semi) (cs : List Nat) : ∃ e, Part.mark s (.elem (.word cs)) = .elem e := by
  unfold Part.mark
  split
  · exact ⟨_, rfl⟩
  · rename_i h; cases h
  · exact ⟨_, rfl⟩

theorem tokensAll_append : ∀ ks ks' : List Raw, Raw.tokensAll (ks ++ ks') = Raw.tokensAll ks + Raw.tokensAll ks'
  | [], _ => (Nat.zero_add _).symm
  | k :: ks, ks' => by simp only [List.cons_append, Raw.tokensAll, tokensAll_append ks ks', Nat.add_assoc]

theorem shrinks_spec (ro : Ro.Ok G) (hR : Tokens R n) : ∀ (f : Nat) {nt : Name} {mask j i : Nat} {t : Raw},
    Ro.shrinks G f nt = true → Derives G .tokens R nt mask j i t → Shrinks Ro t
  | 0, _, _, _, _, _, h, _ => by cases h
  | f + 1, nt, mask, j, i, t, h, hd => by
    obtain ⟨p, a, qs, ks, hG, ha, hr, hp, rfl⟩ := hd
    have ids := fun nt p hG a ha => (ro.ids nt p hG a ha).1
    have h0 : Nat.beq a.id 0 = false := by
      cases hb : Nat.beq a.id 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (ids nt p hG a ha)
    simp only [Roles.shrinks, hG, List.all_eq_true] at h
    have ha' := h a ha
    have noText := readAlternative_noText hr
    split at ha'
    · -- it begins with a token of its own
      rename_i cs ss hs
      obtain ⟨e, qs', rfl⟩ : ∃ e qs', qs = .elem e :: qs' := by
        simp only [readAlternative, Part.at_tokens, hs] at hr
        split at hr
        · obtain ⟨rs, hr₁, rfl⟩ := Option.map_eq_some_iff.mp hr
          simp only [readSymbols] at hr₁
          obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp hr₁
          simp only [allSome, readSymbol] at hx
          split at hx
          · rename_i b _ hb _
            simp only [Option.some.injEq] at hb hx; subst hb; subst hx
            simp only [List.flatten_cons, List.cons_append, List.nil_append, List.map_cons]
            obtain ⟨e, he⟩ := mark_word (semiOf p.nt (isSet p.params mask)) cs
            exact ⟨e, _, by rw [he]⟩
          · cases hx
        · cases hr
      cases hp with
      | @elem _ _ _ _ _ r _ _ h₁ h₂ =>
        obtain ⟨new, rfl, _⟩ := kids_of_parts ids hR h₂ fun q hq => noText q (List.mem_cons_of_mem _ hq)
        obtain ⟨one, ⟨_, below⟩, none_⟩ := shrinks_token (Ro := Ro) hR h₁
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_reverse,
          List.cons_append]
        refine ⟨by simp only [Raw.tokens, h0, Bool.false_eq_true, ite_false, Raw.tokensAll]; omega, .inr ?_⟩
        simp only [Raw.tokens, h0, Bool.false_eq_true, ite_false, Raw.tokensAll, one, Nat.add_sub_cancel_left]
        exact ⟨below.mono (by omega), fun hn => absurd hn (by simp [none_]), belowAll_tokens _ _ _⟩
    · -- it ends with a nonterminal of which this is known
      rename_i hne
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ha'
      obtain ⟨hc, ha'⟩ := ha'
      split at ha'
      · rename_i nt' args hl
        obtain ⟨ss, hs⟩ := List.getLast?_eq_some_iff.mp hl
        obtain ⟨ps, rs, hrs, rfl⟩ := read_last hs hr
        obtain ⟨m, ks₁, hp₁, hp₂⟩ := parts_append hp
        obtain ⟨new, rfl, _⟩ := kids_of_parts ids hR hp₁ fun q hq => noText q (List.mem_append_left _ hq)
        -- the last child
        obtain ⟨t', hks, hsh⟩ : ∃ t', ks = t' :: (new.reverse ++ []) ∧ Shrinks Ro t' := by
          simp only [readSymbol] at hrs
          split at hrs
          · rename_i hnone
            simp only [Option.some.injEq] at hrs; subst hrs
            cases hp₂ with
            | inst hG' => rw [hnone] at hG'; cases hG'
          · split at hrs
            · simp only [Option.some.injEq] at hrs; subst hrs
              cases hp₂ with
              | elem h₁ h₂ => cases h₂; exact ⟨_, rfl, (shrinks_token hR h₁).2.1⟩
            · simp only [Option.some.injEq] at hrs; subst hrs
              cases hp₂ with
              | inst hG' ha₁ hr₁ hp₁ h₂ =>
                cases h₂
                exact ⟨_, rfl, shrinks_spec ro hR f ha' ⟨_, _, _, _, hG', ha₁, hr₁, hp₁, rfl⟩⟩
        subst hks
        obtain ⟨one, below⟩ := hsh
        have total : Raw.tokensAll (new ++ [t']) = Raw.tokensAll new + t'.tokens := by
          simp only [tokensAll_append, Raw.tokensAll, Nat.add_zero]
        simp only [List.append_nil, List.reverse_cons, List.reverse_reverse]
        refine ⟨by simp only [Raw.tokens, h0, Bool.false_eq_true, ite_false, total]; omega, .inr ?_⟩
        simp only [Raw.tokens, h0, Bool.false_eq_true, ite_false, total, hc]
        exact belowAll_append ((belowAll_tokens new none 0).mono (by omega)) (i' := 0) ⟨below.mono (by omega), nofun, trivial⟩
      · cases ha'

/-! ## The pass stops at no limit of its own -/

section walk
variable {g₀ : Name} {src : List Ch} {ts : List Token}
  {covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)}

/-- The engine's tables can index the tokens of the source, and the code points from each of them on. -/
structure Indexed (src : List Ch) (ts : List Token) : Prop where
  source : src.length < 2 ^ 63
  each : ∀ k ∈ ts, k.left < 2 ^ 63
  tokens : ts.length ≤ 2 ^ 63

/-- The hypothesis about nodes that others cover: when everything in the tree that has to cover something has less than `f` tokens,
the pass over it gives an answer. -/
def Ends (G : Prods) (P : Parser) (Ro : Roles) (g₀ : Name) (src : List Ch) (ts : List Token) (f : Nat)
    (covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)) : Prop :=
  ∀ (strict : Bool) (t : Raw) (a : Finish.At) (m j i : Nat) (e : ParseFailure),
    KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → AtIs P g₀ src ts a j → j ≤ ts.length → Below Ro m t → m < f →
    covered strict t a = .error e → e.IsAnswer

theorem cover_ends (ok : P.Ok G) (ro : Ro.Ok G) (hu : Indexed src ts) {f : Nat} (hno : Ends G P Ro g₀ src ts f covered)
    {k : Raw} {n : ParseNode} {a : Finish.At} {id mask j i : Nat} {strict : Bool} {c : Cover} {e : ParseFailure}
    (hc : Ro.shrinks G 4 c.nt = true) (known : P.X.instId c.nt mask ≠ none)
    (hk : KidAt G (tokenReading G P.L.U g₀ src ts) ts.length k j i)
    (ha : AtIs P g₀ src ts a j) (hj : j ≤ ts.length) (hf : k.tokens ≤ f)
    (h : Finish.cover P covered c mask strict k n a id = .error e) : e.IsAnswer := by
  unfold Finish.cover at h
  split at h
  · cases h
  · split at h
    · rename_i hagain
      unfold Parser.again at hagain
      split at hagain
      · rename_i hn; exact absurd hn known
      · cases hagain
    · cases h; rfl
    · rename_i hagain
      rw [ha.toks, ha.rest] at hagain
      have := Parser.restAt_le (n := 2 ^ 63 - 1) (Nat.le_sub_one_of_lt hu.source) (fun k hk => Nat.le_sub_one_of_lt (hu.each k hk)) j
      refine (Parser.again_ends ok ha.first (by omega) (fun k hk => hu.each k ?_) ?_ hagain).elim
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hk)
      · have := hu.tokens
        rw [List.length_take, List.length_drop]; omega
    · cases h; trivial
    · rename_i t hagain
      split at h
      · cases h
      · rename_i e' he
        simp only [Except.error.injEq] at h; subst h
        have hD := (again_derives ok hk ha hj hagain t).mp rfl
        have hk' := KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1) (tokens_reading G P.L.U g₀ src ts) hD
        obtain ⟨one, below⟩ := shrinks_spec ro (tokens_reading G P.L.U g₀ src ts) 4 hc hD
        have same : t.tokens = k.tokens := by have := hk'.tokens.1; have := hk.tokens.1; omega
        exact hno _ _ _ _ _ _ _ hk' (ha.numbered _) hj below (by omega) he

/-- What the roles have to say about covers: they shrink, and are known. -/
structure CoversOk (G : Prods) (P : Parser) (Ro : Roles) : Prop where
  shrink : Ro.allShrink G = true
  known : Ro.knowsCovers P.X = true

mutual
theorem node_ends (ok : P.Ok G) (ro : Ro.Ok G) (all : CoversOk G P Ro) (hu : Indexed src ts)
    (hcov : Covers G P Ro g₀ src ts covered) {f m : Nat} (hno : Ends G P Ro g₀ src ts f covered) (hf : m ≤ f) :
    ∀ (t : Raw) {strict : Bool} {a : Finish.At} {j i : Nat} {e : ParseFailure},
      KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → AtIs P g₀ src ts a j → j ≤ ts.length → Below Ro m t →
      Finish.node P Ro covered strict t a = .error e → e.IsAnswer
  | .absent, strict, a, j, i, e, hk, ha, hj, hb, h => by cases h
  | .leaf _ _ _, strict, a, j, i, e, hk, ha, hj, hb, h => by cases h
  | .node alt args ks, strict, a, j, i, e, hk, ha, hj, below, h => by
    cases hk with
    | @token t _ _ _ hlt => cases h
    | @inst nt _ _ _ _ _ hD h0 hks =>
      have hb : Nat.beq alt 0 = false := by
        cases hb : Nat.beq alt 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      simp only [Finish.node, hb, Bool.false_eq_true, ite_false] at h
      obtain h0' | below := below
      · exact absurd h0' h0
      split at h
      · rename_i e' he
        simp only [Except.error.injEq] at h; subst h
        exact nodes_ends ok ro all hu hcov hno hf ks (fun c hc => role_some (·.cover) rfl hc) hks (ha.numbered _) hj below he
      · split at h
        · cases h
        · split at h
          · cases h; trivial
          · cases h
theorem nodes_ends (ok : P.Ok G) (ro : Ro.Ok G) (all : CoversOk G P Ro) (hu : Indexed src ts)
    (hcov : Covers G P Ro g₀ src ts covered) {f m : Nat} (hno : Ends G P Ro g₀ src ts f covered) (hf : m ≤ f) {alt : Name} :
    ∀ (ks : List Raw) {outer inner : Bool} {c : Option Cover} {p : Nat} {code : List Bool} {a : Finish.At} {j i : Nat}
      {e : ParseFailure}, (∀ c', c = some c' → ∃ r, Ro.find? alt = some r ∧ r.cover = some c') →
      KidsAt G (tokenReading G P.L.U g₀ src ts) ts.length ks j i → AtIs P g₀ src ts a j → j ≤ ts.length →
      BelowAll Ro m c p ks → Finish.nodes P Ro covered outer inner c p code ks a = .error e → e.IsAnswer
  | [], outer, inner, c, p, code, a, j, i, e, _, hks, ha, hj, _, h => by cases h
  | k :: ks, outer, inner, c, p, code, a, j, i, e, hc, hks, ha, hj, ⟨below, hneed, rest⟩, h => by
    cases hks with
    | @cons _ _ _ m' _ hk hks =>
      simp only [Finish.nodes] at h
      split at h
      · rename_i e' he
        simp only [Except.error.injEq] at h; subst h
        exact node_ends ok ro all hu hcov hno hf k hk ha hj below he
      · rename_i n₁ a₁ hn₁
        obtain ⟨_, ha₁⟩ := node_spec ok ro hcov k hk ha hj hn₁
        split at h
        · rename_i e' he
          simp only [Except.error.injEq] at h; subst h
          cases hx : Finish.need c p k with
          | none => simp only [hx] at he; cases he
          | some x =>
            obtain ⟨c', mask⟩ := x
            simp only [hx] at he
            obtain ⟨rfl, args, rfl⟩ : c = some c' ∧ ∃ args, mask = Finish.coverMask c' args := by
              cases c with
              | none => simp [Finish.need] at hx
              | some c₁ =>
                cases k with
                | node _ args _ =>
                  simp only [Finish.need] at hx
                  split at hx
                  · simp only [Option.some.injEq, _root_.Prod.mk.injEq] at hx
                    obtain ⟨rfl, rfl⟩ := hx; exact ⟨rfl, args, rfl⟩
                  · cases hx
                | _ => simp [Finish.need] at hx
            obtain ⟨r, hr, hr'⟩ := hc _ rfl
            have shrinks := every_find? all.shrink hr
            simp only [hr'] at shrinks
            exact cover_ends ok ro hu hno shrinks (Roles.knowsCovers_spec all.known hr hr' args) hk ha hj
              (Nat.le_trans (hneed (by rw [hx]; rfl)) hf) he
        · split at h
          · cases h
          · rename_i e' he
            simp only [Except.error.injEq] at h; subst h
            exact nodes_ends ok ro all hu hcov hno hf ks hc hks (ha₁.numbered _) (hk.tokens.2 hj) rest he
end

theorem nodeTo_ends (ok : P.Ok G) (ro : Ro.Ok G) (all : CoversOk G P Ro) (hu : Indexed src ts) : ∀ f : Nat,
    Ends G P Ro g₀ src ts f (Finish.nodeTo P Ro f)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ hm _ => by cases hm
  | f + 1 => fun strict t a m j i e hk ha hj below hm h =>
    node_ends ok ro all hu (nodeTo_spec ok ro f) (nodeTo_ends ok ro all hu f) (Nat.le_of_lt_succ hm) t hk ha hj below h

end walk
end Nodes

/-- With one level more than the source has tokens, or with any greater number, the pass over the parse tree gives an answer. -/
theorem Parse.nodes_end {G : Prods} {P : Parser} {Ro : Roles} (ok : P.Ok G) (ro : Ro.Ok G) (all : Nodes.CoversOk G P Ro)
    {nt : Name} {mask depth : Nat} {src : List Ch} {ts : List Token} {t : Raw} (h : P.run nt mask src = some (.tree ts t))
    (hu : Nodes.Indexed src ts) (hd : ts.length < depth) {strict : Bool} {e : ParseFailure}
    (he : P.nodes Ro depth nt strict src ts t = .error e) : e.IsAnswer := by
  obtain ⟨hp, _⟩ := Parse.sound ok h
  have tree : Tree G P.L.U nt mask src ts t := by cases hp <;> assumption
  have hk := Nodes.KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
    (Nodes.tokens_reading G P.L.U _ src ts) tree
  unfold Parser.nodes at he
  split at he
  · cases he
  · rename_i e' hn
    simp only [Except.error.injEq] at he; subst he
    refine Nodes.nodeTo_ends ok ro all hu _ _ _ _ t.tokens _ _ _ hk ⟨rfl, rfl, ?_⟩ (Nat.zero_le _) (Nodes.below_tokens t) ?_ hn
    · exact ok.start nt
    · have := hk.tokens.1; omega

/-- What the parser says instead of a Parse Node is an answer, for a source of less than 2 ^ 62 code points, however long and however
deep nested it is. `T` is about the grammar's semicolons, and `goal` says that the goal symbol is none of a class body's
(`Twice.isGoal`). -/
theorem Parse.answers {G : Prods} {P : Parser} {Ro : Roles} {T : Twice} (ok : P.Ok G) (ro : Ro.Ok G)
    (all : Nodes.CoversOk G P Ro) (semis : T.For P) {nt : Name} {mask : Nat} (goal : T.isGoal P nt mask = true) {src : List Ch}
    (hl : src.length < 2 ^ 62) {strict : Bool} {e : ParseFailure} (h : P.parse Ro nt mask strict src = .error e) : e.IsAnswer := by
  unfold Parser.parse at h
  split at h
  · rename_i hn
    unfold Parser.run at hn
    split at hn
    · rename_i hi; simp [Twice.isGoal, hi] at goal
    · cases hn
  · cases h; rfl
  · rename_i hn; exact (Parser.run_ends ok semis (fun _ => Twice.isGoal_spec goal) hl hn).elim
  · cases h; trivial
  · rename_i ts t hr
    have small : ts.length ≤ 2 ^ 63 := Parser.run_ends ok semis (fun _ => Twice.isGoal_spec goal) hl hr
    have left := (Parse.sound ok hr).1.left_le
    exact Parse.nodes_end ok ro all hr ⟨by omega, fun k hk => Nat.lt_of_le_of_lt (left k hk) (by omega), small⟩
      (Nat.lt_succ_self _) h

end EcmaParse
