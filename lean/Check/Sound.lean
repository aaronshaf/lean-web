import Check.Bfs

/-!
# What a search result means

- `Check.sound`: after a pass, no run within the scenario breaks the property or gets stuck
  (spec 050 FR2).
- `Check.cut_sound`: a search cut by a bound covered every run up to the depth it reports.
- `Check.trace_replays`: a reported trace is a run of the system that ends in a violation (FR8).
- `Check.shortest`: no run with fewer choices breaks the property (FR4).
- `Check.visits_reachable`: every state the search looks at is reached by a run (FR1).
-/

namespace Check

variable {sys : System} {K : Type} [BEq K] [Hashable K]

/-- Every choice of `r` leads to a state that is not a violation and was visited. -/
def Explored (key : sys.State → K) (visited : Std.HashSet K) (r : sys.State) : Prop :=
  ∀ ch ∈ sys.choices r, ∃ t, sys.next r ch = .state t ∧ sys.bad t = false ∧ key t ∈ visited

theorem Explored.mono {key : sys.State → K} {v v' : Std.HashSet K} {r : sys.State}
    (hv : ∀ k ∈ v, k ∈ v') (h : Explored key v r) : Explored key v' r := by
  intro ch hch
  obtain ⟨t, h₁, h₂, h₃⟩ := h ch hch
  exact ⟨t, h₁, h₂, hv _ h₃⟩

/-- What part of a level's work keeps: visited states stay visited, waiting states stay waiting,
and every newly visited state is waiting. -/
structure Grows (key : sys.State → K) (l l' : Level sys K) : Prop where
  visited : ∀ k ∈ l.visited, k ∈ l'.visited
  next    : ∀ e ∈ l.next, e ∈ l'.next
  new     : ∀ k ∈ l'.visited, k ∈ l.visited ∨ ∃ e ∈ l'.next, key e.state = k

theorem Grows.refl (key : sys.State → K) (l : Level sys K) : Grows key l l :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

theorem Grows.trans {key : sys.State → K} {l₁ l₂ l₃ : Level sys K} (h₁ : Grows key l₁ l₂)
    (h₂ : Grows key l₂ l₃) : Grows key l₁ l₃ where
  visited k h := h₂.visited k (h₁.visited k h)
  next e h := h₂.next e (h₁.next e h)
  new k h := by
    rcases h₂.new k h with h | h
    · rcases h₁.new k h with h | ⟨e, he, hk⟩
      · exact .inl h
      · exact .inr ⟨e, h₂.next e he, hk⟩
    · exact .inr h

/-- What is true of every state waiting for the next level: it is no violation, and its path is a
run from the start with `n` choices. -/
def Waiting (start : sys.State) (n : Nat) (es : List (Found sys)) : Prop :=
  ∀ e ∈ es, sys.bad e.state = false ∧ sys.Run start e.path.reverse e.state ∧ e.path.length = n

section Steps
variable [LawfulBEq K] [LawfulHashable K] {key : sys.State → K} {kind : sys.Choice → Nat}
  {start : sys.State} {n : Nat}

theorem tryChoice_ok {e : Found sys} {ch : sys.Choice} {l l' : Level sys K}
    (hch : ch ∈ sys.choices e.state) (he : sys.Run start e.path.reverse e.state ∧ e.path.length = n)
    (h : tryChoice key kind e ch l = .ok l') :
    Grows key l l' ∧ (Waiting start (n + 1) l.next → Waiting start (n + 1) l'.next) ∧
      ∃ t, sys.next e.state ch = .state t ∧ sys.bad t = false ∧ key t ∈ l'.visited := by
  obtain ⟨visited, next, counts⟩ := l
  simp only [tryChoice] at h
  cases hn : sys.next e.state ch with
  | stuck why => simp [hn] at h
  | state t =>
    simp only [hn] at h
    cases hb : sys.bad t with
    | true => simp [hb] at h
    | false =>
      simp only [hb] at h
      have hfst : (visited.containsThenInsert (key t)).1 = visited.contains (key t) :=
        Std.HashSet.containsThenInsert_fst
      have hsnd : (visited.containsThenInsert (key t)).2 = visited.insert (key t) :=
        Std.HashSet.containsThenInsert_snd
      generalize visited.containsThenInsert (key t) = p at h hfst hsnd
      obtain ⟨seen, v⟩ := p
      simp only at hfst hsnd
      subst hfst hsnd
      have old : ∀ k ∈ visited, k ∈ visited.insert (key t) := fun k hk => by
        rw [Std.HashSet.mem_insert]; exact .inr hk
      have self : key t ∈ visited.insert (key t) := Std.HashSet.mem_insert_self
      cases hc : visited.contains (key t) with
      | true =>
        simp only [hc] at h
        cases h
        refine ⟨⟨old, fun _ h => h, fun k hk => ?_⟩, fun h => h, t, rfl, hb, self⟩
        rw [Std.HashSet.mem_insert] at hk
        rcases hk with hk | hk
        · rw [← eq_of_beq hk]; exact .inl (Std.HashSet.contains_iff_mem.mp hc)
        · exact .inl hk
      | false =>
        simp only [hc] at h
        cases h
        refine ⟨⟨old, fun _ h => .tail _ h, fun k hk => ?_⟩, fun h => ?_, t, rfl, hb, self⟩
        · rw [Std.HashSet.mem_insert] at hk
          rcases hk with hk | hk
          · exact .inr ⟨_, .head _, eq_of_beq hk⟩
          · exact .inl hk
        · intro e' he'
          cases he' with
          | head =>
            refine ⟨hb, ?_, by simp [he.2]⟩
            simp only [List.reverse_cons]
            exact he.1.snoc hch hn
          | tail _ he' => exact h e' he'

theorem expand_ok {e : Found sys} (he : sys.Run start e.path.reverse e.state ∧ e.path.length = n) :
    ∀ {chs : List sys.Choice} {l l' : Level sys K}, (∀ ch ∈ chs, ch ∈ sys.choices e.state) →
      expand key kind e chs l = .ok l' →
      Grows key l l' ∧ (Waiting start (n + 1) l.next → Waiting start (n + 1) l'.next) ∧
        ∀ ch ∈ chs, ∃ t, sys.next e.state ch = .state t ∧ sys.bad t = false ∧ key t ∈ l'.visited
  | [], l, l', _, h => by
    cases h
    exact ⟨.refl key l, fun h => h, by simp⟩
  | ch :: chs, l, l', hchs, h => by
    simp only [expand] at h
    cases h₁ : tryChoice key kind e ch l with
    | error r => simp [h₁] at h
    | ok m =>
      simp only [h₁] at h
      obtain ⟨g₁, w₁, t, ht, hb, hk⟩ := tryChoice_ok (hchs ch (.head _)) he h₁
      obtain ⟨g₂, w₂, r₂⟩ := expand_ok he (fun c hc => hchs c (.tail _ hc)) h
      refine ⟨g₁.trans g₂, fun h => w₂ (w₁ h), fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨t, ht, hb, g₂.visited _ hk⟩
      | tail _ hc => exact r₂ c hc

theorem expandAll_ok : ∀ {es : List (Found sys)} {l l' : Level sys K}, Waiting start n es →
    expandAll key kind es l = .ok l' →
    Grows key l l' ∧ (Waiting start (n + 1) l.next → Waiting start (n + 1) l'.next) ∧
      ∀ e ∈ es, Explored key l'.visited e.state
  | [], l, l', _, h => by
    cases h
    exact ⟨.refl key l, fun h => h, by simp⟩
  | e :: es, l, l', hes, h => by
    simp only [expandAll] at h
    cases h₁ : expand key kind e (sys.choices e.state) l with
    | error r => simp [h₁] at h
    | ok m =>
      simp only [h₁] at h
      obtain ⟨g₁, w₁, r₁⟩ := expand_ok (hes e (.head _)).2 (fun _ h => h) h₁
      obtain ⟨g₂, w₂, r₂⟩ := expandAll_ok (fun e' he' => hes e' (.tail _ he')) h
      refine ⟨g₁.trans g₂, fun h => w₂ (w₁ h), fun e' he' => ?_⟩
      cases he' with
      | head => exact Explored.mono g₂.visited r₁
      | tail _ he' => exact r₂ e' he'

/-- A search stops inside a level only with a run one choice longer than the level: a violation, or
a run that cannot go on. -/
def StopsWell (start : sys.State) (n : Nat) : Result sys → Prop
  | .violation trace s _ => sys.Run start trace s ∧ sys.bad s = true ∧ trace.length = n
  | .stuck trace why _ =>
    ∃ cs s ch, trace = cs ++ [ch] ∧ sys.Run start cs s ∧ ch ∈ sys.choices s ∧
      sys.next s ch = .stuck why
  | _ => False

omit [LawfulBEq K] [LawfulHashable K] in
theorem tryChoice_error {e : Found sys} {ch : sys.Choice} {l : Level sys K} {r : Result sys}
    (hch : ch ∈ sys.choices e.state) (he : sys.Run start e.path.reverse e.state ∧ e.path.length = n)
    (h : tryChoice key kind e ch l = .error r) : StopsWell start (n + 1) r := by
  obtain ⟨visited, next, counts⟩ := l
  simp only [tryChoice] at h
  cases hn : sys.next e.state ch with
  | stuck why =>
    simp only [hn] at h
    cases h
    exact ⟨_, _, _, by simp, he.1, hch, hn⟩
  | state t =>
    simp only [hn] at h
    cases hb : sys.bad t with
    | true =>
      simp only [hb, ↓reduceIte] at h
      cases h
      refine ⟨?_, hb, by simp [he.2]⟩
      simp only [List.reverse_cons]
      exact he.1.snoc hch hn
    | false =>
      simp only [hb] at h
      generalize visited.containsThenInsert (key t) = p at h
      obtain ⟨seen, v⟩ := p
      cases seen <;> simp at h

omit [LawfulBEq K] [LawfulHashable K] in
theorem expand_error {e : Found sys}
    (he : sys.Run start e.path.reverse e.state ∧ e.path.length = n) :
    ∀ {chs : List sys.Choice} {l : Level sys K} {r : Result sys},
      (∀ ch ∈ chs, ch ∈ sys.choices e.state) → expand key kind e chs l = .error r →
      StopsWell start (n + 1) r
  | [], _, _, _, h => by simp [expand] at h
  | ch :: chs, l, r, hchs, h => by
    simp only [expand] at h
    cases h₁ : tryChoice key kind e ch l with
    | error r' =>
      simp only [h₁] at h
      cases h
      exact tryChoice_error (hchs ch (.head _)) he h₁
    | ok m =>
      simp only [h₁] at h
      exact expand_error he (fun c hc => hchs c (.tail _ hc)) h

omit [LawfulBEq K] [LawfulHashable K] in
theorem expandAll_error : ∀ {es : List (Found sys)} {l : Level sys K} {r : Result sys},
    Waiting start n es → expandAll key kind es l = .error r → StopsWell start (n + 1) r
  | [], _, _, _, h => by simp [expandAll] at h
  | e :: es, l, r, hes, h => by
    simp only [expandAll] at h
    cases h₁ : expand key kind e (sys.choices e.state) l with
    | error r' =>
      simp only [h₁] at h
      cases h
      exact expand_error (hes e (.head _)).2 (fun _ h => h) h₁
    | ok m =>
      simp only [h₁] at h
      exact expandAll_error (fun e' he' => hes e' (.tail _ he')) h

/-! ## The invariant between levels -/

/-- Between two levels: every visited canonical form has a state that stands for it, which is
either done (all its choices were tried) or waiting, and every run of at most `n` choices ends in a
state that is no violation and was visited. -/
structure Inv (key : sys.State → K) (start : sys.State) (n : Nat) (waiting : List (Found sys))
    (visited : Std.HashSet K) (done : sys.State → Prop) : Prop where
  waits   : Waiting start n waiting
  stands  : ∀ k ∈ visited, ∃ r, key r = k ∧ sys.bad r = false ∧
    (done r ∨ ∃ e ∈ waiting, e.state = r)
  done    : ∀ r, done r → Explored key visited r
  covered : ∀ cs s, sys.Run start cs s → cs.length ≤ n → sys.bad s = false ∧ key s ∈ visited

omit [LawfulBEq K] [LawfulHashable K] in
/-- From a state whose canonical form has an explored state standing for it, a choice leads to a
visited state that is no violation. -/
theorem explored_next (hkey : sys.Canonical key) {visited : Std.HashSet K} {s r : sys.State}
    (hk : key s = key r) (hs : sys.bad s = false) (hr : sys.bad r = false)
    (he : Explored key visited r) {ch : sys.Choice} (hch : ch ∈ sys.choices s) :
    ∃ t, sys.next s ch = .state t ∧ sys.bad t = false ∧ key t ∈ visited := by
  obtain ⟨ch', hch', hsame⟩ := hkey.step hk hs hr ch hch
  obtain ⟨t', ht', hb', hv'⟩ := he ch' hch'
  rw [ht'] at hsame
  cases hn : sys.next s ch with
  | stuck why => rw [hn] at hsame; exact hsame.elim
  | state t =>
    rw [hn] at hsame
    obtain ⟨h₁, h₂⟩ := hsame
    exact ⟨t, rfl, h₂ ▸ hb', h₁ ▸ hv'⟩

theorem Inv.level (hkey : sys.Canonical key) {es : List (Found sys)} {visited : Std.HashSet K}
    {done : sys.State → Prop} {counts : Counts} {l' : Level sys K}
    (hi : Inv key start n es visited done)
    (h : expandAll key kind es ⟨visited, [], counts⟩ = .ok l') :
    Inv key start (n + 1) l'.next.reverse l'.visited
      (fun r => done r ∨ ∃ e ∈ es, e.state = r) := by
  obtain ⟨g, w, r⟩ := expandAll_ok hi.waits h
  have explored : ∀ r, (done r ∨ ∃ e ∈ es, e.state = r) → Explored key l'.visited r := by
    rintro r (hd | ⟨e, he, rfl⟩)
    · exact (hi.done r hd).mono g.visited
    · exact ‹∀ e ∈ es, Explored key l'.visited e.state› e he
  have w' : Waiting start (n + 1) l'.next := w (by intro e he; cases he)
  refine ⟨?_, ?_, explored, ?_⟩
  · intro e he
    exact w' e (List.mem_reverse.mp he)
  · intro k hk
    rcases g.new k hk with hk | ⟨e, he, hk⟩
    · obtain ⟨r, hr, hb, hd⟩ := hi.stands k hk
      exact ⟨r, hr, hb, .inl hd⟩
    · exact ⟨e.state, hk, (w' e he).1, .inr ⟨e, List.mem_reverse.mpr he, rfl⟩⟩
  · intro cs s hrun hlen
    rcases Nat.lt_or_eq_of_le hlen with hlt | heq
    · obtain ⟨hb, hk⟩ := hi.covered cs s hrun (Nat.le_of_lt_succ hlt)
      exact ⟨hb, g.visited _ hk⟩
    · obtain ⟨cs', ch, rfl⟩ : ∃ cs' ch, cs = cs' ++ [ch] := by
        rcases List.eq_nil_or_concat cs with rfl | ⟨cs', ch, h⟩
        · simp at heq
        · exact ⟨cs', ch, by simpa using h⟩
      obtain ⟨t, ht, hch, hn⟩ := hrun.eq_snoc
      obtain ⟨hb, hk⟩ := hi.covered cs' t ht (by simp at heq; omega)
      obtain ⟨r, hr, hrb, hd⟩ := hi.stands _ hk
      obtain ⟨s', hs', hb', hv'⟩ := explored_next hkey hr.symm hb hrb (explored r hd) hch
      rw [hn] at hs'
      cases hs'
      exact ⟨hb', hv'⟩

theorem Inv.init (hs : sys.bad start = false) :
    Inv key start 0 [⟨start, []⟩] ((∅ : Std.HashSet K).insert (key start)) (fun _ => False) := by
  refine ⟨?_, ?_, fun _ h => h.elim, ?_⟩
  · intro e he
    cases he with
    | head => exact ⟨hs, .nil _, rfl⟩
    | tail _ he => cases he
  · intro k hk
    rw [Std.HashSet.mem_insert] at hk
    rcases hk with hk | hk
    · exact ⟨start, eq_of_beq hk, hs, .inr ⟨_, .head _, rfl⟩⟩
    · exact (Std.HashSet.not_mem_empty hk).elim
  · intro cs s hrun hlen
    have : cs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst this
    cases hrun
    exact ⟨hs, Std.HashSet.mem_insert_self⟩

/-- What each result says, for a search that is `depth` levels in. -/
theorem levels_spec (hkey : sys.Canonical key) {maxStates : Nat} :
    ∀ {fuel depth : Nat} {es : List (Found sys)} {visited : Std.HashSet K} {counts : Counts}
      {done : sys.State → Prop}, Inv key start depth es visited done →
      match levels key kind maxStates fuel depth es visited counts with
      | .pass _ => ∀ cs s, sys.Run start cs s →
          sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t
      | .violation trace s _ => sys.Run start trace s ∧ sys.bad s = true ∧
          ∀ cs t, sys.Run start cs t → sys.bad t = true → trace.length ≤ cs.length
      | .stuck trace why _ => ∃ cs s ch, trace = cs ++ [ch] ∧ sys.Run start cs s ∧
          ch ∈ sys.choices s ∧ sys.next s ch = .stuck why
      | .cut d _ => ∀ cs s, sys.Run start cs s → cs.length ≤ d → sys.bad s = false
  | fuel, depth, [], visited, counts, done, hi => by
    have hl : levels key kind maxStates fuel depth [] visited counts = .pass counts := by
      cases fuel <;> rfl
    rw [hl]
    -- nothing is waiting, so every visited form has a state whose choices were all tried
    have stands : ∀ k ∈ visited, ∃ r, key r = k ∧ sys.bad r = false ∧ Explored key visited r := by
      intro k hk
      obtain ⟨r, hr, hb, hd⟩ := hi.stands k hk
      rcases hd with hd | ⟨e, he, _⟩
      · exact ⟨r, hr, hb, hi.done r hd⟩
      · cases he
    have step : ∀ s, sys.bad s = false → key s ∈ visited → ∀ ch ∈ sys.choices s,
        ∃ t, sys.next s ch = .state t ∧ sys.bad t = false ∧ key t ∈ visited := by
      intro s hb hk ch hch
      obtain ⟨r, hr, hrb, he⟩ := stands _ hk
      exact explored_next hkey hr.symm hb hrb he hch
    have all : ∀ (cs : List sys.Choice) (s : sys.State), sys.Run start cs s →
        sys.bad s = false ∧ key s ∈ visited := by
      intro cs
      -- by the number of choices, taking the last one off
      have : ∀ m cs s, cs.length = m → sys.Run start cs s → sys.bad s = false ∧ key s ∈ visited := by
        intro m
        induction m with
        | zero =>
          intro cs s hlen hrun
          exact hi.covered cs s hrun (by omega)
        | succ m ih =>
          intro cs s hlen hrun
          obtain ⟨cs', ch, rfl⟩ : ∃ cs' ch, cs = cs' ++ [ch] := by
            rcases List.eq_nil_or_concat cs with rfl | ⟨cs', ch, h⟩
            · simp at hlen
            · exact ⟨cs', ch, by simpa using h⟩
          obtain ⟨t, ht, hch, hn⟩ := hrun.eq_snoc
          obtain ⟨hb, hk⟩ := ih cs' t (by simp at hlen; omega) ht
          obtain ⟨s', hs', h⟩ := step t hb hk ch hch
          rw [hn] at hs'
          cases hs'
          exact h
      exact fun s h => this cs.length cs s rfl h
    intro cs s hrun
    obtain ⟨hb, hk⟩ := all cs s hrun
    refine ⟨hb, fun ch hch => ?_⟩
    obtain ⟨t, ht, _⟩ := step s hb hk ch hch
    exact ⟨t, ht⟩
  | 0, depth, e :: es, visited, counts, done, hi => by
    show ∀ cs s, sys.Run start cs s → cs.length ≤ depth → sys.bad s = false
    exact fun cs s hrun hlen => (hi.covered cs s hrun hlen).1
  | fuel + 1, depth, e :: es, visited, counts, done, hi => by
    simp only [levels]
    by_cases hm : maxStates < counts.distinct
    · simp only [hm, ↓reduceIte]
      exact fun cs s hrun hlen => (hi.covered cs s hrun hlen).1
    · simp only [hm, ↓reduceIte]
      cases h : expandAll key kind (e :: es) ⟨visited, [], { counts with depth := depth + 1 }⟩ with
      | error r =>
        have hr := expandAll_error hi.waits h
        cases r with
        | pass _ => exact hr.elim
        | cut _ _ => exact hr.elim
        | stuck trace why _ => exact hr
        | violation trace s _ =>
          obtain ⟨h₁, h₂, h₃⟩ := hr
          refine ⟨h₁, h₂, fun cs t hrun ht => ?_⟩
          rw [h₃]
          rcases Nat.lt_or_ge depth cs.length with hlt | hge
          · exact hlt
          · rw [(hi.covered cs t hrun hge).1] at ht
            cases ht
      | ok l' =>
        obtain ⟨v, next, c⟩ := l'
        exact levels_spec hkey (hi.level hkey h)

end Steps

/-! ## The theorems -/

section Theorems
variable [LawfulBEq K] [LawfulHashable K] {key : sys.State → K} {kind : sys.Choice → Nat}
  {bounds : Bounds} {start s : sys.State} {trace : List sys.Choice} {counts : Counts} {depth : Nat}

theorem search_spec (hkey : sys.Canonical key) :
    match search key kind bounds start with
    | .pass _ => ∀ cs s, sys.Run start cs s →
        sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t
    | .violation trace s _ => sys.Run start trace s ∧ sys.bad s = true ∧
        ∀ cs t, sys.Run start cs t → sys.bad t = true → trace.length ≤ cs.length
    | .stuck trace why _ => ∃ cs s ch, trace = cs ++ [ch] ∧ sys.Run start cs s ∧
        ch ∈ sys.choices s ∧ sys.next s ch = .stuck why
    | .cut d _ => ∀ cs s, sys.Run start cs s → cs.length ≤ d → sys.bad s = false := by
  unfold search
  cases hb : sys.bad start with
  | true => exact ⟨.nil _, hb, fun _ _ _ _ => Nat.zero_le _⟩
  | false => exact levels_spec hkey (Inv.init hb)

/-- spec 050 FR2: after a pass, every run within the scenario satisfies the property, and none gets
stuck. -/
theorem sound (hkey : sys.Canonical key) (h : search key kind bounds start = .pass counts) :
    ∀ s, sys.Reachable start s →
      sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t := by
  have := search_spec (key := key) (kind := kind) (bounds := bounds) (start := start) hkey
  rw [h] at this
  exact fun s ⟨cs, hrun⟩ => this cs s hrun

/-- spec 050 FR8: a reported trace is a run of the system, and it ends in a violation. -/
theorem trace_replays (hkey : sys.Canonical key)
    (h : search key kind bounds start = .violation trace s counts) :
    sys.Run start trace s ∧ sys.bad s = true := by
  have := search_spec (key := key) (kind := kind) (bounds := bounds) (start := start) hkey
  rw [h] at this
  exact ⟨this.1, this.2.1⟩

/-- spec 050 FR4: no violation is reached with fewer choices than the reported one. -/
theorem shortest (hkey : sys.Canonical key)
    (h : search key kind bounds start = .violation trace s counts) :
    ∀ cs t, sys.Run start cs t → sys.bad t = true → trace.length ≤ cs.length := by
  have := search_spec (key := key) (kind := kind) (bounds := bounds) (start := start) hkey
  rw [h] at this
  exact this.2.2

/-- spec 050 FR2: a search cut by a bound is not a pass, but it covered every run of at most
`depth` choices. -/
theorem cut_sound (hkey : sys.Canonical key)
    (h : search key kind bounds start = .cut depth counts) :
    ∀ cs s, sys.Run start cs s → cs.length ≤ depth → sys.bad s = false := by
  have := search_spec (key := key) (kind := kind) (bounds := bounds) (start := start) hkey
  rw [h] at this
  exact this

/-- spec 002 FR13: a run reported as stuck is a run of the system that cannot go on. -/
theorem stuck_replays (hkey : sys.Canonical key) {why : String}
    (h : search key kind bounds start = .stuck trace why counts) :
    ∃ cs s ch, trace = cs ++ [ch] ∧ sys.Run start cs s ∧ ch ∈ sys.choices s ∧
      sys.next s ch = .stuck why := by
  have := search_spec (key := key) (kind := kind) (bounds := bounds) (start := start) hkey
  rw [h] at this
  exact this

/-- spec 050 FR1: when the states of a level are reached by runs, so are all the states the search
finds from them; the first level is the start itself. -/
theorem visits_reachable {n : Nat} {es : List (Found sys)} {visited : Std.HashSet K}
    {l' : Level sys K} (hes : Waiting start n es)
    (h : expandAll key kind es ⟨visited, [], counts⟩ = .ok l') :
    ∀ e ∈ l'.next, sys.Reachable start e.state := by
  obtain ⟨_, w, _⟩ := expandAll_ok hes h
  intro e he
  exact ⟨_, (w (by intro e he; cases he) e he).2.1⟩

end Theorems
end Check
