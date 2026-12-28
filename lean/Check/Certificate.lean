import Std.Data.HashMap
import Check.System

/-!
# Certificates

A finished search as a theorem (spec 050 FR10). A certificate lists the states a search found, in
the order it found them, as the search tree: for each state, where each of its choices leads, either
to a new state (the next one in the list) or back to the canonical form of a listed one. Checking it
never searches: `certOk` runs every choice once and compares canonical forms, by structural
recursion, so the kernel can do it (spec 011 FR14, spec 005 DEC-1).

`certify` makes a certificate with compiled code. It needs no proof: a wrong certificate does not
check.
-/

namespace Check

variable {sys : System} {K : Type}

/-! ## The meaning: a set of states the system cannot leave -/

/-- Every choice of the listed states leads to the canonical form of a listed state, and no state on
the way is a violation. -/
structure Closed (key : sys.State → K) (states : List sys.State) : Prop where
  good : ∀ s ∈ states, sys.bad s = false
  step : ∀ s ∈ states, ∀ ch ∈ sys.choices s,
    ∃ t, sys.next s ch = .state t ∧ sys.bad t = false ∧ ∃ u ∈ states, key t = key u

/-- spec 050 FR10: when the start has the canonical form of a state in a closed list, no run breaks
the property and none gets stuck. -/
theorem Closed.sound {key : sys.State → K} {states : List sys.State} {start : sys.State}
    (hkey : sys.Canonical key) (hc : Closed key states) (hb : sys.bad start = false)
    (hs : ∃ u ∈ states, key start = key u) :
    ∀ s, sys.Reachable start s →
      sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t := by
  -- one choice from a state with a listed form leads to a state with a listed form
  have step : ∀ s, sys.bad s = false → (∃ u ∈ states, key s = key u) → ∀ ch ∈ sys.choices s,
      ∃ t, sys.next s ch = .state t ∧ sys.bad t = false ∧ ∃ u ∈ states, key t = key u := by
    rintro s hb ⟨u, hu, hk⟩ ch hch
    obtain ⟨ch', hch', hsame⟩ := hkey.step hk hb (hc.good u hu) ch hch
    obtain ⟨t', ht', hb', v, hv, hkv⟩ := hc.step u hu ch' hch'
    rw [ht'] at hsame
    cases hn : sys.next s ch with
    | stuck why => rw [hn] at hsame; exact hsame.elim
    | state t =>
      rw [hn] at hsame
      exact ⟨t, rfl, hsame.2 ▸ hb', v, hv, hsame.1.trans hkv⟩
  rintro s ⟨cs, hrun⟩
  have all : sys.bad s = false ∧ ∃ u ∈ states, key s = key u := by
    induction hrun with
    | nil => exact ⟨hb, hs⟩
    | cons hch hn _ ih =>
      obtain ⟨t, ht, h⟩ := step _ hb hs _ hch
      rw [hn] at ht
      cases ht
      exact ih h.1 h.2
  refine ⟨all.1, fun ch hch => ?_⟩
  obtain ⟨t, ht, _⟩ := step s all.1 all.2 ch hch
  exact ⟨t, ht⟩

/-! ## Certificates and their check -/

/-- Where a choice leads. -/
inductive Target where
  /-- to a state that is not listed yet: it is listed next -/
  | new
  /-- to the canonical form of the state listed `n` places before the newest one -/
  | old (n : Nat)
deriving Repr, DecidableEq, Inhabited

/-- For each state in the order found, where its choices lead, in order. -/
abbrev Certificate := List (List Target)

/-- The `n`-th item of a list, counting from 0. -/
def nth : List K → Nat → Option K
  | [], _ => none
  | k :: ks, n => match n with
    | 0 => some k
    | n + 1 => nth ks n

variable [DecidableEq K]

/-- Check where the choices of `s` lead. `queue` holds the states listed and not checked yet, oldest
first; `listed` the canonical forms of all listed states, newest first. -/
def targetsOk (key : sys.State → K) (s : sys.State) :
    List sys.Choice → List Target → (queue : List sys.State) → (listed : List K) →
      Option (List sys.State × List K)
  | [], [], queue, listed => some (queue, listed)
  | ch :: chs, target :: targets, queue, listed =>
    match sys.next s ch with
    | .stuck _ => none
    | .state t =>
      match sys.bad t with
      | true => none
      | false =>
        match target with
        | .new => targetsOk key s chs targets (queue ++ [t]) (key t :: listed)
        | .old n =>
          match nth listed n with
          | none => none
          | some k =>
            match decide (key t = k) with
            | true => targetsOk key s chs targets queue listed
            | false => none
  | _, _, _, _ => none

/-- Check every listed state. -/
def statesOk (key : sys.State → K) :
    Certificate → (queue : List sys.State) → (listed : List K) → Bool
  | [], [], _ => true
  | targets :: cert, s :: queue, listed =>
    match targetsOk key s (sys.choices s) targets queue listed with
    | none => false
    | some (queue, listed) => statesOk key cert queue listed
  | _, _, _ => false

/-- Whether a certificate shows that no run from `start` breaks the property or gets stuck. -/
def certOk (key : sys.State → K) (start : sys.State) (cert : Certificate) : Bool :=
  match sys.bad start with
  | true => false
  | false => statesOk key cert [start] [key start]

omit [DecidableEq K] in
theorem mem_of_nth {l : List K} {n : Nat} {k : K} (h : nth l n = some k) : k ∈ l := by
  induction l generalizing n with
  | nil => simp [nth] at h
  | cons a l ih =>
    simp only [nth] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (ih h)

/-- What checking a state's choices shows: `seen` are all the states listed so far, newest first. -/
theorem targetsOk_spec {key : sys.State → K} {s : sys.State} :
    ∀ {chs : List sys.Choice} {targets : List Target} {queue queue' : List sys.State}
      {seen : List sys.State} {listed' : List K},
      targetsOk key s chs targets queue (seen.map key) = some (queue', listed') →
      ∃ new : List sys.State, queue' = queue ++ new ∧ listed' = (new.reverse ++ seen).map key ∧
        (∀ t ∈ new, sys.bad t = false) ∧
        ∀ ch ∈ chs, ∃ t, sys.next s ch = .state t ∧ sys.bad t = false ∧
          ∃ u ∈ new.reverse ++ seen, key t = key u := by
  intro chs
  induction chs with
  | nil =>
    intro targets queue queue' seen listed' h
    cases targets with
    | nil =>
      simp only [targetsOk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp, by simp, by simp⟩
    | cons => simp [targetsOk] at h
  | cons ch chs ih =>
    intro targets queue queue' seen listed' h
    cases targets with
    | nil => simp [targetsOk] at h
    | cons target targets =>
      simp only [targetsOk] at h
      cases hn : sys.next s ch with
      | stuck why => simp [hn] at h
      | state t =>
        simp only [hn] at h
        cases hb : sys.bad t with
        | true => simp [hb] at h
        | false =>
          simp only [hb] at h
          cases target with
          | new =>
            simp only at h
            obtain ⟨new, hq, hl, hg, hc⟩ := ih (seen := t :: seen) h
            refine ⟨t :: new, by simp [hq], by simp [hl], ?_, ?_⟩
            · intro u hu
              cases hu with
              | head => exact hb
              | tail _ hu => exact hg u hu
            · intro c hcm
              cases hcm with
              | head => exact ⟨t, hn, hb, t, by simp, rfl⟩
              | tail _ hcm =>
                obtain ⟨t', h₁, h₂, u, hu, h₃⟩ := hc c hcm
                exact ⟨t', h₁, h₂, u, by simpa using hu, h₃⟩
          | old n =>
            simp only at h
            cases hl : nth (seen.map key) n with
            | none => simp [hl] at h
            | some k =>
              simp only [hl] at h
              cases hd : decide (key t = k) with
              | false => simp [hd] at h
              | true =>
                simp only [hd] at h
                have hk : key t = k := of_decide_eq_true hd
                obtain ⟨new, hq, hl', hg, hc⟩ := ih h
                refine ⟨new, hq, hl', hg, ?_⟩
                intro c hcm
                cases hcm with
                | head =>
                  obtain ⟨u, hu, huk⟩ := List.mem_map.mp (mem_of_nth hl)
                  exact ⟨t, hn, hb, u, List.mem_append_right _ hu, hk.trans huk.symm⟩
                | tail _ hcm => exact hc c hcm

/-- What checking all states shows: a closed list of states that contains those listed so far. -/
theorem statesOk_spec {key : sys.State → K} :
    ∀ {cert : Certificate} {queue seen done : List sys.State},
      statesOk key cert queue (seen.map key) = true →
      (∀ s ∈ seen, sys.bad s = false ∧ (s ∈ queue ∨ s ∈ done)) →
      (∀ s ∈ done, ∀ ch ∈ sys.choices s,
        ∃ t, sys.next s ch = .state t ∧ sys.bad t = false ∧ ∃ u ∈ seen, key t = key u) →
      (∀ s ∈ queue, s ∈ seen) →
      ∃ states, Closed key states ∧ ∀ s ∈ seen, s ∈ states := by
  intro cert
  induction cert with
  | nil =>
    intro queue seen done h hseen hdone _
    cases queue with
    | cons => simp [statesOk] at h
    | nil =>
      refine ⟨seen, ⟨fun s hs => (hseen s hs).1, fun s hs ch hch => ?_⟩, fun _ h => h⟩
      rcases (hseen s hs).2 with h | h
      · cases h
      · exact hdone s h ch hch
  | cons targets cert ih =>
    intro queue seen done h hseen hdone hqueue
    cases queue with
    | nil => simp [statesOk] at h
    | cons s queue =>
      simp only [statesOk] at h
      cases ht : targetsOk key s (sys.choices s) targets queue (seen.map key) with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨queue', listed'⟩ := p
        simp only [ht] at h
        obtain ⟨new, rfl, rfl, hg, hc⟩ := targetsOk_spec ht
        have h₁ : ∀ u ∈ new.reverse ++ seen,
            sys.bad u = false ∧ (u ∈ queue ++ new ∨ u ∈ s :: done) := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · have hu := List.mem_reverse.mp hu
            exact ⟨hg u hu, .inl (List.mem_append_right _ hu)⟩
          · obtain ⟨hb, h | h⟩ := hseen u hu
            · cases h with
              | head => exact ⟨hb, .inr (.head _)⟩
              | tail _ h => exact ⟨hb, .inl (List.mem_append_left _ h)⟩
            · exact ⟨hb, .inr (.tail _ h)⟩
        have h₂ : ∀ u ∈ s :: done, ∀ ch ∈ sys.choices u, ∃ t, sys.next u ch = .state t ∧
            sys.bad t = false ∧ ∃ v ∈ new.reverse ++ seen, key t = key v := by
          intro u hu ch hch
          cases hu with
          | head => exact hc ch hch
          | tail _ hu =>
            obtain ⟨t, h₁, h₂, v, hv, h₃⟩ := hdone u hu ch hch
            exact ⟨t, h₁, h₂, v, List.mem_append_right _ hv, h₃⟩
        have h₃ : ∀ u ∈ queue ++ new, u ∈ new.reverse ++ seen := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact List.mem_append_right _ (hqueue u (.tail _ hu))
          · exact List.mem_append_left _ (List.mem_reverse.mpr hu)
        obtain ⟨states, hclosed, hsub⟩ := ih h h₁ h₂ h₃
        exact ⟨states, hclosed, fun u hu => hsub u (List.mem_append_right _ hu)⟩

/-- spec 050 FR10: a certificate that checks proves that no run breaks the property and that none
gets stuck. -/
theorem certificate_sound {key : sys.State → K} {start : sys.State} {cert : Certificate}
    (hkey : sys.Canonical key) (h : certOk key start cert = true) :
    ∀ s, sys.Reachable start s →
      sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t := by
  unfold certOk at h
  cases hb : sys.bad start with
  | true => simp [hb] at h
  | false =>
    simp only [hb] at h
    obtain ⟨states, hc, hsub⟩ := statesOk_spec (seen := [start]) (done := []) h
      (by intro s hs; cases hs with
        | head => exact ⟨hb, .inl (.head _)⟩
        | tail _ hs => cases hs)
      (by intro s hs; cases hs) (fun _ h => h)
    exact hc.sound hkey hb ⟨start, hsub _ (.head _), rfl⟩

/-! ## Making a certificate -/

section Certify
variable [Hashable K]

/-- The states found so far: how many, the number of each canonical form, and those whose choices
are still to be tried. -/
private structure Making (sys : System) (K : Type) [DecidableEq K] [Hashable K] where
  count  : Nat
  number : Std.HashMap K Nat
  found  : List sys.State

private def targetsOf (key : sys.State → K) (s : sys.State) :
    List sys.Choice → List Target → Making sys K → Except String (List Target × Making sys K)
  | [], targets, m => .ok (targets.reverse, m)
  | ch :: chs, targets, m =>
    match sys.next s ch with
    | .stuck why => .error s!"a run gets stuck: {why}"
    | .state t =>
      if sys.bad t then .error "a run breaks the property"
      else
        let k := key t
        match m.number[k]? with
        | some n => targetsOf key s chs (.old (m.count - 1 - n) :: targets) m
        | none =>
          targetsOf key s chs (.new :: targets)
            ⟨m.count + 1, m.number.insert k m.count, t :: m.found⟩

private def levelOf (key : sys.State → K) :
    List sys.State → Certificate → Making sys K → Except String (Certificate × Making sys K)
  | [], cert, m => .ok (cert, m)
  | s :: ss, cert, m => do
    let (targets, m) ← targetsOf key s (sys.choices s) [] m
    levelOf key ss (targets :: cert) m

private def levelsOf (key : sys.State → K) :
    Nat → List sys.State → Certificate → Making sys K → Except String Certificate
  | _, [], cert, _ => .ok cert.reverse
  | 0, _, _, _ => .error "the search did not finish within its depth"
  | fuel + 1, ss, cert, m => do
    let (cert, m) ← levelOf key ss cert { m with found := [] }
    levelsOf key fuel m.found.reverse cert m

/-- Search from `start`, at most `depth` choices deep, and write the certificate of a pass, or say
why there is none. -/
def certify (key : sys.State → K) (depth : Nat) (start : sys.State) : Except String Certificate :=
  if sys.bad start then .error "the start breaks the property"
  else levelsOf key (depth + 1) [start] [] ⟨1, (∅ : Std.HashMap K Nat).insert (key start) 0, []⟩

end Certify
end Check
