import Fonts.Path
import Raster.Region

/-!
# A contour means the same wherever it begins

A font says a closed contour as a list of points, and does not say why one of them is the first. The path of a contour has a start, and so
its segments are others for another first point. `curves_of_contour_closed` says that what bounds the glyph is the same, and
`inside_of_contour_closed` that the same points are inside.

Only cubic curves limit where a contour can begin: not between the two control points of one curve, which is a fault, and where there are
only such points the first one says which two belong together.

What a point does depends only on what is open before it. So the segments along some points can be put together from those along their
parts, and a closed contour comes back to where it began with the same thing open.
-/

namespace Fonts

open Raster

variable {α : Type}

namespace Drawing

variable (d : Drawing α)

/-- The segments along some points from a place where something is open, and what is open behind them. -/
def along (o : Open α) : List (OutlinePoint α) → Read (List Segment × Open α)
  | [] => .ok ([], o)
  | p :: rest => do
    let (s?, o) ← d.next o p
    let (ss, o) ← along o rest
    return (s?.toList ++ ss, o)

variable {d}

theorem along_cons {o : Open α} {p : OutlinePoint α} {l : List (OutlinePoint α)} {ss : List Segment} {o'' : Open α} :
    d.along o (p :: l) = .ok (ss, o'') ↔
      ∃ s? o' ts, d.next o p = .ok (s?, o') ∧ d.along o' l = .ok (ts, o'') ∧ ss = s?.toList ++ ts := by
  constructor
  · intro h
    simp only [along] at h
    cases hn : d.next o p with
    | error e => rw [hn] at h; cases h
    | ok r =>
      obtain ⟨s?, o'⟩ := r
      rw [hn] at h
      change (do let (ss, o) ← d.along o' l; return (s?.toList ++ ss, o) : Read _) = _ at h
      cases hl : d.along o' l with
      | error e => rw [hl] at h; cases h
      | ok t =>
        obtain ⟨ts, o2⟩ := t
        rw [hl] at h
        cases h
        exact ⟨s?, o', ts, rfl, hl, rfl⟩
  · rintro ⟨s?, o', ts, h1, h2, rfl⟩
    simp only [along, h1]
    change (do let (ss, o) ← d.along o' l; return (s?.toList ++ ss, o) : Read _) = _
    rw [h2]
    rfl

theorem along_append {o o'' : Open α} {l m : List (OutlinePoint α)} {ss : List Segment} :
    d.along o (l ++ m) = .ok (ss, o'') ↔
      ∃ ts us o', d.along o l = .ok (ts, o') ∧ d.along o' m = .ok (us, o'') ∧ ss = ts ++ us := by
  induction l generalizing o ss with
  | nil =>
    constructor
    · intro h; exact ⟨[], ss, o, rfl, h, rfl⟩
    · rintro ⟨ts, us, o', h1, h2, rfl⟩; cases h1; exact h2
  | cons p l ih =>
    rw [List.cons_append, along_cons]
    constructor
    · rintro ⟨s?, o1, ts, h1, h2, rfl⟩
      obtain ⟨vs, us, o', h3, h4, rfl⟩ := ih.mp h2
      exact ⟨s?.toList ++ vs, us, o', along_cons.mpr ⟨s?, o1, vs, h1, h3, rfl⟩, h4, by simp⟩
    · rintro ⟨ts, us, o', h1, h2, rfl⟩
      obtain ⟨s?, o1, vs, h3, h4, rfl⟩ := along_cons.mp h1
      exact ⟨s?, o1, vs ++ us, h3, ih.mpr ⟨vs, us, o', h4, h2, rfl⟩, by simp⟩

theorem segments_eq (start : Raster.Point) (o : Open α) (done : List Segment) (l : List (OutlinePoint α)) :
    d.segments start o done l = do
      let (ss, o) ← d.along o l
      return done.reverse ++ ss ++ (← d.last start o) := by
  induction l generalizing o done with
  | nil =>
    simp only [segments, along]
    cases h : d.last start o with
    | error e => simp [h, bind, Except.bind]
    | ok t => simp [h, bind, Except.bind, pure, Except.pure, List.reverseAux_eq]
  | cons p l ih =>
    simp only [segments, along]
    cases hn : d.next o p with
    | error e => rfl
    | ok r =>
      obtain ⟨s?, o'⟩ := r
      change d.segments start o' (s?.toList ++ done) l = _
      rw [ih]
      cases hl : d.along o' l with
      | error e => simp [hl, bind, Except.bind]
      | ok t =>
        obtain ⟨ts, o2⟩ := t
        cases hz : d.last start o2 with
        | error e => simp [hl, hz, bind, Except.bind, pure, Except.pure]
        | ok z =>
          simp only [hl, hz, bind, Except.bind, pure, Except.pure]
          cases s? <;> simp

end Drawing

/-! ## The pieces of a path -/

/-- A segment with the point where it begins. -/
def pieceOf (p : Point) : Segment → Piece
  | .line q => .line ⟨p, q⟩
  | .quad c q => .curve (.ofQuad p c q)
  | .cubic c₁ c₂ q => .curve ⟨p, c₁, c₂, q⟩

/-- The pieces of some segments, one after the other. -/
def piecesOf : Point → List Segment → List Piece
  | _, [] => []
  | p, s :: rest => pieceOf p s :: piecesOf s.stop rest

/-- Where some segments end. -/
def stopOf : Point → List Segment → Point
  | p, [] => p
  | _, s :: rest => stopOf s.stop rest

theorem piecesFrom_eq (start p : Point) (l : List Segment) :
    piecesFrom start p l = piecesOf p l ++ [.line ⟨stopOf p l, start⟩] := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => cases s <;> simp [piecesFrom, piecesOf, pieceOf, stopOf, Segment.stop, ih]

theorem piecesOf_append (p : Point) (l m : List Segment) : piecesOf p (l ++ m) = piecesOf p l ++ piecesOf (stopOf p l) m := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => simp [piecesOf, stopOf, ih]

theorem stopOf_append (p : Point) (l m : List Segment) : stopOf p (l ++ m) = stopOf (stopOf p l) m := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => simp [stopOf, ih]

/-! ## What bounds a contour -/

/-- A line from a point to itself, which bounds nothing. A path closes every contour with a line, also one that has come back already. -/
def isPoint : Piece → Bool
  | .line e => e.a = e.b
  | .curve _ => false

/-- The pieces that bound what a contour fills, in their order around it. -/
def boundsOf (c : Contour) : List Piece := (piecesFrom c.start c.start c.segments).filter (!isPoint ·)

/-- The same list, begun at another place. -/
def Turned {β : Type} (a b : List β) : Prop := ∃ s t, a = s ++ t ∧ b = t ++ s

theorem Turned.symm {β : Type} {a b : List β} : Turned a b → Turned b a
  | ⟨s, t, h, g⟩ => ⟨t, s, g, h⟩

theorem Turned.trans {β : Type} {a b c : List β} : Turned a b → Turned b c → Turned a c := by
  rintro ⟨s, t, rfl, rfl⟩ ⟨u, v, h, rfl⟩
  rcases List.append_eq_append_iff.mp h with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
  · exact ⟨w, v ++ t, by simp, by simp⟩
  · exact ⟨s ++ u, w, by simp, by simp⟩

theorem Turned.filter {β : Type} {a b : List β} (f : β → Bool) : Turned a b → Turned (a.filter f) (b.filter f)
  | ⟨s, t, h, g⟩ => ⟨s.filter f, t.filter f, by rw [h, List.filter_append], by rw [g, List.filter_append]⟩

namespace Drawing

variable {d : Drawing α}

/-- The pieces of some segments and the line that closes them, but for lines that are points. -/
def closed (start p : Point) (ss : List Segment) : List Piece := (piecesFrom start p ss).filter (!isPoint ·)

/-- A point on the curve draws the segment that would end a contour which began there. -/
theorem next_on {p : OutlinePoint α} (hp : p.kind = .on) {o : Open α} {z : List Segment} (h : d.last (d.at_ p) o = .ok z) :
    ∃ s, d.next o p = .ok (some s, .none) ∧ s.stop = d.at_ p ∧
      ∀ q, closed (d.at_ p) q z = [pieceOf q s].filter (!isPoint ·) := by
  cases o with
  | none =>
    cases h
    exact ⟨.line (d.at_ p), by simp only [next, hp], rfl, fun q => rfl⟩
  | quadratic c =>
    cases h
    exact ⟨.quad (d.at_ c) (d.at_ p), by simp only [next, hp], rfl, fun q => by simp [closed, piecesFrom, pieceOf, isPoint]⟩
  | cubic c => cases h
  | cubics c₁ c₂ =>
    cases h
    exact ⟨.cubic (d.at_ c₁) (d.at_ c₂) (d.at_ p), by simp only [next, hp], rfl, fun q => by simp [closed, piecesFrom, pieceOf, isPoint]⟩

/-! ## Loops -/

/-- Some points as a loop: with something open they are drawn by these segments, and in the end the same is open. -/
def Loop (d : Drawing α) (l : List (OutlinePoint α)) (o : Open α) (ss : List Segment) : Prop := d.along o l = .ok (ss, o)

/-- The pieces of a loop, whose first one begins where the last one ends. -/
def around (ss : List Segment) : List Piece := piecesOf (stopOf ⟨0, 0⟩ ss) ss

theorem stopOf_of_ne_nil {ss : List Segment} (h : ss ≠ []) (p q : Point) : stopOf p ss = stopOf q ss := by
  cases ss with
  | nil => exact absurd rfl h
  | cons s ss => rfl

theorem around_append (ts us : List Segment) : Turned (around (ts ++ us)) (around (us ++ ts)) := by
  by_cases ht : ts = []
  · subst ht; exact ⟨[], around us, by simp, by simp⟩
  by_cases hu : us = []
  · subst hu; exact ⟨around ts, [], by simp, by simp⟩
  refine ⟨piecesOf (stopOf ⟨0, 0⟩ us) ts, piecesOf (stopOf ⟨0, 0⟩ ts) us, ?_, ?_⟩
  · rw [around, piecesOf_append, stopOf_append, stopOf_of_ne_nil hu _ ⟨0, 0⟩, stopOf_of_ne_nil ht _ ⟨0, 0⟩]
  · rw [around, piecesOf_append, stopOf_append, stopOf_of_ne_nil ht _ ⟨0, 0⟩, stopOf_of_ne_nil hu _ ⟨0, 0⟩]

/-- A loop can begin with any of its points. -/
theorem Loop.turn {l m : List (OutlinePoint α)} {o : Open α} {ss : List Segment} (h : Loop d (l ++ m) o ss) :
    ∃ o' ts, Loop d (m ++ l) o' ts ∧ Turned (around ss) (around ts) := by
  obtain ⟨ts, us, o', h1, h2, rfl⟩ := along_append.mp h
  exact ⟨o', us ++ ts, along_append.mpr ⟨us, ts, o, h2, h1, rfl⟩, around_append ts us⟩

/-- What is open behind a point that is no control point of a cubic curve is the same, whatever was open before it. -/
theorem next_same {p : OutlinePoint α} (hp : p.kind ≠ .cubic) {o₁ o₂ o₁' o₂' : Open α} {s₁ s₂ : Option Segment}
    (h₁ : d.next o₁ p = .ok (s₁, o₁')) (h₂ : d.next o₂ p = .ok (s₂, o₂')) : o₁' = o₂' := by
  have key : ∀ {o o' : Open α} {s : Option Segment}, d.next o p = .ok (s, o') →
      o' = match p.kind with | .on => .none | _ => .quadratic p := by
    intro o o' s h
    cases hk : p.kind with
    | cubic => exact absurd hk hp
    | on => cases o <;> simp only [next, hk] at h <;> cases h <;> rfl
    | quadratic => cases o <;> simp only [next, hk] at h <;> cases h <;> rfl
  rw [key h₁, key h₂]

/-- Two ways along the same points come together at the first one that is no control point of a cubic curve. -/
theorem along_same {l : List (OutlinePoint α)} (hl : ∃ p ∈ l, p.kind ≠ .cubic) {o₁ o₂ o₁' o₂' : Open α} {ss₁ ss₂ : List Segment}
    (h₁ : d.along o₁ l = .ok (ss₁, o₁')) (h₂ : d.along o₂ l = .ok (ss₂, o₂')) : o₁' = o₂' := by
  obtain ⟨p, hm, hp⟩ := hl
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, _, x₁, _, k₁, _⟩ := along_append.mp h₁
  obtain ⟨_, _, x₂, _, k₂, _⟩ := along_append.mp h₂
  obtain ⟨_, y₁, _, n₁, r₁, _⟩ := along_cons.mp k₁
  obtain ⟨_, y₂, _, n₂, r₂, _⟩ := along_cons.mp k₂
  rw [next_same hp n₁ n₂] at r₁
  rw [r₁] at r₂
  cases r₂
  rfl

/-- There is only one loop along some points, but for a contour that has only control points of cubic curves. -/
theorem Loop.unique {l : List (OutlinePoint α)} (hl : ∃ p ∈ l, p.kind ≠ .cubic) {o₁ o₂ : Open α} {ss₁ ss₂ : List Segment}
    (h₁ : Loop d l o₁ ss₁) (h₂ : Loop d l o₂ ss₂) : ss₁ = ss₂ := by
  have e := along_same hl h₁ h₂
  subst e
  rw [Loop, h₁] at h₂
  cases h₂
  rfl

/-! ## Contours are loops -/

/-- What `segments` gives is what is drawn along the points, and what ends the contour. -/
theorem of_segments {start : Point} {o : Open α} {l : List (OutlinePoint α)} {ss : List Segment}
    (h : d.segments start o [] l = .ok ss) : ∃ ts o' z, d.along o l = .ok (ts, o') ∧ d.last start o' = .ok z ∧ ss = ts ++ z := by
  rw [segments_eq] at h
  cases ha : d.along o l with
  | error e => rw [ha] at h; cases h
  | ok r =>
    obtain ⟨ts, o'⟩ := r
    rw [ha] at h
    cases hz : d.last start o' with
    | error e => simp [hz, bind, Except.bind] at h
    | ok z =>
      simp [hz, bind, Except.bind, pure, Except.pure] at h
      exact ⟨ts, o', z, rfl, hz, h.symm⟩

/-- A contour that begins at a point on the curve is a loop, whose last point is this one. -/
theorem loop_of_on {p : OutlinePoint α} (hp : p.kind = .on) {l : List (OutlinePoint α)} {ss : List Segment}
    (h : d.segments (d.at_ p) .none [] l = .ok ss) :
    ∃ us, Loop d (l ++ [p]) .none us ∧ closed (d.at_ p) (d.at_ p) ss = (around us).filter (!isPoint ·) := by
  obtain ⟨ts, o, z, ha, hz, rfl⟩ := of_segments h
  obtain ⟨s, hs, hstop, hc⟩ := next_on hp hz
  refine ⟨ts ++ [s], along_append.mpr ⟨ts, [s], o, ha, along_cons.mpr ⟨some s, .none, [], hs, rfl, rfl⟩, rfl⟩, ?_⟩
  have e : stopOf ⟨0, 0⟩ (ts ++ [s]) = d.at_ p := by rw [stopOf_append]; exact hstop
  have hc := hc (stopOf (d.at_ p) ts)
  rw [closed, piecesFrom_eq] at hc ⊢
  rw [around, e, piecesOf_append, piecesOf_append, stopOf_append, List.append_assoc, List.filter_append, hc, List.filter_append]
  rfl

/-- A contour that begins halfway between its last and its first point, which are control points, is a loop with what the last one opens. -/
theorem loop_of_quadratics {first last : OutlinePoint α} (hf : first.kind = .quadratic) (hl : last.kind = .quadratic)
    {l : List (OutlinePoint α)} (hlast : (first :: l).getLast? = some last) {ss : List Segment}
    (h : d.segments (d.between last first) .none [] (first :: l) = .ok ss) :
    ∃ us, Loop d (first :: l) (.quadratic last) us ∧
      Turned (closed (d.between last first) (d.between last first) ss) ((around us).filter (!isPoint ·)) := by
  obtain ⟨ts, o, z, ha, hz, rfl⟩ := of_segments h
  obtain ⟨s?, o1, rs, hn, hr, rfl⟩ := along_cons.mp ha
  simp only [next, hf] at hn
  cases hn
  have ho : o = .quadratic last := by
    obtain ⟨a, ha'⟩ : ∃ a, first :: l = a ++ [last] := by
      rw [List.getLast?_eq_some_iff] at hlast; exact hlast
    rw [ha'] at ha
    obtain ⟨_, _, o2, _, k, _⟩ := along_append.mp ha
    obtain ⟨_, o3, _, n, r, _⟩ := along_cons.mp k
    cases r
    cases o2 <;> simp only [next, hl] at n <;> cases n <;> rfl
  subst ho
  cases hz
  refine ⟨.quad (d.at_ last) (d.between last first) :: rs, ?_, ?_⟩
  · exact along_cons.mpr ⟨some _, .quadratic first, rs, by simp only [next, hf], hr, rfl⟩
  · -- the last piece of the contour is the first one of the loop
    have e : closed (d.between last first) (d.between last first) (rs ++ [.quad (d.at_ last) (d.between last first)]) =
        (around (rs ++ [.quad (d.at_ last) (d.between last first)])).filter (!isPoint ·) := by
      rw [closed, piecesFrom_eq, around, stopOf_append, stopOf_append, List.filter_append]
      simp [stopOf, Segment.stop, isPoint]
    show Turned (closed _ _ (rs ++ _)) _
    rw [e]
    exact Turned.filter _ (around_append rs [.quad (d.at_ last) (d.between last first)])

/-- The same for control points of cubic curves: the contour begins between two pairs of them, and the loop with the second pair open. -/
theorem loop_of_cubics {first last : OutlinePoint α} (hf : first.kind = .cubic) (hl : last.kind = .cubic)
    {l : List (OutlinePoint α)} (hlast : (first :: l).getLast? = some last) {ss : List Segment}
    (h : d.segments (d.between last first) .none [] (first :: l) = .ok ss) :
    ∃ c us, Loop d (first :: l) (.cubics c last) us ∧
      Turned (closed (d.between last first) (d.between last first) ss) ((around us).filter (!isPoint ·)) := by
  obtain ⟨ts, o, z, ha, hz, rfl⟩ := of_segments h
  obtain ⟨s?, o1, rs, hn, hr, rfl⟩ := along_cons.mp ha
  simp only [next, hf] at hn
  cases hn
  have ho : ∃ c, o = .cubics c last := by
    obtain ⟨a, ha'⟩ : ∃ a, first :: l = a ++ [last] := by
      rw [List.getLast?_eq_some_iff] at hlast; exact hlast
    rw [ha'] at ha
    obtain ⟨_, _, o2, _, k, _⟩ := along_append.mp ha
    obtain ⟨_, o3, _, n, r, _⟩ := along_cons.mp k
    cases r
    cases o2 with
    | none => simp only [next, hl] at n; cases n; cases hz
    | quadratic c => simp only [next, hl] at n; cases n
    | cubic c => simp only [next, hl] at n; cases n; exact ⟨c, rfl⟩
    | cubics c₁ c₂ => simp only [next, hl] at n; cases n; cases hz
  obtain ⟨c, rfl⟩ := ho
  cases hz
  refine ⟨c, .cubic (d.at_ c) (d.at_ last) (d.between last first) :: rs, ?_, ?_⟩
  · exact along_cons.mpr ⟨some _, .cubic first, rs, by simp only [next, hf], hr, rfl⟩
  · have e : closed (d.between last first) (d.between last first) (rs ++ [.cubic (d.at_ c) (d.at_ last) (d.between last first)]) =
        (around (rs ++ [.cubic (d.at_ c) (d.at_ last) (d.between last first)])).filter (!isPoint ·) := by
      rw [closed, piecesFrom_eq, around, stopOf_append, stopOf_append, List.filter_append]
      simp [stopOf, Segment.stop, isPoint]
    show Turned (closed _ _ (rs ++ _)) _
    rw [e]
    exact Turned.filter _ (around_append rs [.cubic (d.at_ c) (d.at_ last) (d.between last first)])

/-- Every contour is a loop along its points, and what bounds it is what that draws. -/
theorem loop_of_contour {l : List (OutlinePoint α)} {c : Contour} (h : d.contour l = .ok c) :
    ∃ o us, Loop d l o us ∧ Turned (boundsOf c) ((around us).filter (!isPoint ·)) := by
  cases l with
  | nil => cases h
  | cons first rest =>
    obtain ⟨last, hlast⟩ : ∃ last, (first :: rest).getLast? = some last := ⟨_, List.getLast?_cons⟩
    simp only [contour, hlast] at h
    split at h
    next hon =>
      cases hs : d.segments (d.at_ first) .none [] rest with
      | error e => simp [hs, bind, Except.bind] at h
      | ok ss =>
        simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨us, hu, hc⟩ := loop_of_on hon hs
        obtain ⟨o', ts, ht, hturn⟩ := hu.turn
        have hc : boundsOf { start := d.at_ first, segments := ss } = _ := hc
        exact ⟨o', ts, ht, hc ▸ Turned.filter _ hturn⟩
    next hon =>
      split at h
      next hl =>
        cases hs : d.segments (d.at_ last) .none [] (first :: rest).dropLast with
        | error e => simp [hs, bind, Except.bind] at h
        | ok ss =>
          simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨us, hu, hc⟩ := loop_of_on hl hs
          have e : (first :: rest).dropLast ++ [last] = first :: rest := by
            obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp hlast
            rw [ha, List.dropLast_concat]
          rw [e] at hu
          have hc : boundsOf { start := d.at_ last, segments := ss } = _ := hc
          exact ⟨.none, us, hu, hc ▸ ⟨_, [], (List.append_nil _).symm, rfl⟩⟩
      next hl =>
        split at h
        next hk =>
          cases hs : d.segments (d.between last first) .none [] (first :: rest) with
          | error e => simp [hs, bind, Except.bind] at h
          | ok ss =>
            simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h
            cases hf : first.kind with
            | on => exact absurd hf hon
            | quadratic =>
              obtain ⟨us, hu, hc⟩ := loop_of_quadratics hf (hk.trans hf) hlast hs
              exact ⟨_, us, hu, hc⟩
            | cubic =>
              obtain ⟨c, us, hu, hc⟩ := loop_of_cubics hf (hk.trans hf) hlast hs
              exact ⟨_, us, hu, hc⟩
        next => cases h

/-! ## Contours without cubic curves -/

/-- What is open in a contour that has no control points of cubic curves. -/
def Open.isPlain : Open α → Prop
  | .none | .quadratic _ => True
  | _ => False

theorem next_plain {o : Open α} (ho : Open.isPlain o) {p : OutlinePoint α} (hp : p.kind ≠ .cubic) :
    ∃ s? o', d.next o p = .ok (s?, o') ∧ Open.isPlain o' := by
  cases o <;> simp only [Open.isPlain] at ho <;> cases hk : p.kind <;> simp only [next, hk] <;>
    first | exact absurd hk hp | exact ⟨_, _, rfl, trivial⟩

theorem along_plain {l : List (OutlinePoint α)} (h : ∀ p ∈ l, p.kind ≠ .cubic) {o : Open α} (ho : Open.isPlain o) :
    ∃ ss o', d.along o l = .ok (ss, o') ∧ Open.isPlain o' := by
  induction l generalizing o with
  | nil => exact ⟨[], o, rfl, ho⟩
  | cons p l ih =>
    obtain ⟨s?, o1, h1, h2⟩ := next_plain (d := d) ho (h p (by simp))
    obtain ⟨ts, o2, h3, h4⟩ := ih (fun q hq => h q (by simp [hq])) h2
    exact ⟨_, o2, along_cons.mpr ⟨s?, o1, ts, h1, h3, rfl⟩, h4⟩

theorem segments_plain (start : Point) {l : List (OutlinePoint α)} (h : ∀ p ∈ l, p.kind ≠ .cubic) :
    ∃ ss, d.segments start .none [] l = .ok ss := by
  obtain ⟨ts, o, h1, h2⟩ := along_plain (d := d) h (o := .none) trivial
  rw [segments_eq, h1]
  cases o <;> simp only [Open.isPlain] at h2 <;> exact ⟨_, rfl⟩

end Drawing

/-- What a function that draws contours has to give: a contour of `glyf`, which has no cubic curves, can be read whichever of its points is
written first. -/
def ReadsQuadratics (contour : List (OutlinePoint α) → Read Contour) : Prop :=
  ∀ l, l ≠ [] → (∀ p ∈ l, p.kind ≠ .cubic) → ∃ c, contour l = .ok c

/-- spec 064 FR2: no start of a contour without cubic curves is a fault. -/
theorem contour_of_quadratics (d : Drawing α) : ReadsQuadratics d.contour := by
  intro l hl h
  cases l with
  | nil => exact absurd rfl hl
  | cons first rest =>
    obtain ⟨last, hlast⟩ : ∃ last, (first :: rest).getLast? = some last := ⟨_, List.getLast?_cons⟩
    have hf := h first (by simp)
    have hz := h last (List.mem_of_getLast? hlast)
    simp only [Drawing.contour, hlast]
    split
    · obtain ⟨ss, e⟩ := Drawing.segments_plain (d := d) (d.at_ first) (l := rest) (fun p hp => h p (by simp [hp]))
      exact ⟨_, by rw [e]; rfl⟩
    · split
      · obtain ⟨ss, e⟩ := Drawing.segments_plain (d := d) (d.at_ last) (l := (first :: rest).dropLast)
          (fun p hp => h p (List.dropLast_subset _ hp))
        exact ⟨_, by rw [e]; rfl⟩
      · rename_i h1 h2
        have : last.kind = first.kind := by
          cases a : first.kind <;> cases b : last.kind <;> simp_all
        rw [ite_eq_left this]
        obtain ⟨ss, e⟩ := Drawing.segments_plain (d := d) (d.between last first) h
        exact ⟨_, by rw [e]; rfl⟩

/-- What a function that draws contours has to keep: whichever point a font writes first, what bounds the contour is the same, if both can be
read. A contour that has only control points of cubic curves is another one with another first point, so nothing is said of it. -/
def AnyStart (contour : List (OutlinePoint α) → Read Contour) : Prop :=
  ∀ l m c c', contour (l ++ m) = .ok c → contour (m ++ l) = .ok c' → (∃ p ∈ l ++ m, p.kind ≠ .cubic) →
    Turned (boundsOf c) (boundsOf c')

/-- spec 064 FR2: a contour means the same wherever the font begins it. -/
theorem curves_of_contour_closed (d : Drawing α) : AnyStart d.contour := by
  intro l m c c' h h' hk
  obtain ⟨o, us, hu, hc⟩ := Drawing.loop_of_contour h
  obtain ⟨o', us', hu', hc'⟩ := Drawing.loop_of_contour h'
  obtain ⟨o2, ts, ht, hturn⟩ := hu.turn
  have hk' : ∃ p ∈ m ++ l, p.kind ≠ .cubic := by
    obtain ⟨p, hp, hq⟩ := hk
    exact ⟨p, by simpa [or_comm] using hp, hq⟩
  rw [Drawing.Loop.unique hk' hu' ht] at hc'
  exact hc.trans ((Turned.filter _ hturn).trans hc'.symm)

/-! ## What it fills -/

theorem flattenAll_isPoint (n : Nat) (ps : List Piece) (q : Point) :
    winding (sidesOf (flattenAll n (ps.filter (!isPoint ·)))) q.x q.y = winding (sidesOf (flattenAll n ps)) q.x q.y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e : ∀ ps, flattenAll n (p :: ps) = p.flatten n ++ flattenAll n ps := fun _ => rfl
    rw [List.filter_cons]
    split
    · rw [e, e, sidesOf_append, sidesOf_append, winding_append, winding_append, ih]
    next hp =>
      rw [e, sidesOf_append, winding_append, ih]
      cases p with
      | curve c => simp [isPoint] at hp
      | line s =>
        obtain ⟨a, b⟩ := s
        have hp : a = b := by simpa [isPoint] using hp
        subst hp
        have : sidesOf ((Piece.line ⟨a, a⟩).flatten n) = [] := by simp [Piece.flatten, sidesOf, Edge.side?]
        rw [this]
        simp [winding]

theorem winding_turned {n : Nat} {ps qs : List Piece} (h : Turned ps qs) (q : Point) :
    winding (sidesOf (flattenAll n ps)) q.x q.y = winding (sidesOf (flattenAll n qs)) q.x q.y := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  have e : ∀ a b, flattenAll n (a ++ b) = flattenAll n a ++ flattenAll n b := fun a b => by simp [flattenAll]
  rw [e, e, sidesOf_append, sidesOf_append, winding_append, winding_append, Int.add_comm]

theorem flattenAll_append (n : Nat) (a b : List Piece) : flattenAll n (a ++ b) = flattenAll n a ++ flattenAll n b := by
  simp [flattenAll]

/-- spec 064 FR2: what a glyph fills is the same wherever the font begins one of its contours, whatever others it has. -/
theorem inside_of_path_with_contour (d : Drawing α) {l m : List (OutlinePoint α)} {c c' : Contour} (h : d.contour (l ++ m) = .ok c)
    (h' : d.contour (m ++ l) = .ok c') (hk : ∃ p ∈ l ++ m, p.kind ≠ .cubic) (before after : Path) (rule : FillRule) (q : Point) :
    Path.Inside rule (before ++ c :: after) q ↔ Path.Inside rule (before ++ c' :: after) q := by
  have key : ∀ n, inside rule (Path.flatten n (before ++ c :: after)) q = inside rule (Path.flatten n (before ++ c' :: after)) q := by
    intro n
    have ht := winding_turned (n := n) (curves_of_contour_closed d l m c c' h h' hk) q
    rw [boundsOf, boundsOf, flattenAll_isPoint, flattenAll_isPoint] at ht
    simp only [inside, Path.flatten, Path.pieces, List.flatMap_append, List.flatMap_cons, flattenAll_append, sidesOf_append, winding_append, ht]
  simp only [Path.Inside, key]

/-- spec 064 FR2: and so for a contour alone. -/
theorem inside_of_contour_closed (d : Drawing α) {l m : List (OutlinePoint α)} {c c' : Contour} (h : d.contour (l ++ m) = .ok c)
    (h' : d.contour (m ++ l) = .ok c') (hk : ∃ p ∈ l ++ m, p.kind ≠ .cubic) (rule : FillRule) (q : Point) :
    Path.Inside rule [c] q ↔ Path.Inside rule [c'] q :=
  inside_of_path_with_contour d h h' hk [] [] rule q

end Fonts
