import Raster.Skia.Stroker
import Raster.Coverage

/-!
# The stroke of a line segment

`spec 065 FR9`: the exact outline geometry produced by `Raster.Skia.Path.stroke` for a single line segment
(`Path.ofSteps [.move p₀, .line p₁]`) across all three cap styles (`butt`, `square`, `round`), the zero-width
and zero-length/tiny-segment edge cases, the perpendicular offset structure of `Stroker.normal`, and the exact
`Raster.inside` and `Raster.coverage` rectangle characterizations for horizontal and vertical butt-cap and
square-cap outlines under both fill rules (`nonzero` and `evenodd`).
-/

namespace Raster.Skia

/-! ## Exact outline verbs for a single line segment -/

/-- The exact sequence of verbs emitted by `Raster.Skia.Path.stroke` for a single line segment `p₀ → p₁`
with half-width offset normal `n` and cap style `cap`. -/
def lineStrokeVerbs (p₀ p₁ n : FPoint) (cap : Cap) : List Verb :=
  let along : FPoint := ⟨-n.y, n.x⟩
  let negN : FPoint := ⟨-n.x, -n.y⟩
  let back : FPoint := ⟨-negN.y, negN.x⟩
  match cap with
  | .butt =>
    [.move (p₀ + n), .line (p₁ + n), .line (p₁ - n), .line (p₀ - n), .line (p₀ + n), .close]
  | .square =>
    [.move (p₀ + n), .line (p₁ + n + along), .line (p₁ - n + along),
      .line (p₀ + negN + back), .line (p₀ - negN + back), .close]
  | .round =>
    let tip₁ := p₁ + along
    let tip₀ := p₀ + back
    [.move (p₀ + n), .line (p₁ + n),
      .conic (tip₁ + n) tip₁ 0.707106781, .conic (tip₁ - n) (p₁ - n) 0.707106781,
      .line (p₀ - n),
      .conic (tip₀ + negN) tip₀ 0.707106781, .conic (tip₀ - negN) (p₀ + n) 0.707106781,
      .close]

/-- The exact number of verbs in `lineStrokeVerbs p₀ p₁ n cap`: 6 for `butt`/`square`, 8 for `round`. -/
theorem lineStrokeVerbs_length (p₀ p₁ n : FPoint) (cap : Cap) :
    (lineStrokeVerbs p₀ p₁ n cap).length = match cap with | .round => 8 | _ => 6 := by
  cases cap <;> rfl

/-! ## Structural properties of `Stroker.normal` -/

/-- When `Stroker.normal` succeeds, it returns a nonzero unit normal perpendicular to the scaled
direction vector, and the offset normal is that unit normal scaled by `s.radius`. -/
theorem normal_spec (s : Stroker) (v unit n : FPoint) (h : s.normal v = some (unit, n)) :
    let w := v.withLength 1
    w.isZero = false ∧ unit = ⟨w.y, -w.x⟩ ∧ n = unit * s.radius := by
  unfold Stroker.normal at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hz
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨Bool.eq_false_iff.2 hz, h.1.symm, by rw [← h.1]; exact h.2.symm⟩

/-! ## Exact step-by-step evaluation of `Path.stroke` on a single line -/

private theorem ofSteps_line (p₀ p₁ : FPoint) :
    Path.ofSteps [.move p₀, .line p₁] = { verbs := [.move p₀, .line p₁], rule := .nonzero, convexity := none } := by
  rfl

private theorem line_rectangle?_none (p₀ p₁ : FPoint) :
    (Path.ofSteps [.move p₀, .line p₁]).rectangle? = none := by
  simp [ofSteps_line, Path.rectangle?]

private theorem line_legs (p₀ p₁ : FPoint) :
    (Path.ofSteps [.move p₀, .line p₁]).legs = [.move p₀, .along (.line p₀ p₁)] := by
  simp [ofSteps_line, Path.legs, Path.legs.go]

private theorem line_bounds_some (p₀ p₁ : FPoint) (h₀ : p₀.isFinite = true) (h₁ : p₁.isFinite = true) :
    (Path.ofSteps [.move p₀, .line p₁]).bounds.isSome = true := by
  simp [ofSteps_line, Path.bounds, Path.points, Verb.points, h₀, h₁]

private theorem conic_weight_valid :
    ¬ ((0.707106781 : Float32) ≤ 0) ∧ ¬ ((0.707106781 : Float32) == 1) ∧
      (0.707106781 : Float32).isFinite = true := by
  decide +kernel

private theorem end_finish_verbs (p₀ p₁ n : FPoint) (cap : Cap) :
    let outer : PathBuilder := { verbs := #[.move (p₀ + n), .line (p₁ + n)], last := p₁ + n, start := p₀ + n }
    let inner : PathBuilder := { verbs := #[.move (p₀ - n), .line (p₁ - n)], last := p₁ - n, start := p₀ - n }
    let outer := (Stroker.end_ cap outer p₁ n inner.last true).backwards inner
    ((Stroker.end_ cap outer p₀ ⟨-n.x, -n.y⟩ (p₀ + n) true).close).verbs.toList = lineStrokeVerbs p₀ p₁ n cap := by
  have ⟨hw0, hw1, hwf⟩ := conic_weight_valid
  cases cap
  · simp [Stroker.end_, PathBuilder.backwards, PathBuilder.backwards.go,
      PathBuilder.lineTo, PathBuilder.ensureMove, PathBuilder.close,
      Verb.points, lineStrokeVerbs]
  · simp [Stroker.end_, PathBuilder.backwards, PathBuilder.backwards.go,
      PathBuilder.lineTo, PathBuilder.conicTo, PathBuilder.ensureMove, PathBuilder.close,
      Verb.points, lineStrokeVerbs, hw0, hw1, hwf]
  · simp [Stroker.end_, PathBuilder.backwards, PathBuilder.backwards.go,
      PathBuilder.lineTo, PathBuilder.setLast, PathBuilder.ensureMove, PathBuilder.close,
      Verb.points, lineStrokeVerbs]

private theorem lineTo_emit (s : Stroker) (p unit n : FPoint)
    (hseg : s.segments = some 0)
    (hnoSkip : ¬ ((((s.here.x - p.x).abs ≤ 0.000244140625 * s.error &&
        (s.here.y - p.y).abs ≤ 0.000244140625 * s.error) &&
        (s.pen.cap == .butt || s.hasJoined || false)) = true))
    (hturn : s.normal ⟨(p.x - s.here.x) * s.scale, (p.y - s.here.y) * s.scale⟩ = some (unit, n) ∨
      (s.normal ⟨(p.x - s.here.x) * s.scale, (p.y - s.here.y) * s.scale⟩ = none ∧ s.pen.cap ≠ .butt ∧
        unit = ⟨1, 0⟩ ∧ n = ⟨s.radius, 0⟩)) :
    s.lineTo s.pen.join p (fun _ => false) =
      { s with
        outer := (s.outer.moveTo (s.here + n)).lineTo (p + n)
        inner := (s.inner.moveTo (s.here - n)).lineTo (p - n)
        firstNormal := n, firstUnit := unit, firstOuter := s.here + n
        lastNormal := n, lastUnit := unit, here := p
        segments := some 1, isLine := true, hasJoined := true } := by
  unfold Stroker.lineTo
  dsimp only
  have hnoSkip' :
      (((s.here.x - p.x).abs ≤ 0.000244140625 * s.error &&
        (s.here.y - p.y).abs ≤ 0.000244140625 * s.error) &&
        (s.pen.cap == .butt || s.hasJoined || false)) = false := Bool.eq_false_iff.2 hnoSkip
  rw [hnoSkip']
  simp only [Bool.false_eq_true, ↓reduceIte, Stroker.turnTo, hseg, BEq.rfl]
  rcases hturn with hn | ⟨hn, hcap, rfl, rfl⟩
  · rw [hn]
    simp [Stroker.change, Stroker.arrive, hseg]
  · rw [hn]
    cases hc : s.pen.cap with
    | butt => exact absurd hc hcap
    | round => simp [Stroker.change, Stroker.arrive, hseg]
    | square => simp [Stroker.change, Stroker.arrive, hseg]

private theorem stroke_line_of_turnTo (p₀ p₁ unit n : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hfill : pen.isFilled = false)
    (hrad : ¬ (pen.width / 2 ≤ 0))
    (hf₀ : p₀.isFinite = true)
    (hf₁ : p₁.isFinite = true)
    (hsteps : (match pen.cap with | .round => 8 | _ => 6) ≤ setup.mostSteps)
    (hnoSkip : ¬ (((p₀.x - p₁.x).abs ≤ 0.000244140625 * (1 / (scale * 4)) &&
        (p₀.y - p₁.y).abs ≤ 0.000244140625 * (1 / (scale * 4))) && pen.cap == .butt))
    (hturn : let s0 : Stroker := { pen, radius := pen.width / 2, scale, setup, ignoresCenter := false }
      s0.normal ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ = some (unit, n) ∨
      (s0.normal ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ = none ∧ pen.cap ≠ .butt ∧
        unit = ⟨1, 0⟩ ∧ n = ⟨pen.width / 2, 0⟩))
    (hfin : ((lineStrokeVerbs p₀ p₁ n pen.cap).flatMap Verb.points).all FPoint.isFinite = true) :
    (Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup =
      .ok { verbs := lineStrokeVerbs p₀ p₁ n pen.cap, rule := .nonzero, convexity := none } := by
  have hb : (Path.ofSteps [.move p₀, .line p₁]).bounds.isNone = false := by
    have := line_bounds_some p₀ p₁ hf₀ hf₁
    cases h : (Path.ofSteps [.move p₀, .line p₁]).bounds <;> simp_all
  have hrect := line_rectangle?_none p₀ p₁
  have hlegs := line_legs p₀ p₁
  let s0 : Stroker := { pen, radius := pen.width / 2, scale, setup, ignoresCenter := false }
  let s1 : Stroker := s0.moveTo p₀
  have hnoSkip1 : ¬ ((((s1.here.x - p₁.x).abs ≤ 0.000244140625 * s1.error &&
      (s1.here.y - p₁.y).abs ≤ 0.000244140625 * s1.error) &&
      (s1.pen.cap == .butt || s1.hasJoined || false)) = true) := by
    simpa [s1, s0, Stroker.moveTo, Stroker.error] using hnoSkip
  have hturn1 : s1.normal ⟨(p₁.x - s1.here.x) * s1.scale, (p₁.y - s1.here.y) * s1.scale⟩ = some (unit, n) ∨
      (s1.normal ⟨(p₁.x - s1.here.x) * s1.scale, (p₁.y - s1.here.y) * s1.scale⟩ = none ∧ s1.pen.cap ≠ .butt ∧
        unit = ⟨1, 0⟩ ∧ n = ⟨s1.radius, 0⟩) := by
    simpa [s1, s0, Stroker.moveTo, Stroker.normal] using hturn
  have hline := lineTo_emit s1 p₁ unit n (by rfl) hnoSkip1 hturn1
  unfold Path.stroke
  simp only [hb, hrad, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hrect, hfill, Bool.false_and, hlegs]
  have hdecF : (decide False = true) = False := by decide
  simp only [hdecF, ↓reduceIte]
  have hmost0 : ¬ (setup.mostSteps < 0) := Nat.not_lt_zero _
  have hgo : Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)] = (s1.lineTo s1.pen.join p₁ (fun _ => false), true) := by
    simp only [Path.stroke.go, Path.stroke.step, Path.stroke.goesOn]
    simp only [s0, s1, Stroker.moveTo, Array.size_empty, Nat.add_zero, hmost0, ↓reduceIte]
  change (if setup.mostSteps < ((Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).1.finish false
      (Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).2).outer.verbs.size
    then Except.error Gap.tooLongAnOutline
    else Except.ok (if ((Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).1.finish false
      (Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).2).outer.points.all FPoint.isFinite
      then ((Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).1.finish false
        (Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).2).outer.path
      else { verbs := [] })) = _
  rw [hgo, hline]
  have houter_eq :
      let b0 := (({} : PathBuilder).moveTo (p₀ + n)).lineTo (p₁ + n)
      let i0 := (({} : PathBuilder).moveTo (p₀ - n)).lineTo (p₁ - n)
      let b1 := (Stroker.end_ pen.cap b0 p₁ n i0.last true).backwards i0
      ((Stroker.end_ pen.cap b1 p₀ ⟨-n.x, -n.y⟩ (p₀ + n) true).close).verbs.toList =
        lineStrokeVerbs p₀ p₁ n pen.cap := by
    simpa [PathBuilder.moveTo, PathBuilder.lineTo, PathBuilder.ensureMove] using end_finish_verbs p₀ p₁ n pen.cap
  have hinner_nonempty : ((({} : PathBuilder).moveTo (p₀ - n)).lineTo (p₁ - n)).verbs.isEmpty = false := by
    simp [PathBuilder.moveTo, PathBuilder.lineTo, PathBuilder.ensureMove]
  have hfin_eq :
      ({ s1 with
        outer := (s1.outer.moveTo (s1.here + n)).lineTo (p₁ + n)
        inner := (s1.inner.moveTo (s1.here - n)).lineTo (p₁ - n)
        firstNormal := n, firstUnit := unit, firstOuter := s1.here + n
        lastNormal := n, lastUnit := unit, here := p₁
        segments := some 1, isLine := true, hasJoined := true }.finish false true).outer.verbs.toList =
        lineStrokeVerbs p₀ p₁ n pen.cap := by
    simp only [Stroker.finish, Stroker.change, s1, s0, Stroker.moveTo, hinner_nonempty, Bool.false_eq_true,
      ↓reduceIte, PathBuilder.append, Array.isEmpty_empty]
    exact houter_eq
  dsimp only
  have hsz :
      ({ s1 with
        outer := (s1.outer.moveTo (s1.here + n)).lineTo (p₁ + n)
        inner := (s1.inner.moveTo (s1.here - n)).lineTo (p₁ - n)
        firstNormal := n, firstUnit := unit, firstOuter := s1.here + n
        lastNormal := n, lastUnit := unit, here := p₁
        segments := some 1, isLine := true, hasJoined := true }.finish false true).outer.verbs.size =
        (match pen.cap with | .round => 8 | _ => 6) := by
    rw [← Array.length_toList, hfin_eq, lineStrokeVerbs_length]
  rw [hsz]
  have hnotlt : ¬ (setup.mostSteps < match pen.cap with | .round => 8 | _ => 6) := by omega
  rw [ite_eq_right hnotlt]
  have hconvex :
      ({ s1 with
        outer := (s1.outer.moveTo (s1.here + n)).lineTo (p₁ + n)
        inner := (s1.inner.moveTo (s1.here - n)).lineTo (p₁ - n)
        firstNormal := n, firstUnit := unit, firstOuter := s1.here + n
        lastNormal := n, lastUnit := unit, here := p₁
        segments := some 1, isLine := true, hasJoined := true }.finish false true).outer.convexity = none := by
    have ⟨hw0, hw1, hwf⟩ := conic_weight_valid
    simp only [Stroker.finish, Stroker.change, s1, s0, Stroker.moveTo, hinner_nonempty, Bool.false_eq_true,
      ↓reduceIte, PathBuilder.append, Array.isEmpty_empty]
    cases pen.cap <;> simp [Stroker.end_, PathBuilder.backwards, PathBuilder.backwards.go,
      PathBuilder.moveTo, PathBuilder.lineTo, PathBuilder.conicTo, PathBuilder.setLast,
      PathBuilder.ensureMove, PathBuilder.close, Verb.points, hw0, hw1, hwf]
  simp only [PathBuilder.points, PathBuilder.path, hfin_eq, hfin, hconvex, ↓reduceIte]

/-! ## Individual cap and edge-case theorems -/

/-- `spec 065 FR9:` stroking a single non-tiny line segment with a `butt` cap yields the exact 6-verb
closed rectangle whose sides are offset by `±n` perpendicular to the segment direction. -/
theorem stroke_line_butt (p₀ p₁ unit n : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hcap : pen.cap = .butt)
    (hfill : pen.isFilled = false)
    (hrad : ¬ (pen.width / 2 ≤ 0))
    (hf₀ : p₀.isFinite = true)
    (hf₁ : p₁.isFinite = true)
    (hsteps : 6 ≤ setup.mostSteps)
    (hnotTiny : ¬ (((p₀.x - p₁.x).abs ≤ 0.000244140625 * (1 / (scale * 4)) &&
        (p₀.y - p₁.y).abs ≤ 0.000244140625 * (1 / (scale * 4))) = true))
    (hnormal : ({ pen, radius := pen.width / 2, scale, setup, ignoresCenter := false } : Stroker).normal
        ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ = some (unit, n))
    (hfin : [p₀ + n, p₁ + n, p₁ - n, p₀ - n, p₀ + n].all FPoint.isFinite = true) :
    (Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup =
      .ok { verbs := [.move (p₀ + n), .line (p₁ + n), .line (p₁ - n), .line (p₀ - n), .line (p₀ + n), .close],
            rule := .nonzero, convexity := none } := by
  simpa [hcap, lineStrokeVerbs] using stroke_line_of_turnTo p₀ p₁ unit n pen scale setup hfill hrad hf₀ hf₁
    (by simpa [hcap] using hsteps)
    (fun h => hnotTiny (Bool.and_eq_true _ _ |>.mp h).1)
    (Or.inl hnormal)
    (by simpa [hcap, lineStrokeVerbs, Verb.points] using hfin)

/-- `spec 065 FR9:` stroking a single line segment with a `square` cap yields the exact 6-verb closed
rectangle extended by `radius` at both ends along the tangent direction. -/
theorem stroke_line_square (p₀ p₁ unit n : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hcap : pen.cap = .square)
    (hfill : pen.isFilled = false)
    (hrad : ¬ (pen.width / 2 ≤ 0))
    (hf₀ : p₀.isFinite = true)
    (hf₁ : p₁.isFinite = true)
    (hsteps : 6 ≤ setup.mostSteps)
    (hnormal : ({ pen, radius := pen.width / 2, scale, setup, ignoresCenter := false } : Stroker).normal
        ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ = some (unit, n))
    (hfin : ((lineStrokeVerbs p₀ p₁ n .square).flatMap Verb.points).all FPoint.isFinite = true) :
    (Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup =
      .ok { verbs := lineStrokeVerbs p₀ p₁ n .square, rule := .nonzero, convexity := none } := by
  simpa [hcap] using stroke_line_of_turnTo p₀ p₁ unit n pen scale setup hfill hrad hf₀ hf₁
    (by simpa [hcap] using hsteps)
    (by simp [hcap])
    (Or.inl hnormal)
    (by simpa [hcap] using hfin)

/-- `spec 065 FR9:` stroking a single line segment with a `round` cap yields the exact 8-verb closed
stadium outline: two straight offset edges joined by two semicircular ends, each made of two
quarter-circle conics of weight `0.707106781`. -/
theorem stroke_line_round (p₀ p₁ unit n : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hcap : pen.cap = .round)
    (hfill : pen.isFilled = false)
    (hrad : ¬ (pen.width / 2 ≤ 0))
    (hf₀ : p₀.isFinite = true)
    (hf₁ : p₁.isFinite = true)
    (hsteps : 8 ≤ setup.mostSteps)
    (hnormal : ({ pen, radius := pen.width / 2, scale, setup, ignoresCenter := false } : Stroker).normal
        ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ = some (unit, n))
    (hfin : ((lineStrokeVerbs p₀ p₁ n .round).flatMap Verb.points).all FPoint.isFinite = true) :
    (Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup =
      .ok { verbs := lineStrokeVerbs p₀ p₁ n .round, rule := .nonzero, convexity := none } := by
  simpa [hcap] using stroke_line_of_turnTo p₀ p₁ unit n pen scale setup hfill hrad hf₀ hf₁
    (by simpa [hcap] using hsteps)
    (by simp [hcap])
    (Or.inl hnormal)
    (by simpa [hcap] using hfin)

/-- `spec 065 FR9:` any path stroked with non-positive half-width (`pen.width / 2 ≤ 0`) produces an empty outline. -/
theorem stroke_line_nonpos_width (p₀ p₁ : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hrad : pen.width / 2 ≤ 0) :
    (Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup = .ok { verbs := [] } := by
  unfold Path.stroke
  simp [hrad, PathBuilder.points, PathBuilder.path]

/-- `spec 065 FR9:` a tiny (including zero-length) line segment with a `butt` cap produces an empty outline. -/
theorem stroke_line_tiny_butt (p₀ p₁ : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hcap : pen.cap = .butt)
    (hfill : pen.isFilled = false)
    (hrad : ¬ (pen.width / 2 ≤ 0))
    (hf₀ : p₀.isFinite = true)
    (hf₁ : p₁.isFinite = true)
    (htiny : ((p₀.x - p₁.x).abs ≤ 0.000244140625 * (1 / (scale * 4)) &&
        (p₀.y - p₁.y).abs ≤ 0.000244140625 * (1 / (scale * 4))) = true) :
    (Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup = .ok { verbs := [] } := by
  have hb : (Path.ofSteps [.move p₀, .line p₁]).bounds.isNone = false := by
    have := line_bounds_some p₀ p₁ hf₀ hf₁
    cases h : (Path.ofSteps [.move p₀, .line p₁]).bounds <;> simp_all
  have hrect := line_rectangle?_none p₀ p₁
  have hlegs := line_legs p₀ p₁
  have hdecF : (decide False = true) = False := by decide
  unfold Path.stroke
  simp only [hb, hrad, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hrect, hfill, Bool.false_and, hlegs, hdecF]
  let s0 : Stroker := { pen, radius := pen.width / 2, scale, setup, ignoresCenter := false }
  let s1 : Stroker := s0.moveTo p₀
  have hmost0 : ¬ (setup.mostSteps < 0) := Nat.not_lt_zero _
  have hgo : Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)] = (s1.lineTo s1.pen.join p₁ (fun _ => false), true) := by
    simp only [Path.stroke.go, Path.stroke.step, Path.stroke.goesOn]
    simp only [s0, s1, Stroker.moveTo, Array.size_empty, Nat.add_zero, hmost0, ↓reduceIte]
  have hline : s1.lineTo s1.pen.join p₁ (fun _ => false) = s1 := by
    unfold Stroker.lineTo
    dsimp only
    have hcond :
        (((s1.here.x - p₁.x).abs ≤ 0.000244140625 * s1.error &&
          (s1.here.y - p₁.y).abs ≤ 0.000244140625 * s1.error) &&
          (s1.pen.cap == .butt || s1.hasJoined || false)) = true := by
      simpa [s1, s0, Stroker.moveTo, Stroker.error, hcap] using htiny
    rw [hcond]
    simp
  change (if setup.mostSteps < ((Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).1.finish false
      (Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).2).outer.verbs.size
    then Except.error Gap.tooLongAnOutline
    else Except.ok (if ((Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).1.finish false
      (Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).2).outer.points.all FPoint.isFinite
      then ((Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).1.finish false
        (Path.stroke.go s0 false [.move p₀, .along (.line p₀ p₁)]).2).outer.path
      else { verbs := [] })) = _
  rw [hgo, hline]
  have hfin_empty : (s1.finish false true).outer = {} := by
    simp [Stroker.finish, s1, s0, Stroker.moveTo]
  rw [hfin_empty]
  simp [hmost0, PathBuilder.points, PathBuilder.path]

/-- `spec 065 FR9:` a zero-length line segment with a `square` or `round` cap (where the direction vector
has no normal) produces a centered square or circle of radius `pen.width / 2` using the fallback normal
`⟨pen.width / 2, 0⟩`. -/
theorem stroke_line_zero_length_cap (p₀ : FPoint) (pen : Pen) (scale : Float32) (setup : Setup)
    (hcap : pen.cap ≠ .butt)
    (hfill : pen.isFilled = false)
    (hrad : ¬ (pen.width / 2 ≤ 0))
    (hf₀ : p₀.isFinite = true)
    (hsteps : (match pen.cap with | .round => 8 | _ => 6) ≤ setup.mostSteps)
    (hzero : ({ pen, radius := pen.width / 2, scale, setup, ignoresCenter := false } : Stroker).normal
        ⟨(p₀.x - p₀.x) * scale, (p₀.y - p₀.y) * scale⟩ = none)
    (hfin : ((lineStrokeVerbs p₀ p₀ ⟨pen.width / 2, 0⟩ pen.cap).flatMap Verb.points).all FPoint.isFinite = true) :
    (Path.ofSteps [.move p₀, .line p₀]).stroke pen scale setup =
      .ok { verbs := lineStrokeVerbs p₀ p₀ ⟨pen.width / 2, 0⟩ pen.cap, rule := .nonzero, convexity := none } :=
  stroke_line_of_turnTo p₀ p₀ ⟨1, 0⟩ ⟨pen.width / 2, 0⟩ pen scale setup hfill hrad hf₀ hf₀ hsteps
    (by
      have : (pen.cap == .butt) = false := by
        cases hc : pen.cap with
        | butt => exact absurd hc hcap
        | round => rfl
        | square => rfl
      simp [this])
    (Or.inr ⟨hzero, hcap, rfl, rfl⟩)
    hfin

/-! ## Exact `Raster.inside` and `Raster.coverage` rectangle characterization -/

/-- The straight edges of a closed rectangle `[x₀, x₁] × [y₀, y₁]` traversed clockwise from `(x₀, y₀)`:
this matches the exact non-degenerate edge sequence of a horizontal line segment stroked with a `butt` cap
(`y₀ = y - r`, `y₁ = y + r`). -/
def rectEdges (x₀ x₁ y₀ y₁ : Rat) : List Edge :=
  [⟨⟨x₀, y₀⟩, ⟨x₁, y₀⟩⟩, ⟨⟨x₁, y₀⟩, ⟨x₁, y₁⟩⟩, ⟨⟨x₁, y₁⟩, ⟨x₀, y₁⟩⟩, ⟨⟨x₀, y₁⟩, ⟨x₀, y₀⟩⟩]

private theorem sidesOf_rectEdges {x₀ x₁ y₀ y₁ : Rat} (hy : y₀ < y₁) :
    sidesOf (rectEdges x₀ x₁ y₀ y₁) =
      [{ top := y₀, bottom := y₁, base := x₁, slope := 0, dir := 1 },
       { top := y₀, bottom := y₁, base := x₀, slope := 0, dir := -1 }] := by
  unfold sidesOf rectEdges
  simp only [List.filterMap_cons, List.filterMap_nil, Edge.side?, Side.between]
  have h1 : ¬ (y₀ < y₀) := by grind
  have h2 : ¬ (y₁ < y₁) := by grind
  have h3 : ¬ (y₁ < y₀) := by grind
  simp only [h1, h2, h3, hy, ↓reduceIte, Rat.sub_self]
  grind

/-- Exact winding number of any point relative to the rectangle `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem rectEdges_winding {x₀ x₁ y₀ y₁ : Rat} (hx : x₀ < x₁) (hy : y₀ < y₁) (q : Point) :
    winding (sidesOf (rectEdges x₀ x₁ y₀ y₁)) q.x q.y =
      if x₀ ≤ q.x ∧ q.x < x₁ ∧ y₀ ≤ q.y ∧ q.y < y₁ then 1 else 0 := by
  rw [sidesOf_rectEdges hy]
  simp only [winding, Side.meets, Side.xAt, Rat.zero_mul, Rat.add_zero]
  by_cases hqy : y₀ ≤ q.y ∧ q.y < y₁
  · have hm : (decide (y₀ ≤ q.y) && decide (q.y < y₁)) = true := by simp [hqy.1, hqy.2]
    simp only [hm, Bool.true_and]
    by_cases hx1 : q.x < x₁
    · by_cases hx0 : x₀ ≤ q.x
      · have hnot : ¬ (q.x < x₀) := by grind
        simp [hx1, hx0, hnot, hqy]
      · have hlt : q.x < x₀ := by grind
        simp [hx1, hx0, hlt]
    · have hnot0 : ¬ (q.x < x₀) := by grind
      simp [hx1, hnot0]
  · have hm : (decide (y₀ ≤ q.y) && decide (q.y < y₁)) = false := by
      by_cases h1 : y₀ ≤ q.y
      · have h2 : ¬ (q.y < y₁) := fun h => hqy ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp [hm, hqy]

/-- Exact membership in the rectangle `[x₀, x₁) × [y₀, y₁)` for both `nonzero` and `evenodd` fill rules. -/
theorem rectEdges_inside_iff (rule : FillRule) {x₀ x₁ y₀ y₁ : Rat} (hx : x₀ < x₁) (hy : y₀ < y₁) (q : Point) :
    inside rule (rectEdges x₀ x₁ y₀ y₁) q = true ↔ x₀ ≤ q.x ∧ q.x < x₁ ∧ y₀ ≤ q.y ∧ q.y < y₁ := by
  unfold inside
  rw [rectEdges_winding hx hy q]
  split <;> rename_i h <;> cases rule <;> simp [FillRule.fills, h]

private theorem clamp_of_mem {l r x : Rat} (h1 : l ≤ x) (h2 : x ≤ r) : clamp l r x = x := by
  unfold clamp
  rw [ite_eq_right (by grind), ite_eq_right (by grind)]

private theorem clamp_of_le {l r x : Rat} (hlr : l ≤ r) (h : x ≤ l) : clamp l r x = l := by
  unfold clamp
  by_cases hlt : x < l
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt, ite_eq_right (by grind)]; grind

private theorem clamp_of_ge {l r x : Rat} (hlr : l ≤ r) (h : r ≤ x) : clamp l r x = r := by
  unfold clamp
  rw [ite_eq_right (by grind)]
  by_cases hgt : r < x
  · rw [ite_eq_left hgt]
  · rw [ite_eq_right hgt]; grind

/-- Exact `Raster.coverage` of any pixel `(i, j)` by the rectangle `[x₀, x₁) × [y₀, y₁)` is the exact
product of the clipped horizontal and vertical overlap lengths. -/
theorem rectEdges_coverage (rule : FillRule) {x₀ x₁ y₀ y₁ : Rat} (hx : x₀ < x₁) (hy : y₀ < y₁) (i j : Int) :
    coverage rule (rectEdges x₀ x₁ y₀ y₁) i j =
      (clamp i (i + 1) x₁ - clamp i (i + 1) x₀) * (clamp j (j + 1) y₁ - clamp j (j + 1) y₀) := by
  have hlen_hi : ∀ (y : Rat), y₀ ≤ y → y < y₁ →
      slice rule [{ top := y₀, bottom := y₁, base := x₁, slope := 0, dir := 1 },
                  { top := y₀, bottom := y₁, base := x₀, slope := 0, dir := -1 }] i (i + 1) y =
        clamp i (i + 1) x₁ - clamp i (i + 1) x₀ := by
    intro y hy0 hy1
    unfold slice crossed
    have hm : (decide (y₀ ≤ y) && decide (y < y₁)) = true := by simp [hy0, hy1]
    simp only [List.filter_cons, List.filter_nil, Side.meets, hm, ↓reduceIte]
    simp only [sortSides, insertSide, Side.xAt, Rat.zero_mul, Rat.add_zero]
    have hnot : ¬ (x₁ ≤ x₀) := by grind
    simp only [hnot, ↓reduceIte, filledLength, Side.xAt, Rat.zero_mul, Rat.add_zero]
    change (Raster.one (rule.fills (-1 + (1 + 0))) - Raster.one (rule.fills (1 + 0))) * (clamp i (i + 1) x₀ - i) +
      (Raster.one (rule.fills (1 + 0)) - Raster.one (rule.fills 0)) * (clamp i (i + 1) x₁ - i) = _
    cases rule <;> simp [FillRule.fills, Raster.one] <;> grind
  have hlen_lo : ∀ (y : Rat), (y < y₀ ∨ y₁ ≤ y) →
      slice rule [{ top := y₀, bottom := y₁, base := x₁, slope := 0, dir := 1 },
                  { top := y₀, bottom := y₁, base := x₀, slope := 0, dir := -1 }] i (i + 1) y = 0 := by
    intro y h
    unfold slice crossed
    have hm : (decide (y₀ ≤ y) && decide (y < y₁)) = false := by
      rcases h with h | h <;> simp <;> grind
    simp only [List.filter_cons, List.filter_nil, Side.meets, hm]
    simp [sortSides, filledLength]
  have hjl : (j : Rat) ≤ (j : Rat) + 1 := by grind
  unfold coverage
  rw [sidesOf_rectEdges hy]
  unfold sidesWithin
  by_cases hover : y₀ < (j + 1 : Rat) ∧ (j : Rat) < y₁
  · have hf : (decide (y₀ < (j + 1 : Rat)) && decide ((j : Rat) < y₁)) = true := by
      simp [hover.1, hover.2]
    simp only [List.filter_cons, List.filter_nil, hf, ↓reduceIte]
    have hheights : heights [{ top := y₀, bottom := y₁, base := x₁, slope := 0, dir := 1 },
                             { top := y₀, bottom := y₁, base := x₀, slope := 0, dir := -1 }] i (i + 1) =
        [y₀, y₁, y₀, y₁] := by
      simp [heights, reaches, meetings, Rat.sub_self]
    rw [hheights]
    unfold cutsWithin
    have mid_gt : ∀ {a b : Rat}, a < b → a < (a + b) / 2 := fun h => by grind
    have mid_lt : ∀ {a b : Rat}, a < b → (a + b) / 2 < b := fun h => by grind
    by_cases h0in : (j : Rat) < y₀ ∧ y₀ < (j + 1 : Rat)
    · by_cases h1in : (j : Rat) < y₁ ∧ y₁ < (j + 1 : Rat)
      · have hfilt : ([y₀, y₁, y₀, y₁].filter fun c => decide ((j : Rat) < c) && decide (c < (j + 1 : Rat))) =
            [y₀, y₁, y₀, y₁] := by simp [h0in.1, h0in.2, h1in.1, h1in.2]
        rw [hfilt]
        have hle01 : decide (y₀ ≤ y₁) = true := by simp; grind
        have hle10 : decide (y₁ ≤ y₀) = false := by simp; grind
        have hsort : [y₀, y₁, y₀, y₁].mergeSort = [y₀, y₀, y₁, y₁] := by
          simp [List.mergeSort, hle01, hle10]
        rw [hsort]
        simp only [integral]
        have c0 : ¬ (y₀ ≤ (j : Rat)) := by grind
        have c1 : ¬ ((j + 1 : Rat) ≤ y₀) := by grind
        have c2 : ¬ (y₁ ≤ y₀) := by grind
        have c3 : ¬ ((j + 1 : Rat) ≤ y₁) := by grind
        simp only [c0, c1, c2, c3, Rat.le_refl, ↓reduceIte]
        rw [hlen_lo _ (Or.inl (mid_lt h0in.1)),
            hlen_hi _ (Rat.le_of_lt (mid_gt hy)) (mid_lt hy),
            hlen_lo _ (Or.inr (Rat.le_of_lt (mid_gt h1in.2)))]
        rw [clamp_of_mem (Rat.le_of_lt h0in.1) (Rat.le_of_lt h0in.2),
            clamp_of_mem (Rat.le_of_lt h1in.1) (Rat.le_of_lt h1in.2)]
        grind
      · have hge : (j + 1 : Rat) ≤ y₁ := by grind
        have hf1 : (decide ((j : Rat) < y₁) && decide (y₁ < (j + 1 : Rat))) = false := by simp; grind
        have hfilt : ([y₀, y₁, y₀, y₁].filter fun c => decide ((j : Rat) < c) && decide (c < (j + 1 : Rat))) =
            [y₀, y₀] := by simp [h0in.1, h0in.2, hf1]
        rw [hfilt]
        have hsort : [y₀, y₀].mergeSort = [y₀, y₀] := by simp
        rw [hsort]
        simp only [integral]
        have c0 : ¬ (y₀ ≤ (j : Rat)) := by grind
        have c1 : ¬ ((j + 1 : Rat) ≤ y₀) := by grind
        simp only [c0, c1, Rat.le_refl, ↓reduceIte]
        rw [hlen_lo _ (Or.inl (mid_lt h0in.1)),
            hlen_hi _ (Rat.le_of_lt (mid_gt h0in.2)) (by have := mid_lt h0in.2; grind)]
        rw [clamp_of_ge hjl hge, clamp_of_mem (Rat.le_of_lt h0in.1) (Rat.le_of_lt h0in.2)]
        grind
    · by_cases h1in : (j : Rat) < y₁ ∧ y₁ < (j + 1 : Rat)
      · have hle : y₀ ≤ (j : Rat) := by grind
        have hf0 : (decide ((j : Rat) < y₀) && decide (y₀ < (j + 1 : Rat))) = false := by simp; grind
        have hfilt : ([y₀, y₁, y₀, y₁].filter fun c => decide ((j : Rat) < c) && decide (c < (j + 1 : Rat))) =
            [y₁, y₁] := by simp [h1in.1, h1in.2, hf0]
        rw [hfilt]
        have hsort : [y₁, y₁].mergeSort = [y₁, y₁] := by simp
        rw [hsort]
        simp only [integral]
        have c0 : ¬ (y₁ ≤ (j : Rat)) := by grind
        have c1 : ¬ ((j + 1 : Rat) ≤ y₁) := by grind
        simp only [c0, c1, Rat.le_refl, ↓reduceIte]
        rw [hlen_hi _ (Rat.le_trans hle (Rat.le_of_lt (mid_gt h1in.1))) (mid_lt h1in.1),
            hlen_lo _ (Or.inr (Rat.le_of_lt (mid_gt h1in.2)))]
        rw [clamp_of_mem (Rat.le_of_lt h1in.1) (Rat.le_of_lt h1in.2), clamp_of_le hjl hle]
        grind
      · have hle : y₀ ≤ (j : Rat) := by grind
        have hge : (j + 1 : Rat) ≤ y₁ := by grind
        have hf0 : (decide ((j : Rat) < y₀) && decide (y₀ < (j + 1 : Rat))) = false := by simp; grind
        have hf1 : (decide ((j : Rat) < y₁) && decide (y₁ < (j + 1 : Rat))) = false := by simp; grind
        have hfilt : ([y₀, y₁, y₀, y₁].filter fun c => decide ((j : Rat) < c) && decide (c < (j + 1 : Rat))) = [] := by
          simp [hf0, hf1]
        rw [hfilt]
        simp only [List.mergeSort_nil, integral]
        have hjlt : (j : Rat) < (j : Rat) + 1 := by grind
        rw [hlen_hi _ (Rat.le_trans hle (Rat.le_of_lt (mid_gt hjlt))) (by have := mid_lt hjlt; grind)]
        rw [clamp_of_ge hjl hge, clamp_of_le hjl hle]
        grind
  · have hf : (decide (y₀ < (j + 1 : Rat)) && decide ((j : Rat) < y₁)) = false := by
      by_cases h1 : y₀ < (j + 1 : Rat)
      · have h2 : ¬ ((j : Rat) < y₁) := fun h => hover ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp only [List.filter_cons, List.filter_nil, hf, Bool.false_eq_true, ↓reduceIte,
      heights, List.flatMap_nil, cutsWithin, List.mergeSort_nil, integral, slice, crossed,
      sortSides, filledLength, Rat.mul_zero]
    have hzero : clamp j (j + 1) y₁ - clamp j (j + 1) y₀ = 0 := by
      by_cases h1 : y₁ ≤ (j : Rat)
      · rw [clamp_of_le hjl h1, clamp_of_le hjl (by grind)]; grind
      · have h2 : (j + 1 : Rat) ≤ y₀ := by grind
        rw [clamp_of_ge hjl h2, clamp_of_ge hjl (by grind)]; grind
    rw [hzero, Rat.mul_zero]

/-- `spec 065 FR9:` exact `Raster.inside` characterization for a vertical line segment from `(x, y₀)` to `(x, y₁)`
with half-width `r > 0` (`y₀ < y₁`), for both `butt` and `square` caps and both fill rules. -/
theorem vertical_line_inside (rule : FillRule) {x y₀ y₁ r : Rat} (hy : y₀ < y₁) (hr : 0 < r) (q : Point) :
    (inside rule (rectEdges (x - r) (x + r) y₀ y₁) q = true ↔
      x - r ≤ q.x ∧ q.x < x + r ∧ y₀ ≤ q.y ∧ q.y < y₁) ∧
    (inside rule (rectEdges (x - r) (x + r) (y₀ - r) (y₁ + r)) q = true ↔
      x - r ≤ q.x ∧ q.x < x + r ∧ y₀ - r ≤ q.y ∧ q.y < y₁ + r) :=
  ⟨rectEdges_inside_iff rule (by grind) hy q,
   rectEdges_inside_iff rule (by grind) (by grind) q⟩

end Raster.Skia

/-! ## Main theorem (exact name required by spec 065 FR9) -/

/-- spec 065 FR9: Stroking a single line segment `p₀ → p₁` with positive width (`pen.isFilled = false`)
in `Raster.Skia.Path.stroke` produces:
1. For any non-skipped line with left-normal `(unit, n)` returned by `Stroker.normal` (so `n = unit * (pen.width / 2)`
   with nonzero perpendicular unit vector `unit`), the exact closed outline `lineStrokeVerbs p₀ p₁ n pen.cap`
   (6-verb rectangle for `butt`, 6-verb extended rectangle for `square`, 8-verb stadium with two quarter-circle
   conics of weight `0.707106781` per end for `round`);
2. For a horizontal line segment from `(x₀, y)` to `(x₁, y)` with half-width `r > 0` (`x₀ < x₁`),
   exact `Raster.inside` membership equals the half-open rectangle `[x₀, x₁) × [y - r, y + r)` for both
   fill rules, and exact `Raster.coverage` of any pixel `(i, j)` equals the product of the clipped
   horizontal and vertical overlaps; and for a `square` cap, membership equals `[x₀ - r, x₁ + r) × [y - r, y + r)`
   with the corresponding exact pixel coverage. -/
theorem Raster.stroke_of_a_line :
    (∀ (p₀ p₁ unit n : Skia.FPoint) (pen : Skia.Pen) (scale : Float32) (setup : Skia.Setup),
      pen.isFilled = false →
      ¬ (pen.width / 2 ≤ 0) →
      p₀.isFinite = true →
      p₁.isFinite = true →
      (match pen.cap with | .round => 8 | _ => 6) ≤ setup.mostSteps →
      ¬ (((p₀.x - p₁.x).abs ≤ 0.000244140625 * (1 / (scale * 4)) &&
          (p₀.y - p₁.y).abs ≤ 0.000244140625 * (1 / (scale * 4))) && pen.cap == .butt) →
      ({ pen, radius := pen.width / 2, scale, setup, ignoresCenter := false } : Skia.Stroker).normal
          ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ = some (unit, n) →
      ((Skia.lineStrokeVerbs p₀ p₁ n pen.cap).flatMap Skia.Verb.points).all Skia.FPoint.isFinite = true →
      (Skia.Path.ofSteps [.move p₀, .line p₁]).stroke pen scale setup =
          .ok { verbs := Skia.lineStrokeVerbs p₀ p₁ n pen.cap, rule := .nonzero, convexity := none } ∧
        let w := Skia.FPoint.withLength ⟨(p₁.x - p₀.x) * scale, (p₁.y - p₀.y) * scale⟩ 1
        w.isZero = false ∧ unit = ⟨w.y, -w.x⟩ ∧ n = unit * (pen.width / 2)) ∧
    (∀ (rule : FillRule) (x₀ x₁ y r : Rat) (q : Point) (i j : Int),
      x₀ < x₁ → 0 < r →
      (inside rule (Skia.rectEdges x₀ x₁ (y - r) (y + r)) q = true ↔
        x₀ ≤ q.x ∧ q.x < x₁ ∧ y - r ≤ q.y ∧ q.y < y + r) ∧
      (inside rule (Skia.rectEdges (x₀ - r) (x₁ + r) (y - r) (y + r)) q = true ↔
        x₀ - r ≤ q.x ∧ q.x < x₁ + r ∧ y - r ≤ q.y ∧ q.y < y + r) ∧
      coverage rule (Skia.rectEdges x₀ x₁ (y - r) (y + r)) i j =
        (clamp i (i + 1) x₁ - clamp i (i + 1) x₀) * (clamp j (j + 1) (y + r) - clamp j (j + 1) (y - r)) ∧
      coverage rule (Skia.rectEdges (x₀ - r) (x₁ + r) (y - r) (y + r)) i j =
        (clamp i (i + 1) (x₁ + r) - clamp i (i + 1) (x₀ - r)) *
          (clamp j (j + 1) (y + r) - clamp j (j + 1) (y - r))) := by
  refine ⟨?_, ?_⟩
  · intro p₀ p₁ unit n pen scale setup hfill hrad hf₀ hf₁ hsteps hnoSkip hnormal hfin
    exact ⟨Skia.stroke_line_of_turnTo p₀ p₁ unit n pen scale setup hfill hrad hf₀ hf₁ hsteps hnoSkip
        (Or.inl hnormal) hfin,
      Skia.normal_spec { pen, radius := pen.width / 2, scale, setup, ignoresCenter := false } _ _ _ hnormal⟩
  · intro rule x₀ x₁ y r q i j hx hr
    have hx' : x₀ - r < x₁ + r := by grind
    have hy' : y - r < y + r := by grind
    exact ⟨Skia.rectEdges_inside_iff rule hx hy' q,
      Skia.rectEdges_inside_iff rule hx' hy' q,
      Skia.rectEdges_coverage rule hx hy' i j,
      Skia.rectEdges_coverage rule hx' hy' i j⟩
