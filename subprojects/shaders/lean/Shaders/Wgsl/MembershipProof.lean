import Shaders.Render.Draw

/-!
# What the checker of outputs says is so

The checker of spec 067 FR13 is `Buffer.compare` and `Image.compare`, and for what a run or a draw leaves `Outcome.check` and `RenderOutcome.check`. Here is what the bounds that they go by mean, said without them,
and that “outside” and “inside” are true of it (FR16).

The allowed set of the standard can be smaller than its bounds: two scalars that depend on each other can each be between theirs, and be no result together. So a set is given with its bounds here (`AllowedSetSpec`),
and whoever gives it shows that nothing of it is outside of them. For what the interpreter computes that is `intervals_contain_results`, which is not proved here.
-/

namespace Shaders

open Raster.Real Wgsl Render

/-! ## What bounds mean -/

/-- What some bits stand for in a type is one of the values that a scalar can have. A floating point number without bounds can be any value, also an infinity or a NaN; one with bounds is a finite number between them. -/
def Wgsl.Approx.Admits (s : Scalar) (bits : Nat) : Approx → Prop
  | .bool b isSure => isSure = true → (bits ≠ 0 ↔ b = true)
  | .int _ low high => low ≤ ofBits s bits ∧ ofBits s bits ≤ high
  | .float _ range _ => ∀ i, range = some i → ∃ f x, s.format? = some f ∧ f.ofBits bits = some x ∧ i.low ≤ x ∧ x ≤ i.high

/-- What an output has at a cell of a buffer is allowed there. The second half of a scalar is a matter of the cell before. -/
def Wgsl.Buffer.AdmitsAt (b : Buffer) (output : Array Nat) (i : Nat) : Prop := match b.getD i (.bits 0) with
  | .bits n => output.getD i 0 = n
  | .first s x => x.Admits s (output.getD i 0 + 2 ^ 16 * output.getD (i + 1) 0)
  | .half x => x.Admits .f16 (output.getD i 0)
  | .second => True

/-- Each channel of a texel, as the integer that its bits are, is between the two that it can be. -/
def Wgsl.TexelFormatLayout.Admits (l : TexelFormatLayout) (texel : Texel) (bits : Nat) : Prop :=
  ∀ letter first c code, ((letter, first, c), code) ∈ l.channels.zip (l.codes texel) →
    code.low ≤ c.codeOf (bits >>> first % 2 ^ c.bits) ∧ c.codeOf (bits >>> first % 2 ^ c.bits) ≤ code.high

/-- Every scalar of a buffer is allowed. -/
def Wgsl.Buffer.Admits (b : Buffer) (output : Array Nat) : Prop := ∀ i < b.size, b.AdmitsAt output i

/-- Every texel of a level is allowed. A level that a texture does not have has no outputs. -/
def Wgsl.Image.Admits (t : Image) (level : Nat) (output : Array Nat) : Prop :=
  ∃ l, t.levels[level]? = some l ∧ ∀ i < l.texels.size, t.layout.Admits (l.texels.getD i default) (output.getD i 0)

/-- Whether numbers can be the contents of a buffer at all: there are as many as cells, and each has two bytes. -/
def Wgsl.Buffer.Fits (b : Buffer) (output : Array Nat) : Prop := output.size = b.size ∧ ∀ n ∈ output, n < 2 ^ 16

/-- Whether numbers can be the texels of a level at all: there are as many as texels, and none has more bits than the format. -/
def Wgsl.Image.Fits (t : Image) (level : Nat) (output : Array Nat) : Prop :=
  ∀ l, t.levels[level]? = some l → output.size = l.texels.size ∧ ∀ n ∈ output, n < 2 ^ t.layout.bits

/-- The bounds that the checker compares an output with. -/
inductive Bounds where
  /-- A buffer. -/
  | buffer (is : Buffer)
  /-- A level of a texture. -/
  | image (is : Image) (level : Nat)
  /-- The buffer of a variable after a run. -/
  | run (o : Outcome) (name : String)
  /-- An attachment after a draw. -/
  | draw (o : RenderOutcome) (a : Attachment)

namespace Bounds

/-- Every scalar of an output is between its bounds. After a dynamic error, or where control flow could have gone another way, the bounds say nothing. -/
def Admits (output : Array Nat) : Bounds → Prop
  | .buffer b => b.Admits output
  | .image t level => t.Admits level output
  | .run o name => o.errors = [] → o.isUnsure = false → o.stopped = none → ∀ b, o.buffers.lookup name = some b → Buffer.Admits b output
  | .draw o a => o.errors = [] → o.isUnsure = false → o.stopped = none → a.image.Admits a.level output

/-- Whether numbers can be an output at all. The checker does not look at this: it reads the places that there are, and 0 where the output has none. -/
def Fits (output : Array Nat) : Bounds → Prop
  | .buffer b => b.Fits output
  | .image t level => t.Fits level output
  | .run o name => ∀ b, o.buffers.lookup name = some b → Buffer.Fits b output
  | .draw _ a => a.image.Fits a.level output

/-- What can be read back from a place with such bounds. -/
abbrev Output (b : Bounds) := { output : Array Nat // b.Fits output }

/-- The checker's verdict. -/
def compare (output : Array Nat) : Bounds → Verdict
  | .buffer b => b.compare output
  | .image t level => t.compare level output
  | .run o name => o.check name output
  | .draw o a => o.check a output

end Bounds

/-! ## The checker goes by what they mean -/

theorem Wgsl.Approx.allows_iff (s : Scalar) (bits : Nat) (x : Approx) : x.allows s bits = true ↔ x.Admits s bits := by
  cases x with
  | bool b isSure => cases isSure <;> cases b <;> simp [allows, Admits]
  | int _ low high => simp [allows, Admits]
  | float _ range _ =>
    cases range with
    | none => simp [allows, Admits]
    | some i =>
      cases hf : s.format? with
      | none => simp [allows, Admits, hf]
      | some f => cases hx : f.ofBits bits <;> simp [allows, Admits, hf, hx, Interval.has]

theorem Wgsl.TexelFormatLayout.allows_iff (l : TexelFormatLayout) (texel : Texel) (bits : Nat) :
    l.allows texel bits = true ↔ l.Admits texel bits := by
  simp only [allows, Admits, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h _ _ _ _ m => h _ m, fun h ⟨⟨_, _, _⟩, _⟩ m => h _ _ _ _ m⟩

/-- A search through the first numbers finds one that fails, or all of them hold. -/
private theorem search {n : Nat} {p : Nat → Bool} {P : Nat → Prop} (h : ∀ i, p i = true ↔ P i) :
    (∀ i, (List.range n).find? (fun i => !p i) = some i → i < n ∧ ¬ P i) ∧
    ((List.range n).find? (fun i => !p i) = none → ∀ i < n, P i) := by
  constructor
  · intro i found
    have holds := List.find?_some found
    have there := List.mem_of_find?_eq_some found
    exact ⟨List.mem_range.1 there, fun hp => by simp [(h i).2 hp] at holds⟩
  · intro found i hi
    have := List.find?_eq_none.1 found i (List.mem_range.2 hi)
    exact (h i).1 (by simpa using this)

/-- What a verdict says of an output that may be admitted: “outside” that it is not, and every other one that it is. -/
private def Verdict.Tells (admitted : Prop) : Verdict → Prop
  | .outside _ => ¬ admitted
  | _ => admitted

/-- spec 067 FR13: “outside” names the first byte of a scalar that is not between its bounds, and without that verdict each scalar is. -/
theorem Wgsl.Buffer.compare_tells (b : Buffer) (output : Array Nat) : match b.compare output with
    | .outside w => ∃ i < b.size, w = 2 * i ∧ ¬ b.AdmitsAt output i
    | _ => ∀ i < b.size, b.AdmitsAt output i := by
  unfold Buffer.compare
  extract_lets cells isInside
  have same (i : Nat) : isInside i = true ↔ b.AdmitsAt output i := by
    simp only [isInside, Buffer.AdmitsAt]
    cases b.getD i (.bits 0) <;> simp only [Approx.allows_iff, decide_eq_true_eq]
  have ⟨some_, none_⟩ := search (n := b.size) same
  cases found : cells.find? fun i => !isInside i with
  | some i => exact ⟨i, (some_ i found).1, rfl, (some_ i found).2⟩
  | none =>
    have all := none_ found
    dsimp only
    split
    · next h => split at h <;> cases h
    · exact all

/-- spec 067 FR13: “outside” names a texel with a channel that is not between its bounds, if the texture has the level, and without that verdict each channel is. -/
theorem Wgsl.Image.compare_tells (t : Image) (level : Nat) (output : Array Nat) : match t.compare level output with
    | .outside w => ∀ l, t.levels[level]? = some l → w < l.texels.size ∧ ¬ t.layout.Admits (l.texels.getD w default) (output.getD w 0)
    | _ => ∃ l, t.levels[level]? = some l ∧ ∀ i < l.texels.size, t.layout.Admits (l.texels.getD i default) (output.getD i 0) := by
  unfold Image.compare
  cases there : t.levels[level]? with
  | none => simp
  | some l =>
    have ⟨some_, none_⟩ := search (n := l.texels.size) fun i => t.layout.allows_iff (l.texels.getD i default) (output.getD i 0)
    dsimp only
    cases found : (List.range l.texels.size).find? fun i => !t.layout.allows (l.texels.getD i default) (output.getD i 0) with
    | some i =>
      intro l' same
      cases same
      exact some_ i found
    | none =>
      have all := none_ found
      dsimp only
      split
      · next h => split at h <;> cases h
      · exact ⟨l, rfl, all⟩

namespace Bounds

private theorem buffer_tells (b : Buffer) (output : Array Nat) : Verdict.Tells (b.Admits output) (b.compare output) := by
  have h := b.compare_tells output
  cases v : b.compare output <;> rw [v] at h
  · obtain ⟨i, hi, _, no⟩ := h
    exact fun all => no (all i hi)
  all_goals simpa only [Verdict.Tells, Buffer.Admits] using h

private theorem level_tells (t : Image) (n : Nat) (output : Array Nat) : Verdict.Tells (t.Admits n output) (t.compare n output) := by
  have h := t.compare_tells n output
  cases v : t.compare n output <;> rw [v] at h
  · rintro ⟨l, there, all⟩
    exact (h l there).2 (all _ (h l there).1)
  all_goals simpa only [Verdict.Tells, Image.Admits] using h

private theorem tells (b : Bounds) (output : Array Nat) : Verdict.Tells (b.Admits output) (b.compare output) := by
  cases b with
  | buffer b => exact buffer_tells b output
  | image t n => exact level_tells t n output
  | run o name =>
    simp only [compare, Outcome.check]
    split
    · next unsure =>
      intro noError sure ended
      simp [noError, sure, ended] at unsure
    · next sure =>
      have known : o.errors = [] ∧ o.isUnsure = false ∧ o.stopped = none := by simpa using sure
      cases found : o.buffers.lookup name with
      | none => intro _ _ _ b h; rw [found] at h; cases h
      | some b =>
        have h := buffer_tells b output
        dsimp only
        cases v : b.compare output <;> rw [v] at h
        · exact fun all => h (all known.1 known.2.1 known.2.2 b found)
        all_goals intro _ _ _ b' h'; rw [found] at h'; cases h'; exact h
  | draw o a =>
    simp only [compare, RenderOutcome.check]
    split
    · next unsure =>
      intro noError sure ended
      simp [noError, sure, ended] at unsure
    · next sure =>
      have known : o.errors = [] ∧ o.isUnsure = false ∧ o.stopped = none := by simpa using sure
      have h := level_tells a.image a.level output
      cases v : a.image.compare a.level output <;> rw [v] at h
      · exact fun all => h (all known.1 known.2.1 known.2.2)
      all_goals exact fun _ _ _ => h

/-- spec 067 FR13: the checker says “outside” of exactly those outputs that have a scalar outside of its bounds. -/
theorem outside_iff (b : Bounds) (output : Array Nat) : (∃ w, b.compare output = .outside w) ↔ ¬ b.Admits output := by
  have h := b.tells output
  cases v : b.compare output <;> rw [v] at h <;> simp_all [Verdict.Tells]

end Bounds

/-! ## Allowed sets -/

/-- A set of outputs that a standard allows, with the bounds that were computed for it. -/
structure AllowedSetSpec where
  bounds : Bounds
  /-- Whether an output is allowed. -/
  set : bounds.Output → Prop
  /-- The bounds leave out nothing that is allowed. -/
  isBounded : ∀ o, set o → bounds.Admits o.1

namespace AllowedSetSpec

/-- The set is computed exactly: whatever is between the bounds is allowed. -/
def Exact (s : AllowedSetSpec) : Prop := ∀ o : s.bounds.Output, s.bounds.Admits o.1 → s.set o

/-- The set of all outputs between some bounds. -/
def ofBounds (b : Bounds) : AllowedSetSpec := { bounds := b, set := fun o => b.Admits o.1, isBounded := fun _ h => h }

theorem ofBounds_exact (b : Bounds) : (ofBounds b).Exact := fun _ h => h

end AllowedSetSpec

/-- What is known of an output: the verdict of `Buffer.compare`, `Image.compare`, `Outcome.check` or `RenderOutcome.check`. -/
def check (s : AllowedSetSpec) (o : s.bounds.Output) : Verdict := s.bounds.compare o.1

/-- spec 067 FR13, FR16: the checker's “outside” implies that the output is not in the allowed set, and on exact sets its “inside” implies membership. -/
theorem membership_sound (s : AllowedSetSpec) (o : s.bounds.Output) :
    (∀ w, check s o = .outside w → ¬ s.set o) ∧ (s.Exact → check s o = .exactInside → s.set o) := by
  constructor
  · intro w outside allowed
    exact (s.bounds.outside_iff o.1).1 ⟨w, outside⟩ (s.isBounded o allowed)
  · intro exact_ inside
    have h := s.bounds.tells o.1
    rw [show s.bounds.compare o.1 = .exactInside from inside] at h
    exact exact_ o h

/-- spec 067 FR13, FR16: on exact sets the checker is exact: an output is allowed if and only if the verdict is not “outside”. -/
theorem membership_exact (s : AllowedSetSpec) (isExact : s.Exact) (o : s.bounds.Output) :
    s.set o ↔ ∀ w, check s o ≠ .outside w := by
  constructor
  · exact fun allowed w outside => (membership_sound s o).1 w outside allowed
  · intro never
    exact isExact o (Classical.byContradiction fun no =>
      let ⟨w, outside⟩ := (s.bounds.outside_iff o.1).2 no
      never w outside)

end Shaders
