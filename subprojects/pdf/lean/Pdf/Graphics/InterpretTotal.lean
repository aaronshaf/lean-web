import Pdf.Interactive.Document

/-!
# Interpreting a page within its limits (ISO 32000-2, 7.8, 8.7, 8.10 and 9.6.4)

A form, a glyph of a font of type 3, the cell of a pattern and a soft mask are content streams of their own. Each of those is read with one
less of `depth`, and with none left the reading ends with a limit by name. The loop over one stream is given one more of fuel than the stream
has bytes, so that many operators of it run at most.
-/

namespace Pdf

open Raster (Transform)

/-- The stop of a nesting of content streams that has used all of `depth`. -/
def nestLimit : Stop := .limit "content streams in each other"

namespace Machine

/-- spec 070 FR12, FR22: with no fuel left, the loop over a content stream ends. -/
theorem run_of_no_fuel (context : Context) (bytes : ByteArray) (step : Machine → String → List Object → Except Stop Machine)
    (pos : Nat) (machine : Machine) : run context bytes step 0 pos machine = .error (.wrong ⟨pos, .object⟩) :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, a content stream is not read. -/
theorem runStream_of_no_depth (context : Context) (state : GraphicsState) (isUncolored : Bool) (bytes : ByteArray) :
    runStream context 0 state isUncolored bytes = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with a depth left, a content stream is the loop over its operators, with one less depth for what it nests, and with
fuel one more than it has bytes. -/
theorem runStream_succ (context : Context) (depth : Nat) (state : GraphicsState) (isUncolored : Bool) (bytes : ByteArray) :
    runStream context (depth + 1) state isUncolored bytes =
      run context bytes (fun machine operator operands => step context depth machine operator operands) (bytes.size + 1) 0
        { state, isUncolored } :=
  rfl

/-- spec 070 FR12, FR22: a content stream of `n` bytes is read with fuel `n + 1`. With no fuel left the loop stops, so at most `n + 1`
operators of that stream run. -/
theorem runStream_steps_le_size_succ (context : Context) (depth : Nat) (state : GraphicsState) (isUncolored : Bool)
    (bytes : ByteArray) :
    runStream context (depth + 1) state isUncolored bytes =
        run context bytes (fun machine operator operands => step context depth machine operator operands) (bytes.size + 1) 0
          { state, isUncolored } ∧
      ∀ pos machine,
        run context bytes (fun machine operator operands => step context depth machine operator operands) 0 pos machine =
          .error (.wrong ⟨pos, .object⟩) :=
  ⟨rfl, fun pos machine => run_of_no_fuel context bytes _ pos machine⟩

/-- spec 070 FR12, FR22: with no depth left, a form is not painted. -/
theorem paintForm_of_no_depth (context : Context) (machine : Machine) (entries : Dictionary) (data : ByteArray) :
    paintForm context 0 machine entries data = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, an XObject is not painted. -/
theorem paintObject_of_no_depth (context : Context) (machine : Machine) (object : Object) :
    paintObject context 0 machine object = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, glyphs of a font of type 3 are not painted. -/
theorem paintGlyphs_of_no_depth (context : Context) (machine : Machine) (font : Font) (glyphs : List ShownGlyph) :
    paintGlyphs context 0 machine font glyphs = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, an operator is not done. -/
theorem step_of_no_depth (context : Context) (machine : Machine) (operator : String) (operands : List Object) :
    step context 0 machine operator operands = .error nestLimit :=
  rfl

end Machine

namespace Layer

/-- spec 070 FR12, FR22: the cell of a pattern is a content stream, read with the depth that is given. -/
theorem cellMarks_eq_runStream (context : Context) (depth : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) :
    cellMarks context depth cell first color =
      let matrix := cellMatrix cell first
      let state := { first.forGroup with matrix, clip := [(.nonzero, cell.box.path matrix)] }
      let state := match color with
        | some (space, values) => { state with stroking := { space, values }, nonstroking := { space, values } }
        | none => state
      Machine.runStream { context with resources := cell.resources, first := state } depth state color.isSome cell.content :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, the cell of a pattern is not read. -/
theorem cellMarks_of_no_depth (context : Context) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) : cellMarks context 0 cell first color = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, a mark is not read. -/
theorem ofMark_of_no_depth (context : Context) (mark : Mark) : ofMark context 0 mark = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, marks are not read, so a nesting of patterns ends. -/
theorem ofMarks_of_no_depth (context : Context) (marks : List Mark) : ofMarks context 0 marks = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, a soft mask is not read. -/
theorem maskOf_of_no_depth (context : Context) (look : Look) : maskOf context 0 look = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: with a depth left and no marks, reading ends with none. -/
theorem ofMarks_succ_nil (context : Context) (depth : Nat) : ofMarks context (depth + 1) [] = .ok [] :=
  rfl

/-- spec 070 FR12, FR22: with a depth left, a part is read with one less of `depth`, and so is the rest of the list. -/
theorem ofMarks_succ_part (context : Context) (depth : Nat) (part : Part) (isVisible : Bool) (marks rest : List Mark) :
    ofMarks context (depth + 1) (.part part isVisible marks :: rest) =
      (if isVisible then ofMarks context depth marks else pure []) >>= fun own =>
        ofMarks context depth rest >>= fun later => pure (own ++ later) := by
  cases isVisible <;> rfl

/-- spec 070 FR12, FR22: with a depth left, a mark that is not a part is read with one less of `depth`, and so is the rest of the list. -/
theorem ofMarks_succ_cons (context : Context) (depth : Nat) (mark : Mark) (rest : List Mark)
    (h : ∀ part isVisible inner, mark ≠ .part part isVisible inner) :
    ofMarks context (depth + 1) (mark :: rest) =
      ofMark context depth mark >>= fun layer =>
        ofMarks context depth rest >>= fun later => pure (layer :: later) := by
  cases mark with
  | object shape paint look => rfl
  | group isIsolated isKnockout space marks look => rfl
  | part part isVisible inner => exact (h part isVisible inner rfl).elim

/-- If a bind succeeds, its first action succeeds. -/
private theorem except_bind_ok {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error stop => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- spec 070 FR12, FR22: if the marks of a list are read, that list has fewer marks than the depth that was given. A list of `n` marks
therefore needs depth at least `n + 1`. -/
theorem ofMarks_ok_length_lt_depth (context : Context) :
    ∀ (depth : Nat) (marks : List Mark) (layers : List Layer),
      ofMarks context depth marks = .ok layers → marks.length < depth := by
  intro depth
  induction depth with
  | zero =>
    intro marks layers h
    rw [ofMarks_of_no_depth] at h
    cases h
  | succ depth ih =>
    intro marks layers h
    cases marks with
    | nil =>
      exact Nat.zero_lt_succ _
    | cons mark rest =>
      have rest_ok : ∃ later, ofMarks context depth rest = .ok later := by
        cases mark with
        | part _ isVisible inner =>
          rw [ofMarks_succ_part] at h
          obtain ⟨own, _, hrest⟩ := except_bind_ok h
          obtain ⟨later, hr, _⟩ := except_bind_ok hrest
          exact ⟨later, hr⟩
        | object shape paint look =>
          have hne : ∀ part isVisible inner, Mark.object shape paint look ≠ .part part isVisible inner := by
            intro _ _ _; simp
          rw [ofMarks_succ_cons context depth (.object shape paint look) rest hne] at h
          obtain ⟨layer, _, hrest⟩ := except_bind_ok h
          obtain ⟨later, hr, _⟩ := except_bind_ok hrest
          exact ⟨later, hr⟩
        | group isIsolated isKnockout space inner look =>
          have hne : ∀ part isVisible marks, Mark.group isIsolated isKnockout space inner look ≠ .part part isVisible marks := by
            intro _ _ _; simp
          rw [ofMarks_succ_cons context depth (.group isIsolated isKnockout space inner look) rest hne] at h
          obtain ⟨layer, _, hrest⟩ := except_bind_ok h
          obtain ⟨later, hr, _⟩ := except_bind_ok hrest
          exact ⟨later, hr⟩
      obtain ⟨later, hr⟩ := rest_ok
      exact Nat.succ_lt_succ (ih rest later hr)

/-- spec 070 FR12, FR22: a list that has as many marks as the depth that is given, or more, is not read. -/
theorem ofMarks_length_ge_depth (context : Context) (depth : Nat) (marks : List Mark) (h : depth ≤ marks.length) :
    ∀ layers, ofMarks context depth marks ≠ .ok layers := by
  intro layers heq
  exact Nat.not_lt_of_ge h (ofMarks_ok_length_lt_depth context depth marks layers heq)

end Layer

namespace Page

/-- spec 070 FR12, FR22: with no fuel left, looking through the marks of a page for transparency ends with the limit. -/
theorem isTransparent_of_no_fuel (context : Context) (marks : List Mark) :
    isTransparent context 0 marks = .error nestLimit :=
  rfl

/-- spec 070 FR12, FR22: a page has a box that is shown exactly when it has the pair of boxes that is shown. -/
theorem shownBox?_eq_none_iff (page : Page) (file : File) (occasion : OptionalContent.Occasion := .view) :
    page.shownBox? file occasion = none ↔ page.shownBoxes? file occasion = none := by
  unfold shownBox?
  constructor
  · intro h
    cases hb : page.shownBoxes? file occasion with
    | none => rfl
    | some boxes =>
      simp [hb] at h
  · intro h
    simp [h]

/-- spec 070 FR12, FR22: the marks of a page are those of its content stream, read with the depth of its limits. -/
theorem marks_eq_runStream (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (clip : Option Clip := none) :
    page.marks file reading matrix box clip =
      match page.content file reading.limits with
      | .error stop => .error stop
      | .ok bytes =>
        match Machine.runStream (page.context file reading matrix box clip) reading.limits.depth
            (page.context file reading matrix box clip).first false bytes with
        | .error stop => .error stop
        | .ok marks =>
          .ok ({ state := (page.context file reading matrix box clip).first },
            page.context file reading matrix box clip, marks) := by
  unfold marks
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [Bind.bind, Except.bind]
  | ok bytes =>
    cases hr : Machine.runStream (page.context file reading matrix box clip) reading.limits.depth
        (page.context file reading matrix box clip).first false bytes with
    | error stop =>
      simp [hr, Bind.bind, Except.bind]
    | ok marks =>
      simp [hr, Bind.bind, Except.bind]
      rfl

/-- spec 070 FR12, FR22: with no depth left, the marks of a page are the stop of its content, or the limit of streams in each other. -/
theorem marks_of_no_depth (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (clip : Option Clip := none) (h : reading.limits.depth = 0) :
    match page.content file reading.limits with
    | .error stop => page.marks file reading matrix box clip = .error stop
    | .ok _ => page.marks file reading matrix box clip = .error nestLimit := by
  unfold marks
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [Bind.bind, Except.bind]
  | ok bytes =>
    simp [h, Machine.runStream, nestLimit, Bind.bind, Except.bind]

/-- spec 070 FR12, FR22: a page without the boxes that are shown ends as a node that is wrong. -/
theorem sheet_of_no_box (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (asPixels : Bool := false) (h : page.shownBoxes? file reading.occasion = none) :
    page.sheet file reading device pixelsPerPoint asPixels = .error (.wrong ⟨0, .node⟩) := by
  unfold sheet
  simp [h, throw, throwThe, MonadExceptOf.throw]

/-- spec 070 FR12, FR22: a page without a box that is shown ends as a node that is wrong. -/
theorem sheet_of_no_shownBox (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (asPixels : Bool := false) (h : page.shownBox? file reading.occasion = none) :
    page.sheet file reading device pixelsPerPoint asPixels = .error (.wrong ⟨0, .node⟩) :=
  sheet_of_no_box page file reading device pixelsPerPoint asPixels ((shownBox?_eq_none_iff page file reading.occasion).mp h)

/-- spec 070 FR12, FR22: with no depth left, a page that has boxes ends as its marks do. -/
theorem sheet_of_no_depth (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (box clipBox : Rectangle) (asPixels : Bool := false) (hdepth : reading.limits.depth = 0)
    (hbox : page.shownBoxes? file reading.occasion = some (box, clipBox)) :
    match page.content file reading.limits with
    | .error stop => page.sheet file reading device pixelsPerPoint asPixels = .error stop
    | .ok _ => page.sheet file reading device pixelsPerPoint asPixels = .error nestLimit := by
  have hmarks := marks_of_no_depth page file reading
    (toDevice box (page.quarters file) (pixelsPerPoint * page.userUnit file)).1 clipBox none hdepth
  unfold sheet
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [hc] at hmarks
    simp [hbox, hmarks, Bind.bind, Except.bind]
  | ok bytes =>
    simp [hc] at hmarks
    simp [hbox, hmarks, Bind.bind, Except.bind]

/-- spec 070 FR12, FR22: a page whose content is a stream of `n` bytes reads that stream with the depth of its limits. When that depth is
not none, the loop is given fuel `n + 1`, so at most `n + 1` operators of the page's own stream run. -/
theorem marks_fuel_of_content (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (bytes : ByteArray) (h : page.content file reading.limits = .ok bytes) (hdepth : reading.limits.depth ≠ 0) :
    page.marks file reading matrix box =
        (match Machine.runStream (page.context file reading matrix box) reading.limits.depth
            (page.context file reading matrix box).first false bytes with
          | .error stop => .error stop
          | .ok marks =>
            .ok ({ state := (page.context file reading matrix box).first }, page.context file reading matrix box, marks)) ∧
      Machine.runStream (page.context file reading matrix box) reading.limits.depth
          (page.context file reading matrix box).first false bytes =
        Machine.run (page.context file reading matrix box) bytes
          (fun machine operator operands =>
            Machine.step (page.context file reading matrix box) (reading.limits.depth - 1) machine operator operands)
          (bytes.size + 1) 0
          { state := (page.context file reading matrix box).first } := by
  constructor
  · have hmarks := marks_eq_runStream page file reading matrix box
    rw [h] at hmarks
    exact hmarks
  · cases hd : reading.limits.depth with
    | zero => exact (hdepth hd).elim
    | succ depth =>
      simp [Machine.runStream]

end Page

/-- spec 070 FR12, FR22: interpreting a page answers with its marks or its sheet, or with a stop by name. A nesting of form XObjects, of
patterns and of glyphs of type 3 that has used all of `depth` ends with that limit, and so does a page whose `depth` is none. A content
stream of `n` bytes is given fuel `n + 1`, so at most that many operators of it run, and a list of marks is read only when the depth that is
given is larger than how many marks it has. -/
theorem interpret_total (page : Page) (file : File) (reading : Page.Reading) (matrix : Transform) (box : Rectangle)
    (device : Device) (pixelsPerPoint : Rat) :
    (∀ context bytes step pos machine,
      Machine.run context bytes step 0 pos machine = .error (.wrong ⟨pos, .object⟩)) ∧
      (∀ context state isUncolored bytes,
        Machine.runStream context 0 state isUncolored bytes = .error nestLimit) ∧
      (∀ context depth state isUncolored bytes,
        Machine.runStream context (depth + 1) state isUncolored bytes =
          Machine.run context bytes (fun machine operator operands => Machine.step context depth machine operator operands)
            (bytes.size + 1) 0 { state, isUncolored }) ∧
      (∀ context depth state isUncolored bytes,
        Machine.runStream context (depth + 1) state isUncolored bytes =
            Machine.run context bytes (fun machine operator operands => Machine.step context depth machine operator operands)
              (bytes.size + 1) 0 { state, isUncolored } ∧
          ∀ pos machine,
            Machine.run context bytes (fun machine operator operands => Machine.step context depth machine operator operands) 0 pos
                machine =
              .error (.wrong ⟨pos, .object⟩)) ∧
      (∀ context machine entries data, Machine.paintForm context 0 machine entries data = .error nestLimit) ∧
      (∀ context machine object, Machine.paintObject context 0 machine object = .error nestLimit) ∧
      (∀ context machine font glyphs, Machine.paintGlyphs context 0 machine font glyphs = .error nestLimit) ∧
      (∀ context machine operator operands, Machine.step context 0 machine operator operands = .error nestLimit) ∧
      (∀ context cell first color, Layer.cellMarks context 0 cell first color = .error nestLimit) ∧
      (∀ context marks, Layer.ofMarks context 0 marks = .error nestLimit) ∧
      (∀ context mark, Layer.ofMark context 0 mark = .error nestLimit) ∧
      (∀ context look, Layer.maskOf context 0 look = .error nestLimit) ∧
      (∀ context depth marks layers, Layer.ofMarks context depth marks = .ok layers → marks.length < depth) ∧
      (∀ context depth marks, depth ≤ marks.length → ∀ layers, Layer.ofMarks context depth marks ≠ .ok layers) ∧
      (∀ context marks, Page.isTransparent context 0 marks = .error nestLimit) ∧
      (page.shownBoxes? file reading.occasion = none →
        page.sheet file reading device pixelsPerPoint = .error (.wrong ⟨0, .node⟩)) ∧
      (page.shownBox? file reading.occasion = none →
        page.sheet file reading device pixelsPerPoint = .error (.wrong ⟨0, .node⟩)) ∧
      (reading.limits.depth = 0 →
        match page.content file reading.limits with
        | .error stop => page.marks file reading matrix box = .error stop
        | .ok _ => page.marks file reading matrix box = .error nestLimit) ∧
      (∀ shown clipBox, page.shownBoxes? file reading.occasion = some (shown, clipBox) → reading.limits.depth = 0 →
        match page.content file reading.limits with
        | .error stop => page.sheet file reading device pixelsPerPoint = .error stop
        | .ok _ => page.sheet file reading device pixelsPerPoint = .error nestLimit) :=
  ⟨Machine.run_of_no_fuel, Machine.runStream_of_no_depth, Machine.runStream_succ, Machine.runStream_steps_le_size_succ,
    Machine.paintForm_of_no_depth, Machine.paintObject_of_no_depth, Machine.paintGlyphs_of_no_depth, Machine.step_of_no_depth,
    Layer.cellMarks_of_no_depth, Layer.ofMarks_of_no_depth, Layer.ofMark_of_no_depth, Layer.maskOf_of_no_depth,
    Layer.ofMarks_ok_length_lt_depth, Layer.ofMarks_length_ge_depth, Page.isTransparent_of_no_fuel,
    Page.sheet_of_no_box page file reading device pixelsPerPoint,
    Page.sheet_of_no_shownBox page file reading device pixelsPerPoint,
    Page.marks_of_no_depth page file reading matrix box none,
    fun shown clipBox hbox hdepth =>
      Page.sheet_of_no_depth page file reading device pixelsPerPoint shown clipBox false hdepth hbox⟩

end Pdf
