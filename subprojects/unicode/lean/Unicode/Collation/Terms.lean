import Unicode.Collation.Search
import Unicode.Collation.WellFormed

/-!
# The terms of UTS #10

What the definitions of §3 call the kinds of collation elements and of mappings, how two elements compare up to a level, the clusters that a collation
makes of a text (§9.9), and a search in which only what is marked in the pattern counts (§11.2). The algorithm has no need of most of them; what the text
says with them can be asked here.

The definitions say in this project's words what the ones with these numbers ask for.
-/

namespace Unicode.Collation

/-! ## Kinds of elements (§3.2) -/

namespace Weights

/-- UTS10-D15: how many weights are 0 before the first one that is not; all of them for an element without any other weight. -/
def ignorableLevels (w : Weights) (levels : Nat := 4) : Nat := ((List.range levels).map (w.at <| · + 1)).takeWhile (Nat.beq · 0) |>.length

/-- UTS10-D9: the first weight counts. -/
def IsPrimary (w : Weights) : Prop := w.primary ≠ 0
/-- UTS10-D10 -/
def IsSecondary (w : Weights) : Prop := w.primary = 0 ∧ w.secondary ≠ 0
/-- UTS10-D11 -/
def IsTertiary (w : Weights) : Prop := w.primary = 0 ∧ w.secondary = 0 ∧ w.tertiary ≠ 0
/-- UTS10-D12 -/
def IsQuaternary (w : Weights) : Prop := w.primary = 0 ∧ w.secondary = 0 ∧ w.tertiary = 0 ∧ w.quaternary ≠ 0
/-- UTS10-D13: it counts for nothing. -/
def IsCompletelyIgnorable (w : Weights) : Prop := w = ⟨0, 0, 0, 0⟩
/-- UTS10-D14 -/
def IsIgnorable (w : Weights) : Prop := ¬ w.IsPrimary

/-- spec 061 FR5: the table of §3.2: each kind has its number of ignorable levels, from 0 for a primary element to 4 for one that counts for nothing. -/
theorem kinds_by_level (w : Weights) :
    (w.IsPrimary ↔ w.ignorableLevels = 0) ∧ (w.IsSecondary ↔ w.ignorableLevels = 1) ∧ (w.IsTertiary ↔ w.ignorableLevels = 2) ∧
      (w.IsQuaternary ↔ w.ignorableLevels = 3) ∧ (w.IsCompletelyIgnorable ↔ w.ignorableLevels = 4) := by
  obtain ⟨p, s, t, q⟩ := w
  cases p <;> cases s <;> cases t <;> cases q <;>
    simp [IsPrimary, IsSecondary, IsTertiary, IsQuaternary, IsCompletelyIgnorable, ignorableLevels, Weights.at, List.range, List.range.loop, Nat.beq]

/-- The same for elements with three levels, where one that counts for nothing has three ignorable ones. -/
theorem kinds_by_three_levels (w : Weights) (h : w.quaternary = 0) :
    (w.IsPrimary ↔ w.ignorableLevels 3 = 0) ∧ (w.IsSecondary ↔ w.ignorableLevels 3 = 1) ∧ (w.IsTertiary ↔ w.ignorableLevels 3 = 2) ∧
      (w.IsCompletelyIgnorable ↔ w.ignorableLevels 3 = 3) := by
  obtain ⟨p, s, t, q⟩ := w
  cases h
  cases p <;> cases s <;> cases t <;>
    simp [IsPrimary, IsSecondary, IsTertiary, IsCompletelyIgnorable, ignorableLevels, Weights.at, List.range, List.range.loop, Nat.beq]

/-- §3.2: an ignorable element is of one of the other four kinds. -/
theorem ignorable_iff (w : Weights) : w.IsIgnorable ↔ w.IsSecondary ∨ w.IsTertiary ∨ w.IsQuaternary ∨ w.IsCompletelyIgnorable := by
  obtain ⟨p, s, t, q⟩ := w
  simp only [IsIgnorable, IsPrimary, IsSecondary, IsTertiary, IsQuaternary, IsCompletelyIgnorable, Weights.mk.injEq]
  omega

/-! ## Comparing two elements up to a level (§3.7) -/

/-- UTS10-D38 to UTS10-D41: the weights are the same at this level and at those before it. -/
def EqualTo (w x : Weights) : (level : Nat) → Prop
  | 0 => True
  | level + 1 => w.at (level + 1) = x.at (level + 1) ∧ w.EqualTo x level

/-- UTS10-D42 to UTS10-D45: the first difference is at this level or before it, and there `w` has the lower weight. -/
def LessTo (w x : Weights) : (level : Nat) → Prop
  | 0 => False
  | level + 1 => w.LessTo x level ∨ w.EqualTo x level ∧ w.at (level + 1) < x.at (level + 1)

/-- spec 061 FR5: §3.7.2, §3.7.3: up to each level one of two elements is less than the other, or they are equal, and only one of these. -/
theorem compared_to (w x : Weights) : ∀ level,
    (w.LessTo x level ∨ w.EqualTo x level ∨ x.LessTo w level) ∧ ¬ (w.LessTo x level ∧ w.EqualTo x level) ∧ ¬ (w.LessTo x level ∧ x.LessTo w level)
  | 0 => by simp [LessTo, EqualTo]
  | level + 1 => by
    have symm : ∀ n, w.EqualTo x n ↔ x.EqualTo w n := fun n => by
      induction n with
      | zero => simp [EqualTo]
      | succ n ih => simp only [EqualTo, ih, eq_comm]
    obtain ⟨h₁, h₂, h₃⟩ := compared_to w x level
    have h₂' : ¬ (x.LessTo w level ∧ x.EqualTo w level) := (compared_to' level).2
    simp only [LessTo, EqualTo, symm level] at *
    rcases h₁ with h | h | h <;> rcases Nat.lt_trichotomy (w.at (level + 1)) (x.at (level + 1)) with e | e | e <;>
      simp_all [Nat.lt_irrefl, Nat.lt_asymm, Nat.ne_of_lt, Nat.ne_of_gt]
where
  compared_to' : ∀ level, True ∧ ¬ (x.LessTo w level ∧ x.EqualTo w level)
    | 0 => by simp [LessTo]
    | level + 1 => by
      have ih := (compared_to' level).2
      simp only [LessTo, EqualTo, true_and]
      rintro ⟨h | h, e, e'⟩
      · exact ih ⟨h, e'⟩
      · exact absurd h.2 (by omega)

end Weights

/-! ## Kinds of mappings (§3.3) -/

/-- A line of a table (UTS10-D17): some characters, and their elements. -/
structure Mapping where
  characters : List Nat
  elements : List CollationElement

namespace Mapping

/-- UTS10-D18 -/
def IsSimple (m : Mapping) : Prop := m.characters.length = 1 ∧ m.elements.length = 1
/-- UTS10-D19 -/
def IsExpansion (m : Mapping) : Prop := m.characters.length = 1 ∧ 1 < m.elements.length
/-- UTS10-D20 -/
def IsManyToOne (m : Mapping) : Prop := 1 < m.characters.length ∧ m.elements.length = 1
/-- UTS10-D21 -/
def IsManyToMany (m : Mapping) : Prop := 1 < m.characters.length ∧ 1 < m.elements.length
/-- UTS10-D22: whatever several characters have together. -/
def IsContraction (m : Mapping) : Prop := m.IsManyToOne ∨ m.IsManyToMany

/-- spec 061 FR5: §3.3: a line that has characters and elements is one of the four kinds, and of one only. -/
theorem is_of_one_kind (m : Mapping) (hc : m.characters ≠ []) (he : m.elements ≠ []) :
    (m.IsSimple ∨ m.IsExpansion ∨ m.IsManyToOne ∨ m.IsManyToMany) ∧
      ¬ (m.IsSimple ∧ m.IsExpansion) ∧ ¬ (m.IsContraction ∧ (m.IsSimple ∨ m.IsExpansion)) ∧ ¬ (m.IsManyToOne ∧ m.IsManyToMany) := by
  have hc := List.length_pos_iff.2 hc
  have he := List.length_pos_iff.2 he
  simp only [IsSimple, IsExpansion, IsManyToOne, IsManyToMany, IsContraction]
  omega

end Mapping

namespace ElementTable

variable (t : ElementTable)

/-- UTS10-D26: the least weight that the elements of the table have at a level, but for 0, which counts for nothing. The definition says nothing of 0,
and would then be about it wherever an element has none (`uts10-slips`). -/
def IsMinimumAt (weight : CollationElement → Nat) (least : Nat) : Prop :=
  (∃ e, t.Lists e ∧ weight e = least) ∧ least ≠ 0 ∧ ∀ e, t.Lists e → weight e ≠ 0 → least ≤ weight e

/-- UTS10-D27: the greatest one. -/
def IsMaximumAt (weight : CollationElement → Nat) (most : Nat) : Prop :=
  (∃ e, t.Lists e ∧ weight e = most) ∧ ∀ e, t.Lists e → weight e ≤ most

/-! ## Tailoring (§8) -/

/-- A table with other elements for some strings: new ones, or none, by which a contraction goes. What is not named keeps its own. The orders of languages
are made in this way. -/
def tailored (changes : List (List Nat × Option (List CollationElement))) : ElementTable where
  db := t.db
  find? := fun text => match changes.lookup text with
    | some elements => elements
    | none => t.find? text
  longest := changes.foldl (fun most (text, _) => max most text.length) t.longest
  implicit := t.implicit
  separator := t.separator

/-- spec 061 FR5: a string that no change is about has the elements that it had. -/
theorem find_of_tailored {changes : List (List Nat × Option (List CollationElement))} {text : List Nat} (h : changes.lookup text = none) :
    (t.tailored changes).find? text = t.find? text := by
  simp only [tailored, h]

/-! ## Clusters (§9.9) -/

/-- The elements of the strings at the beginning of a text up to a place where nothing before it is left: a contraction can take a mark from behind others,
which then come next. `left` is what is still there of `text`; the elements come with what is behind the place. -/
def upToAPlace (text : List Nat) : (fuel : Nat) → (left : List Nat) → List CollationElement × List Nat
  | 0, left => ([], left)
  | _, [] => ([], [])
  | fuel + 1, c :: rest => match c :: rest == text.drop (text.length - (c :: rest).length) with
    | true => ([], c :: rest)
    | false =>
      let (elements, left) := t.next c rest
      let (more, left) := upToAPlace text fuel left
      (elements ++ more, left)

/-- The clusters of a normalized text for a table: each begins where the elements of a string of the table have a first weight, or at the beginning of the
text. `begun` is the cluster that is not finished yet. -/
def clustersFrom : (fuel : Nat) → (begun : List Nat) → (text : List Nat) → List (List Nat)
  | 0, begun, _ => if begun.isEmpty then [] else [begun]
  | _, begun, [] => if begun.isEmpty then [] else [begun]
  | fuel + 1, begun, c :: rest =>
    let text := c :: rest
    let (elements, left) := t.next c rest
    let (more, left) := t.upToAPlace text text.length left
    let own := text.take (text.length - left.length)
    if (elements ++ more).any (!Nat.beq ·.primary 0) && !begun.isEmpty then begun :: clustersFrom fuel own left
    else clustersFrom fuel (begun ++ own) left

/-- The clusters of a text by a table, each of which counts as one letter there. -/
def clusters (text : List Nat) : List (List Nat) :=
  let normalized := t.db.normalize .nfd text
  t.clustersFrom normalized.length [] normalized

end ElementTable

/-! ## What is asked about a match (§11) -/

section
variable (c : Collator) (isBoundary : Boundary) (pattern text : List Nat)

/-- The text has the pattern somewhere in it, so a search for it finds something. -/
def contains : Bool := !(allMatches c isBoundary pattern text).isEmpty
/-- The pattern is at the beginning of the text. -/
def startsWith : Bool := (allMatches c isBoundary pattern text).any fun p => Nat.beq p.start 0
/-- The pattern is at the end of the text. -/
def endsWith : Bool := (allMatches c isBoundary pattern text).any fun p => Nat.beq p.stop text.length

end

/-! ## Searching for what is marked only (§11.2) -/

/-- The weights of a text by its first weights: each with the second and the third ones that go with it. -/
def lettersOf : (weights : List Weights) → List (Nat × List Nat × List Nat)
  | [] => []
  | w :: rest => match w.primary, lettersOf rest with
    | 0, letters => match letters with
      -- What stands before the first letter is one for itself.
      | (0, second, third) :: letters => (0, w.secondary :: second, w.tertiary :: third) :: letters
      | letters => (0, [w.secondary], [w.tertiary]) :: letters
    | primary, (0, second, third) :: letters => (primary, w.secondary :: second, w.tertiary :: third) :: letters
    | primary, letters => (primary, [w.secondary], [w.tertiary]) :: letters

/-- The weights that a letter has at a level when nothing is marked there: the lowest one; and for kana the one of their ordinary form, 0E for hiragana and 11
for katakana. -/
def plainWeights : (level : Nat) → List Nat
  | 2 => [0x20]
  | _ => [2, 0xE, 0x11]

/-- Whether a letter of the pattern matches one of the text at a level: it has no mark there, or both have the same ones. -/
def agrees (level : Nat) (pattern text : List Nat) : Bool :=
  let own := pattern.filter (!Nat.beq · 0)
  own.all (plainWeights level).contains || own == text.filter (!Nat.beq · 0)

/-- §11.2: the pattern matches a text of the same letters where whatever is marked in the pattern, by an accent or by its case, is marked so in the text;
what the text has beyond that does not matter. -/
def isAsymmetricMatch (c : Collator) (pattern text : List Nat) : Bool :=
  let letters (s : List Nat) := lettersOf (weightsFrom c.settings.variables false (c.table.elements s)) |>.filter fun (p, s, t) =>
    !(Nat.beq p 0 && s.all (Nat.beq · 0) && t.all (Nat.beq · 0))
  let (own, there) := (letters pattern, letters text)
  own.map (·.1) == there.map (·.1) && (own.zip there).all fun ((_, s, t), (_, s', t')) =>
    (c.settings.strength < 2 || agrees 2 s s') && (c.settings.strength < 3 || agrees 3 t t')

end Unicode.Collation
