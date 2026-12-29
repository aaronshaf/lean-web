import Fonts.Sfnt

/-!
# The axes of a variable font

`fvar` says which axes a font has and from where to where each goes, in the units that a user picks a value in, and
`avar` bends them. A place on an axis is normalized before anything else uses it: the lowest value is -1, the default 0
and the highest 1 (OpenType, "OpenType Font Variations overview", Coordinate Scales and Normalization).
-/

namespace Fonts

/-- The table `fvar`. -/
record Fvar in "fvar" "Font variations header" where
  majorVersion : uint16
  minorVersion : uint16
  axesArrayOffset : Offset16
  reserved₁ "(reserved)" : uint16
  axisCount : uint16
  axisSize : uint16
  instanceCount : uint16
  instanceSize : uint16

/-- An axis. Values are in 1/65536. -/
record VariationAxisRecord in "fvar" "VariationAxisRecord" where
  axisTag : Tag
  minValue : Fixed
  defaultValue : Fixed
  maxValue : Fixed
  flags : uint16
  axisNameID : uint16

/-- A place in the variation space, in the units of the axes. -/
record UserTuple (axisCount : Nat) in "fvar" "UserTuple record" where
  coordinates : Fixed[axisCount]

/-- An instance that the font has a name for. The last field is there only when the records are long enough. -/
record InstanceRecord (axisCount instanceSize : Nat) in "fvar" "InstanceRecord" where
  subfamilyNameID : uint16
  flags : uint16
  coordinates : UserTuple(axisCount)
  postScriptNameID : uint16 if (instanceSize ≥ 4 * axisCount + 6)

/-- "Implementations must use the axisSize and instanceSize fields to determine the start of each record." -/
def InstanceRecord.shape (axisCount instanceSize : Nat) : Shape InstanceRecord :=
  ⟨instanceSize, fun b offset => InstanceRecord.read axisCount instanceSize b offset⟩

/-- The arrays after the header. -/
record FvarArrays (axisCount instanceCount instanceSize : Nat) in "fvar" "'fvar' Header" where
  axes : VariationAxisRecord[axisCount]
  instances : InstanceRecord(axisCount, instanceSize)[instanceCount]

/-- The header of `fvar`, if the font has one, with the bytes of the table. -/
def Font.fvar? (f : Font) : Read (Option (Fvar × Bytes)) := do
  let some b ← f.table? (.of "fvar") | return none
  let header ← Fvar.read b
  if header.majorVersion ≠ 1 then throw "an unknown version of fvar"
  return some (header, b)

/-- How many axes the font has. -/
def Font.axisCount (f : Font) : Read Nat := return ((← f.fvar?).map (·.1.axisCount)).getD 0

/-- A table that is about variations, and how many axes there are. "If axisCount is zero, then the font […] must be treated as
a non-variable font; any variation-specific tables or data is ignored." -/
def Font.variationTable? (f : Font) (tag : Tag) : Read (Option (Bytes × Nat)) := do
  let axisCount ← f.axisCount
  if axisCount = 0 then return none
  return (← f.table? tag).map (·, axisCount)

/-- What a table says of the number of axes "must be the same number as axisCount in the 'fvar' table". -/
def sameAxes (axisCount said : Nat) : Read Unit := do
  unless said = axisCount do throw "a table for another number of axes than fvar has"

/-- The axes of a font and its named instances. -/
structure VariationSpace where
  axes : Array VariationAxisRecord
  instances : Elems InstanceRecord
deriving Inhabited

/-- The table `fvar`, if the font has one with axes. -/
def Font.variationSpace? (f : Font) : Read (Option VariationSpace) := do
  let some (header, b) ← f.fvar? | return none
  if header.axisCount = 0 then return none
  if header.axisSize < VariationAxisRecord.shape.size then throw "the axes of fvar are too short"
  let axes ← (← Elems.of { VariationAxisRecord.shape with size := header.axisSize } b header.axesArrayOffset
    header.axisCount).toArray
  let instances ← Elems.of (InstanceRecord.shape header.axisCount header.instanceSize) b
    (header.axesArrayOffset + header.axisCount * header.axisSize) header.instanceCount
  return some { axes, instances }

/-- One correspondence of `avar`: a value before and after. -/
record AxisValueMap in "avar" "AxisValueMap record" where
  fromCoordinate : F2DOT14
  toCoordinate : F2DOT14

/-- The correspondences of an axis. -/
record SegmentMaps in "avar" "SegmentMaps record" where
  positionMapCount : uint16
  axisValueMaps : AxisValueMap[positionMapCount]

/-- The table `avar`. -/
record Avar in "avar" "Axis variation table" where
  majorVersion : uint16
  minorVersion : uint16
  reserved₁ "(reserved)" : uint16
  axisCount : uint16
  axisSegmentMaps : each SegmentMaps[axisCount]

/-- The table `avar`, if the font has one. -/
def Font.avar? (f : Font) : Read (Option Avar) := do
  let some (b, axisCount) ← f.variationTable? (.of "avar") | return none
  if (← b.u16 0) = 2 then unsupported "version 2 of avar (boring-expansion-spec, avar2.md)"
  let table ← Avar.read b
  if table.majorVersion ≠ 1 then throw "an unknown version of avar"
  sameAxes axisCount table.axisCount
  return some table

/-! ## Normalization

"The math calculations for normalization … are done in 16.16": the values here count in 1/65536. How a quotient is
rounded to 16.16 the standard does not say. It is rounded to the nearest here, halves away from zero, as FreeType
does. -/

/-- A quotient of integers rounded to the nearest one, halves away from zero. -/
def roundedQuotient (a b : Int) : Int :=
  let q : Int := ((2 * a.natAbs + b.natAbs) / (2 * b.natAbs) : Nat)
  if (decide (a < 0) ^^ decide (b < 0)) then -q else q

/-- Into the range from -1 to 1. -/
def clampNormalized (x : Int) : Int := max (-0x10000) (min 0x10000 x)

/-- The default normalization of a value on an axis. -/
def VariationAxisRecord.normalize (a : VariationAxisRecord) (userValue : Int) : Int :=
  let userValue := max a.minValue (min a.maxValue userValue)
  if userValue < a.defaultValue then
    clampNormalized (roundedQuotient (-(a.defaultValue - userValue) * 0x10000) (a.defaultValue - a.minValue))
  else if userValue > a.defaultValue then
    clampNormalized (roundedQuotient ((userValue - a.defaultValue) * 0x10000) (a.maxValue - a.defaultValue))
  else 0

/-- The correspondences that count: one that does not begin after those before it, or that goes back, "may be ignored", and is. -/
def inOrder : List AxisValueMap → List AxisValueMap
  | [] => []
  | m :: maps => m :: go m maps
where
  go (last : AxisValueMap) : List AxisValueMap → List AxisValueMap
    | [] => []
    | m :: maps =>
      if last.fromCoordinate < m.fromCoordinate ∧ last.toCoordinate ≤ m.toCoordinate then m :: go m maps else go last maps

/-- What `avar` makes of a normalized value: between two correspondences it goes from one to the other in a straight
line. -/
def bend (maps : List AxisValueMap) (value : Int) : Int :=
  let of (x : Int) := x * 4  -- from 1/16384 to 1/65536
  let maps := inOrder maps
  -- "If any of these is missing, then no modification to axis coordinate values will be made for that axis."
  if [-0x4000, 0, 0x4000].all fun x => maps.any fun m => m.fromCoordinate = x ∧ m.toCoordinate = x then
    go of maps value
  else value
where
  go (of : Int → Int) : List AxisValueMap → Int → Int
    | start :: end_ :: rest, value =>
      if of end_.fromCoordinate < value then go of (end_ :: rest) value
      else if of end_.fromCoordinate = value then of end_.toCoordinate
      else if of start.fromCoordinate ≥ value then of start.toCoordinate
      else of start.toCoordinate + roundedQuotient
        ((value - of start.fromCoordinate) * (of end_.toCoordinate - of start.toCoordinate))
        (of end_.fromCoordinate - of start.fromCoordinate)
    | _, value => value

/-! ### What `avar` leaves alone -/

/-- The correspondences go up, and what they lead to never goes down. -/
def IsRising (maps : List AxisValueMap) : Prop :=
  maps.Pairwise fun a b => a.fromCoordinate < b.fromCoordinate ∧ a.toCoordinate ≤ b.toCoordinate

theorem inOrder.go_after (last : AxisValueMap) (maps : List AxisValueMap) :
    ∀ m ∈ inOrder.go last maps, last.fromCoordinate < m.fromCoordinate ∧ last.toCoordinate ≤ m.toCoordinate := by
  induction maps generalizing last with
  | nil => intro m hm; cases hm
  | cons x maps ih =>
    intro m hm
    unfold inOrder.go at hm
    split at hm
    next h =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h
      · have := ih x m hm; omega
    next => exact ih last m hm

theorem inOrder.go_isRising (last : AxisValueMap) (maps : List AxisValueMap) : IsRising (inOrder.go last maps) := by
  induction maps generalizing last with
  | nil => exact .nil
  | cons x maps ih =>
    unfold inOrder.go
    split
    next => exact .cons (inOrder.go_after x maps) (ih x)
    next => exact ih last

theorem inOrder_isRising (maps : List AxisValueMap) : IsRising (inOrder maps) := by
  cases maps with
  | nil => exact .nil
  | cons m maps => exact .cons (inOrder.go_after m maps) (inOrder.go_isRising m maps)

/-- A quotient of numbers that are not negative is not, and it is at most `n` when the first one is at most `n` times the second. -/
theorem roundedQuotient_mem {a b n : Int} (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ n * b) :
    0 ≤ roundedQuotient a b ∧ roundedQuotient a b ≤ n := by
  have hn : 0 ≤ n := by
    rcases Int.lt_or_le n 0 with hn | hn
    · have := Int.mul_neg_of_neg_of_pos hn hb; omega
    · exact hn
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hb)
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have h : a ≤ n * b := by exact_mod_cast h
  have hb : 0 < b := by exact_mod_cast hb
  have hs : (decide ((a : Int) < 0) ^^ decide ((b : Int) < 0)) = false := by
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  have most : (2 * a + b) / (2 * b) < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : (n + 1) * (2 * b) = 2 * (n * b) + 2 * b := by rw [Nat.add_mul, Nat.mul_left_comm]; omega
    omega
  unfold roundedQuotient
  simp only [hs, Int.natAbs_natCast, Bool.false_eq_true, ite_false]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp most⟩

/-- A value between two of the correspondences goes to one between what they lead to. -/
theorem bend.go_mem {maps : List AxisValueMap} (rising : IsRising maps) {low high : AxisValueMap} (hl : low ∈ maps) (hh : high ∈ maps)
    {value : Int} (h₁ : low.fromCoordinate * 4 ≤ value) (h₂ : value ≤ high.fromCoordinate * 4)
    (h : low.fromCoordinate < high.fromCoordinate) :
    low.toCoordinate * 4 ≤ bend.go (· * 4) maps value ∧ bend.go (· * 4) maps value ≤ high.toCoordinate * 4 := by
  induction maps generalizing low with
  | nil => cases hl
  | cons a maps ih =>
    cases maps with
    | nil =>
      cases List.mem_singleton.mp hl
      cases List.mem_singleton.mp hh
      omega
    | cons b rest =>
      have after := (List.pairwise_cons.mp rising).1
      have others := (List.pairwise_cons.mp rising).2
      have beyond := (List.pairwise_cons.mp others).1
      have hab := after b List.mem_cons_self
      -- where `low` and `high` are in the list
      have low_ : low = a ∨ low = b ∨ b.fromCoordinate < low.fromCoordinate ∧ b.toCoordinate ≤ low.toCoordinate := by
        rcases List.mem_cons.mp hl with rfl | hl
        · exact .inl rfl
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (beyond low hl))
      have high_ : high = a ∨ high = b ∨ b.fromCoordinate < high.fromCoordinate ∧ b.toCoordinate ≤ high.toCoordinate := by
        rcases List.mem_cons.mp hh with rfl | hh
        · exact .inl rfl
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact .inr (.inl rfl)
          · exact .inr (.inr (beyond high hh))
      unfold bend.go
      split
      next hv =>
        have inside : high ∈ b :: rest := by
          rcases List.mem_cons.mp hh with rfl | hh
          · omega
          · exact hh
        rcases List.mem_cons.mp hl with rfl | hl
        · rcases high_ with rfl | rfl | hi
          · omega
          · omega
          · have := ih others List.mem_cons_self inside (by omega) (by omega)
            omega
        · exact ih others hl inside h₁ h
      next hv =>
        split
        next => rcases low_ with rfl | rfl | _ <;> rcases high_ with rfl | rfl | _ <;> omega
        next =>
          split
          next => rcases low_ with rfl | rfl | _ <;> rcases high_ with rfl | rfl | _ <;> omega
          next hs =>
            have := roundedQuotient_mem (a := (value - a.fromCoordinate * 4) * (b.toCoordinate * 4 - a.toCoordinate * 4))
              (b := b.fromCoordinate * 4 - a.fromCoordinate * 4) (n := b.toCoordinate * 4 - a.toCoordinate * 4)
              (Int.mul_nonneg (by omega) (by omega)) (by omega)
              (by rw [Int.mul_comm]; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
            rcases low_ with rfl | rfl | _ <;> rcases high_ with rfl | rfl | _ <;> omega

/-- A value that is in one of the correspondences goes where that one says, if there is another one, too. -/
theorem bend.go_at {maps : List AxisValueMap} (rising : IsRising maps) {m : AxisValueMap} (hm : m ∈ maps) (h : 2 ≤ maps.length) :
    bend.go (· * 4) maps (m.fromCoordinate * 4) = m.toCoordinate * 4 := by
  induction maps with
  | nil => cases hm
  | cons a maps ih =>
    cases maps with
    | nil => simp at h
    | cons b rest =>
      have hab := (List.pairwise_cons.mp rising).1 b List.mem_cons_self
      have others := (List.pairwise_cons.mp rising).2
      have beyond := (List.pairwise_cons.mp others).1
      unfold bend.go
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rcases List.mem_cons.mp hm with rfl | hr
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · have := beyond m hr
          rw [ite_eq_left (by omega)]
          refine ih others hm ?_
          cases rest with
          | nil => cases hr
          | cons _ _ => simp

/-- "An 'avar' table does not affect the mapping of minimum, default, and maximum values to -1, 0 and 1", and what is between them
stays between them. -/
def KeepsSides (bend : List AxisValueMap → Int → Int) : Prop :=
  ∀ maps, bend maps (-0x10000) = -0x10000 ∧ bend maps 0 = 0 ∧ bend maps 0x10000 = 0x10000 ∧
    (∀ value, -0x10000 ≤ value → value ≤ 0 → -0x10000 ≤ bend maps value ∧ bend maps value ≤ 0) ∧
    ∀ value, 0 ≤ value → value ≤ 0x10000 → 0 ≤ bend maps value ∧ bend maps value ≤ 0x10000

/-- spec 064 FR3: `avar` keeps the default and the ends of an axis, and the sides of the default, whatever correspondences it has. So
the clamp to the range from -1 to 1 that the standard asks for after it changes nothing. -/
theorem bend_keepsSides : KeepsSides bend := by
  intro maps
  unfold bend
  dsimp only
  split
  next h =>
    have rising := inOrder_isRising maps
    have get (x : Int) (hx : x ∈ [(-0x4000 : Int), 0, 0x4000]) : ∃ m ∈ inOrder maps, m.fromCoordinate = x ∧ m.toCoordinate = x := by
      obtain ⟨m, hm, hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x hx)
      exact ⟨m, hm, by simpa using hp⟩
    obtain ⟨l, hl, l₁, l₂⟩ := get (-0x4000) (by simp)
    obtain ⟨m, hm, m₁, m₂⟩ := get 0 (by simp)
    obtain ⟨r, hr, r₁, r₂⟩ := get 0x4000 (by simp)
    have left (value : Int) (h₁ : -0x10000 ≤ value) (h₂ : value ≤ 0) :=
      bend.go_mem (value := value) rising hl hm (by omega) (by omega) (by omega)
    have many : 2 ≤ (inOrder maps).length := by
      match hi : inOrder maps with
      | [] => rw [hi] at hl; cases hl
      | [x] =>
        rw [hi] at hl hr
        cases List.mem_singleton.mp hl
        cases List.mem_singleton.mp hr
        omega
      | _ :: _ :: _ => simp
    have right (value : Int) (h₁ : 0 ≤ value) (h₂ : value ≤ 0x10000) :=
      bend.go_mem (value := value) rising hm hr (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, fun value h₁ h₂ => ?_, fun value h₁ h₂ => ?_⟩
    · have := bend.go_at rising hl many
      rw [l₁, l₂] at this
      exact this
    · have := left 0 (by omega) (by omega)
      have := right 0 (by omega) (by omega)
      omega
    · have := bend.go_at rising hr many
      rw [r₁, r₂] at this
      exact this
    · have := left value h₁ h₂; omega
    · have := right value h₁ h₂; omega
  next => exact ⟨rfl, rfl, rfl, fun _ h₁ h₂ => ⟨h₁, h₂⟩, fun _ h₁ h₂ => ⟨h₁, h₂⟩⟩

/-- spec 064 FR3: `bend_keepsSides` refuses to use a correspondence that goes back (spec 005 FR13): 0 to 0.5, and then 0 to 0. -/
theorem bend_out_of_order_is_wrong : ¬ KeepsSides (bend.go (· * 4)) :=
  fun h => absurd (h [⟨-0x4000, -0x4000⟩, ⟨0, 0x2000⟩, ⟨0, 0⟩, ⟨0x4000, 0x4000⟩]).2.1 (by decide +kernel)

/-- "Convert the final, normalized 16.16 coordinate value to 2.14 by this method: add 0x00000002, and sign-extend shift
to the right by 2." -/
def toF2Dot14 (x : Int) : Int := (x + 2) / 4

/-- The normalized coordinates of an instance, in 1/16384. `value` is what is asked for on each axis, by its place among
the axes: nothing is the default. -/
def normalizeEach (space : VariationSpace) (avar? : Option Avar) (value : Nat → Option Int) : Read (Array Int) :=
  (Array.range space.axes.size).mapM fun i => do
    let some value := value i | return 0
    let value := space.axes[i]!.normalize value
    match avar?.bind (·.axisSegmentMaps[i]?) with
    | some maps => return toF2Dot14 (clampNormalized (bend (← maps.axisValueMaps.toArray).toList value))
    | none => return toF2Dot14 value

/-- The normalized coordinates of an instance, for values by the tags of axes. The last value for a tag counts, and it is
for every axis that has the tag. -/
def normalize (space : VariationSpace) (avar? : Option Avar) (values : List (Tag × Int)) : Read (Array Int) :=
  normalizeEach space avar? fun i => (values.reverse.find? (·.1 = space.axes[i]!.axisTag)).map (·.2)

/-- The axis of the standard's example ("'avar' normalization example"). -/
def exampleAxis : VariationAxisRecord :=
  ⟨.of "wght", 100 * 0x10000, 400 * 0x10000, 900 * 0x10000, 0, 0⟩

/-- What `avar` has in that example, in 1/16384, rounded down. -/
def exampleMaps : List AxisValueMap :=
  [⟨-0x4000, -0x4000⟩, ⟨-0x3000, -0x2000⟩, ⟨0, 0⟩, ⟨6553, 6553⟩, ⟨9830, 14745⟩, ⟨0x4000, 0x4000⟩]

/-- spec 064 FR3: the standard's example. 250 is halfway from the default 400 to the lowest value 100, `avar` makes that
a third, and the ends and the default stay where they are. -/
theorem avar_example_of_the_standard :
    exampleAxis.normalize (250 * 0x10000) = -0x8000 ∧ bend exampleMaps (-0x8000) = -21845 ∧
    toF2Dot14 (bend exampleMaps (-0x8000)) = -5461 ∧
    bend exampleMaps 0x10000 = 0x10000 ∧ bend exampleMaps (-0x10000) = -0x10000 ∧ bend exampleMaps 0 = 0 ∧
    exampleAxis.normalize (10000 * 0x10000) = 0x10000 ∧ exampleAxis.normalize 0 = -0x10000 := by
  decide +kernel

end Fonts
