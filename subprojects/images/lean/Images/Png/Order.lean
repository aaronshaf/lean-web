/-!
# Where chunks may stand

What the rules of the text mean that say in which order the chunks of a datastream stand, and how many there may be of each type
(PNG 3 §5.6). The rules themselves are generated from its table 7 (`Images.Gen.Png.Order`).
-/

namespace Images.Png

variable {T : Type} [DecidableEq T]

/-- What a rule says of the places of the chunks of one type. The types are those of all chunks of a datastream in their order, `none` for one
that the text does not define. -/
inductive Constraint (T : Type) where
  /-- "Shall be first" -/
  | first
  /-- "Shall be last" -/
  | last
  /-- "Multiple IDAT chunks shall be consecutive" -/
  | consecutive
  /-- "Before PLTE and IDAT": before every chunk of these types. -/
  | before (others : List T)
  /-- "After PLTE": after every chunk of these types. -/
  | after (others : List T)
  /-- "One may occur before IDAT; all others shall be after IDAT" -/
  | atMostOneBefore (other : T)
  /-- "If the iCCP chunk is present, the sRGB chunk should not be present." -/
  | notWith (other : T)
deriving Repr, DecidableEq

/-- The other type that a constraint is about, or several. -/
def Constraint.others : Constraint T → List T
  | .before others | .after others => others
  | .atMostOneBefore other | .notWith other => [other]
  | .first | .last | .consecutive => []

/-- Whether a constraint is only recommended: that is the one with "should", and all others are "shall". -/
def Constraint.isAdvice : Constraint T → Bool
  | .notWith _ => true
  | _ => false

/-- What the text says of the chunks of one type. -/
structure Rule (T : Type) where
  chunkType : T
  /-- Whether there has to be one: the critical ones "shall appear in this order, except PLTE is optional". -/
  required : Bool
  /-- Whether there may be several: "Multiple allowed". -/
  multiple : Bool
  constraints : List (Constraint T)
deriving Repr, DecidableEq

/-- Whether the chunks of a type stand where a constraint has them. -/
def Constraint.holds (own : T) (types : List (Option T)) : Constraint T → Bool
  | .first => !(types.drop 1).contains (some own)
  | .last => !types.dropLast.contains (some own)
  | .consecutive => !((types.dropWhile (· != some own)).dropWhile (· == some own)).contains (some own)
  | .before others => !(types.dropWhile fun one => !one.any others.contains).contains (some own)
  | .after others => !(types.dropWhile (· != some own)).any fun one => one.any others.contains
  | .atMostOneBefore other => (types.takeWhile (· != some other)).count (some own) ≤ 1
  | .notWith other => !(types.contains (some own) && types.contains (some other))

/-- Whether the first chunks of a datastream are as a rule has to have them. What is required can still come. -/
def Rule.holdsSoFar (rule : Rule T) (types : List (Option T)) : Bool :=
  (rule.multiple || types.count (some rule.chunkType) ≤ 1) &&
    rule.constraints.all fun constraint => constraint.isAdvice || constraint.holds rule.chunkType types

/-- Whether the chunks of a datastream are as a rule has to have them. What it only recommends is `Rule.isHeeded`. -/
def Rule.holds (rule : Rule T) (types : List (Option T)) : Bool :=
  (!rule.required || types.contains (some rule.chunkType)) && rule.holdsSoFar types

/-- Whether they are as it recommends, too. -/
def Rule.isHeeded (rule : Rule T) (types : List (Option T)) : Bool :=
  rule.constraints.all fun constraint => !constraint.isAdvice || constraint.holds rule.chunkType types

/-- The types whose rules the chunks of a datastream break, by the types of all of its chunks in their order. -/
def broken (rules : List (Rule T)) (types : List (Option T)) : List T :=
  (rules.filter fun rule => !rule.holds types).map (·.chunkType)

/-- The types whose advice they do not follow. Such a datastream is as valid as any other. -/
def unheeded (rules : List (Rule T)) (types : List (Option T)) : List T :=
  (rules.filter fun rule => !rule.isHeeded types).map (·.chunkType)

end Images.Png
