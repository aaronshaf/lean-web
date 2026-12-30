import Unicode.Collation.Marks

/-!
# Sort keys and the comparison of texts

UTS #10, §4 (variable weighting) and steps 3 and 4 of the algorithm (§7.3, §7.4). A sort key is a list of numbers, and two
texts are compared by theirs.
-/

namespace Unicode.Collation

/-! ## Variable weighting (§4) -/

/-- What is done with the elements that the table calls variable: those of spaces, punctuation and most symbols. -/
inductive VariableWeighting where
  /-- They count like all others. -/
  | nonIgnorable
  /-- They and the ignorable ones behind them count for nothing. -/
  | blanked
  /-- They count at the fourth level only. -/
  | shifted
  /-- The same, without the fourth weights of the others at the end of a key. Only 17.0.0 and versions before have it. -/
  | shiftTrimmed
deriving Repr, DecidableEq, Inhabited

/-- The four weights of an element (UTS10-D4 to UTS10-D7). A weight of 0 is ignored (UTS10-D8). -/
structure Weights where
  primary : Nat
  secondary : Nat
  tertiary : Nat
  quaternary : Nat
deriving Repr, DecidableEq, Inhabited

/-- The weight of a level (UTS10-D3). -/
def Weights.at (w : Weights) : (level : Nat) → Nat
  | 1 => w.primary
  | 2 => w.secondary
  | 3 => w.tertiary
  | 4 => w.quaternary
  | _ => 0

/-- The highest weight there is, and the fourth one of every element that is not shifted. -/
def highest : Nat := 0xFFFF

/-- S2.3: the elements with their weights by a setting. `isAfterVariable` is whether the last element that was not ignorable
was a variable one; then the ignorable ones that follow go with it. The second element of a character with derived weights has
no fourth one, like no other but the first (§10.1.3). -/
def weightsFrom (setting : VariableWeighting) : (isAfterVariable : Bool) → List CollationElement → List Weights
  | _, [] => []
  | isAfterVariable, e :: rest => match setting with
    | .nonIgnorable => ⟨e.primary, e.secondary, e.tertiary, 0⟩ :: weightsFrom setting false rest
    | _ => match e.primary, e.isVariable, isAfterVariable with
      -- Table 11, from the first row on.
      | 0, _, true => ⟨0, 0, 0, 0⟩ :: weightsFrom setting true rest
      | 0, _, false =>
        ⟨0, e.secondary, e.tertiary, if e.secondary = 0 ∧ e.tertiary = 0 then 0 else highest⟩ :: weightsFrom setting false rest
      | primary, true, _ => ⟨0, 0, 0, primary⟩ :: weightsFrom setting true rest
      | primary, false, _ =>
        ⟨primary, e.secondary, e.tertiary, if e.tertiary = 0 then 0 else highest⟩ :: weightsFrom setting false rest

/-- How many levels the elements have: there is no fourth weight where nothing is shifted. -/
def VariableWeighting.levels : VariableWeighting → Nat
  | .nonIgnorable | .blanked => 3
  | .shifted | .shiftTrimmed => 4

/-! ## Sort keys (step 3) -/

/-- What of the comparison can be set. -/
structure Settings where
  variables : VariableWeighting := .shifted
  /-- How many levels count, as far as the elements have them. -/
  strength : Nat := 3
  /-- The levels whose weights are taken from the end of a text to its beginning (UTS10-D46). -/
  backwards : List Nat := []
  /-- Whether texts with the same weights are compared by their code points (S3.10). -/
  isIdentical : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- S3.4 and S3.5: the weights of a level that are not 0. -/
def forwardWeights (level : Nat) (weights : List Weights) : List Nat := (weights.map (·.at level)).filter (!Nat.beq · 0)

/-- S3.7 to S3.9: the same in the opposite order. Where the version parts a text into segments, their order stays, and between
two of them is the weight of what parts them. `found` has the weights of the segment so far, the last one first. -/
def backwardWeights (level : Nat) (separator : Option Nat) (found : List Nat) : List Weights → List Nat
  | [] => found
  | w :: rest =>
    let own := match w.at level with
      | 0 => []
      | weight => [weight]
    if separator = some w.primary then found ++ own ++ backwardWeights level separator [] rest
    else backwardWeights level separator (own ++ found) rest

/-- What a code point counts at the level that is about the text itself. U+FFFE has the lowest weight there since 18.0.0
(§10.1.5). -/
def identicalWeight (separator : Option Nat) (c : Nat) : Nat := match separator, c with
  | some _, 0xFFFE => 1
  | _, c => c + 2

/-- The end of a list without the highest weights. -/
def trimmed (weights : List Nat) : List Nat := (weights.reverse.dropWhile (Nat.beq highest)).reverse

/-- S3.3 to S3.9: the weights of a level in the order that a setting asks for. -/
def orderedWeights (t : ElementTable) (s : Settings) (weights : List Weights) (level : Nat) : List Nat :=
  match s.backwards.contains level with
  | true => backwardWeights level t.separator [] weights
  | false => forwardWeights level weights

/-- The weights of a level, as a key has them. -/
def levelKey (t : ElementTable) (s : Settings) (weights : List Weights) (level : Nat) : List Nat :=
  if s.variables = .shiftTrimmed ∧ level = 4 then trimmed (orderedWeights t s weights level) else orderedWeights t s weights level

/-- What a sort key has at each level (S3.1 to S3.10): the weights, and at last the text itself where it counts. -/
def keyLevels (t : ElementTable) (s : Settings) (text : List Nat) : List (List Nat) :=
  let weights := weightsFrom s.variables false (t.elements text)
  (List.range (min s.strength s.variables.levels)).map (fun i => levelKey t s weights (i + 1)) ++ match s.isIdentical with
    | true => [(t.db.normalize .nfd text).map (identicalWeight t.separator)]
    | false => []

/-- The sort key of a text (UTS10-D36): what is at each level, with a 0 between two of them (UTS10-D37, S3.2) and in front of
the text itself. S3.10 has none there; `Unicode.CollationTest.text_without_a_separator` shows why one is needed. -/
def sortKey (t : ElementTable) (s : Settings) (text : List Nat) : List Nat := [0].intercalate (keyLevels t s text)

/-! ## Comparison (step 4) -/

/-- A way to compare texts: a table and settings. -/
structure Collator where
  table : ElementTable
  settings : Settings := {}

/-- Which of two texts comes first, or whether they are equal for this collator. -/
def Collator.compare (c : Collator) (a b : List Nat) : Ordering :=
  Ord.compare (sortKey c.table c.settings a) (sortKey c.table c.settings b)

/-- Whether a text comes before another one or is equal to it. -/
def Collator.le (c : Collator) (a b : List Nat) : Bool := (c.compare a b).isLE

end Unicode.Collation
