import Ecma.CharSet

/-!
# The Unicode Standard's algorithms

ECMA-262 takes case conversion (§22.1.3.28, §22.1.3.30), normalization (§22.1.3.15), case folding (§22.2.2.7.3) and the
properties of characters (§22.2.2.9) from the Unicode Standard. The data is a model's, since every version has more
characters; what is done with it is defined here (spec 012 FR6). References are to the Unicode Standard, chapter 3. A text
is a list of code points.
-/

namespace Ecma

/-- What the Unicode Character Database says. -/
structure Unicode where
  /-- Uppercase_Mapping(C) (§3.13): the full mapping without a condition, and the code point itself where there is none. -/
  upper : Nat → List Nat
  /-- Lowercase_Mapping(C) (§3.13), likewise. -/
  lower : Nat → List Nat
  /-- Whether a code point is cased (D135). -/
  isCased : Nat → Bool
  /-- Whether a code point is case-ignorable (D136). -/
  isCaseIgnorable : Nat → Bool
  /-- scf(C): the simple case folding of a code point (CaseFolding.txt, status C and S), and itself where there is none. -/
  fold : Nat → Nat
  /-- The other code points that `fold` takes to this one. -/
  foldSources : Nat → List Nat
  /-- The code points that `fold` changes. -/
  folded : Chars
  /-- The other code points whose uppercase is only this one. -/
  upperSources : Nat → List Nat
  /-- The decomposition mapping of a code point, and whether it is a compatibility mapping (UnicodeData.txt, field 5). -/
  decomposition : Nat → Option (Bool × List Nat)
  /-- The canonical combining class (D104). -/
  combiningClass : Nat → Nat
  /-- The primary composite with this canonical decomposition (D114), but for Hangul syllables. -/
  composite : Nat → Nat → Option Nat
  /-- The canonical name of a value of the property `General_Category`, `Script` or `Script_Extensions` (or `gc`, `sc`, `scx`),
  from the value or one of its aliases (PropertyValueAliases.txt). -/
  canonicalValue : (property value : Name) → Option Name
  /-- The code points that have a value, by its canonical name, for one of these three properties. -/
  withValue : (property value : Name) → Option Chars
  /-- The code points with a binary property, or the code points and the longer sequences with a property of strings (UTS
  #51). -/
  withProperty : (property : Name) → Option CharSet

namespace Unicode

variable (U : Unicode)

/-! ## Case conversion (§3.13) -/

/-- "any code point in general category “Space_Separator”" (§12.2, `<USP>`). -/
def spaceSeparators : Chars :=
  match U.withValue n%"General_Category" n%"Space_Separator" with
  | some s => s
  | none => []

/-- toUppercase(X): "Map each character C in X to Uppercase_Mapping(C)." -/
def toUppercase (text : List Nat) : List Nat := text.flatMap U.upper

/-- Whether zero or more case-ignorable characters and then a cased one come first. The expressions of Table 3-17 consume "as
many characters as possible, with no backup": a character that is both, as U+0345, is passed over. -/
def isNextToCased : List Nat → Bool
  | [] => false
  | c :: cs => match U.isCaseIgnorable c with
    | true => isNextToCased cs
    | false => U.isCased c

/-- toLowercase(X): "Map each character C in X to Lowercase_Mapping(C)", with the one context of SpecialCasing.txt that does not
depend on a language. Final_Sigma: "C is preceded by a sequence consisting of a cased letter and then zero or more
case-ignorable characters, and C is not followed by a sequence consisting of zero or more case-ignorable characters and then
a cased letter" (Table 3-17). `before` has what precedes the text, the last one first. -/
def lowercaseAfter : (before : List Nat) → List Nat → List Nat
  | _, [] => []
  | before, c :: rest =>
    match Nat.beq c 0x3A3 && U.isNextToCased before && !U.isNextToCased rest with
    | true => 0x3C2 :: lowercaseAfter (c :: before) rest
    | false => U.lower c ++ lowercaseAfter (c :: before) rest

/-- `lowercaseAfter` in a loop. -/
def lowercaseLoop : (done before : List Nat) → List Nat → List Nat
  | done, _, [] => done.reverse
  | done, before, c :: rest => match Nat.beq c 0x3A3 && U.isNextToCased before && !U.isNextToCased rest with
    | true => lowercaseLoop (0x3C2 :: done) (c :: before) rest
    | false => lowercaseLoop ((U.lower c).reverseAux done) (c :: before) rest

theorem lowercaseLoop_eq : ∀ rest done before : List Nat, U.lowercaseLoop done before rest = done.reverse ++ U.lowercaseAfter before rest
  | [], done, _ => by simp [lowercaseLoop, lowercaseAfter]
  | c :: rest, done, before => by
    rw [lowercaseLoop, lowercaseAfter]
    split <;> rw [lowercaseLoop_eq rest] <;> simp [List.reverseAux_eq]

def lowercaseByLoop (before rest : List Nat) : List Nat := U.lowercaseLoop [] before rest

@[csimp] theorem lowercaseAfter_eq : @lowercaseAfter = @lowercaseByLoop := by
  funext U before rest; rw [lowercaseByLoop, lowercaseLoop_eq]; rfl

/-- toLowercase(X) -/
def toLowercase (text : List Nat) : List Nat := U.lowercaseAfter [] text

/-! ## Normalization (§3.11, §3.12) -/

/-- The jamo of a precomposed Hangul syllable (Hangul Syllable Decomposition, §3.12). -/
def jamoOf (c : Nat) : Option (List Nat) :=
  match Nat.ble 0xAC00 c && Nat.ble c 0xD7A3 with
  | false => none
  | true =>
    let s := c - 0xAC00
    let lead := 0x1100 + Nat.div s 588
    let vowel := 0x1161 + Nat.div (Nat.mod s 588) 28
    match Nat.mod s 28 with
    | 0 => some [lead, vowel]
    | t => some [lead, vowel, 0x11A7 + t]

/-- The full decomposition of a code point: its mapping, applied until there is none (D65, D68). `depth` bounds how often. -/
def decompose (compatibility : Bool) : (depth : Nat) → Nat → List Nat
  | 0, c => [c]
  | depth + 1, c => match jamoOf c with
    | some jamo => jamo
    | none => match U.decomposition c with
      | none => [c]
      | some (isCompatibility, cs) => match isCompatibility && !compatibility with
        | true => [c]
        | false => cs.flatMap (decompose compatibility depth)

/-- A mark among those after a starter, which are in canonical order: after those with the same class. -/
def insertMark (k c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, c)]
  | (j, d) :: marks => match Nat.blt k j with
    | true => (k, c) :: (j, d) :: marks
    | false => (j, d) :: insertMark k c marks

/-- `insertMark` in a loop: a character can have any number of marks after it. -/
def insertMarkLoop (k c : Nat) : (done marks : List (Nat × Nat)) → List (Nat × Nat)
  | done, [] => ((k, c) :: done).reverse
  | done, (j, d) :: marks => match Nat.blt k j with
    | true => done.reverseAux ((k, c) :: (j, d) :: marks)
    | false => insertMarkLoop k c ((j, d) :: done) marks

theorem insertMarkLoop_eq (k c : Nat) : ∀ marks done : List (Nat × Nat), insertMarkLoop k c done marks = done.reverse ++ insertMark k c marks
  | [], done => by simp [insertMarkLoop, insertMark]
  | (j, d) :: marks, done => by
    rw [insertMarkLoop, insertMark]
    split
    · simp [List.reverseAux_eq]
    · rw [insertMarkLoop_eq k c marks]; simp

def insertMarkByLoop (k c : Nat) (marks : List (Nat × Nat)) : List (Nat × Nat) := insertMarkLoop k c [] marks

@[csimp] theorem insertMark_eq : @insertMark = @insertMarkByLoop := by
  funext k c marks; rw [insertMarkByLoop, insertMarkLoop_eq]; rfl

/-- Canonical Ordering Algorithm (D109): "exchange the positions of the characters in each Reorderable Pair until the sequence
contains no more Reorderable Pairs". Characters come with their combining classes; `marks` are those since the last
starter, in order. -/
def reorder : (marks : List (Nat × Nat)) → List Nat → List (Nat × Nat)
  | marks, [] => marks
  | marks, c :: cs => match U.combiningClass c with
    | 0 => marks ++ (0, c) :: reorder [] cs
    | k => reorder (insertMark k c marks) cs

/-- `reorder` in a loop. -/
def reorderLoop : (done marks : List (Nat × Nat)) → List Nat → List (Nat × Nat)
  | done, marks, [] => done.reverseAux marks
  | done, marks, c :: cs => match U.combiningClass c with
    | 0 => reorderLoop ((0, c) :: marks.reverseAux done) [] cs
    | k => reorderLoop done (insertMark k c marks) cs

theorem reorderLoop_eq : ∀ (cs : List Nat) (done marks : List (Nat × Nat)), U.reorderLoop done marks cs = done.reverse ++ U.reorder marks cs
  | [], done, marks => by simp [reorderLoop, reorder, List.reverseAux_eq]
  | c :: cs, done, marks => by
    rw [reorderLoop, reorder]
    split <;> rw [reorderLoop_eq cs] <;> simp [List.reverseAux_eq]

def reorderByLoop (marks : List (Nat × Nat)) (cs : List Nat) : List (Nat × Nat) := U.reorderLoop [] marks cs

@[csimp] theorem reorder_eq : @reorder = @reorderByLoop := by
  funext U marks cs; rw [reorderByLoop, reorderLoop_eq]; rfl

/-- The Primary Composite that is canonically equivalent to <L, C> (D114), with Hangul Syllable Composition (§3.12). -/
def compositeOf (l c : Nat) : Option Nat :=
  match Nat.ble 0x1100 l && Nat.ble l 0x1112 && Nat.ble 0x1161 c && Nat.ble c 0x1175 with
  | true => some (0xAC00 + ((l - 0x1100) * 21 + (c - 0x1161)) * 28)
  | false => match Nat.ble 0xAC00 l && Nat.ble l 0xD7A3 && Nat.beq (Nat.mod (l - 0xAC00) 28) 0 &&
      Nat.blt 0x11A7 c && Nat.ble c 0x11C2 with
    | true => some (l + (c - 0x11A7))
    | false => U.composite l c

/-- Canonical Composition Algorithm (D117) after the starter `l`: "If there is such an L, and C is not blocked from L, and there
exists a Primary Composite P which is canonically equivalent to the sequence <L, C>, then replace L by P in the sequence and
delete C". `passed` are the characters after `l` that stay, the last one first, and `last` is the class of the last one. C is
blocked when one of them has the class 0, or one that is not smaller than C's (D115); they are in order, so the last one
decides. -/
def composeAfter (l : Nat) : (passed : List Nat) → (last : Option Nat) → List (Nat × Nat) → List Nat
  | passed, _, [] => l :: passed.reverse
  | passed, last, (k, c) :: rest =>
    let isBlocked := match last with
      | none => false
      | some j => Nat.beq j 0 || Nat.ble k j
    match isBlocked, U.compositeOf l c with
    | false, some p => composeAfter p passed last rest
    | _, _ => match k with
      | 0 => l :: passed.reverse ++ composeAfter c [] none rest
      | k + 1 => composeAfter l (c :: passed) (some (k + 1)) rest

/-- `composeAfter` in a loop. -/
def composeLoop (l : Nat) : (done passed : List Nat) → (last : Option Nat) → List (Nat × Nat) → List Nat
  | done, passed, _, [] => done.reverseAux (l :: passed.reverse)
  | done, passed, last, (k, c) :: rest =>
    let isBlocked := match last with
      | none => false
      | some j => Nat.beq j 0 || Nat.ble k j
    match isBlocked, U.compositeOf l c with
    | false, some p => composeLoop p done passed last rest
    | _, _ => match k with
      | 0 => composeLoop c (passed ++ l :: done) [] none rest
      | k + 1 => composeLoop l done (c :: passed) (some (k + 1)) rest

theorem composeLoop_eq : ∀ (rest : List (Nat × Nat)) (l : Nat) (done passed : List Nat) (last : Option Nat),
    U.composeLoop l done passed last rest = done.reverse ++ U.composeAfter l passed last rest
  | [], l, done, passed, _ => by simp [composeLoop, composeAfter, List.reverseAux_eq]
  | (k, c) :: rest, l, done, passed, last => by
    unfold composeLoop composeAfter
    dsimp only
    split
    · exact composeLoop_eq rest ..
    · split <;> rw [composeLoop_eq rest] <;> simp

def composeByLoop (l : Nat) (passed : List Nat) (last : Option Nat) (rest : List (Nat × Nat)) : List Nat := U.composeLoop l [] passed last rest

@[csimp] theorem composeAfter_eq : @composeAfter = @composeByLoop := by
  funext U l passed last rest; rw [composeByLoop, composeLoop_eq]; rfl

/-- `composeAfter` from the first starter on. -/
def compose : List (Nat × Nat) → List Nat
  | [] => []
  | (0, c) :: rest => U.composeAfter c [] none rest
  | (_, c) :: rest => c :: compose rest

/-- `compose` in a loop: the marks before the first starter stay. -/
def composeAllLoop : (done : List Nat) → List (Nat × Nat) → List Nat
  | done, [] => done.reverse
  | done, (0, c) :: rest => done.reverseAux (U.composeAfter c [] none rest)
  | done, (_, c) :: rest => composeAllLoop (c :: done) rest

theorem composeAllLoop_eq : ∀ (rest : List (Nat × Nat)) (done : List Nat), U.composeAllLoop done rest = done.reverse ++ U.compose rest
  | [], done => by simp [composeAllLoop, compose]
  | (0, c) :: rest, done => by simp [composeAllLoop, compose, List.reverseAux_eq]
  | (k + 1, c) :: rest, done => by rw [composeAllLoop, compose, composeAllLoop_eq rest] <;> simp

def composeAllByLoop (rest : List (Nat × Nat)) : List Nat := U.composeAllLoop [] rest

@[csimp] theorem compose_eq : @compose = @composeAllByLoop := by
  funext U rest; rw [composeAllByLoop, composeAllLoop_eq]; rfl

/-- The normalization form of a text (D118 to D121): with compatibility mappings for NFKC and NFKD, composed for NFC and
NFKC. -/
def normalize (compatibility composed : Bool) (text : List Nat) : List Nat :=
  let marks := U.reorder [] (text.flatMap (U.decompose compatibility 32))
  match composed with
  | true => U.compose marks
  | false => marks.map (·.2)

end Unicode

end Ecma
