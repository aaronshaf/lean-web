import EcmaEngine.Trie

/-!
# The elements of a List in the exact model

The first elements are in blocks of 32, which are the values of a trie, and the last ones, fewer than 32, in an array. A List that begins with
all elements of another one shares its blocks. So "the list-concatenation of" a List and a few more elements (§6.2.2) takes the time and the
memory of these few, however long the List is: the rules of the grammar for lists make a new one for each of their members.

Reading and writing one element take a number of steps that grows with the logarithm of its index. For the Lists with fewer than 32 elements,
which are nearly all, this is an array.
-/

namespace EcmaEngine

/-- Blocks of 32 elements. -/
inductive Blocks (α : Type) where
  | none
  /-- `count` of them, by number. What lies at `count` and beyond is not part of the row. -/
  | some (count : Nat) (full : Trie (Vector α 32))
deriving DecidableEq

/-- Elements, by index. -/
structure Row (α : Type) where
  before : Blocks α := .none
  /-- The elements after the blocks. -/
  last : Array α := #[]
deriving DecidableEq

namespace Row

variable {α : Type} [Inhabited α]

/-- How many blocks there are. -/
def blocks (r : Row α) : Nat :=
  match r.before with
  | .none => 0
  | .some n _ => n

def full (r : Row α) : Trie (Vector α 32) :=
  match r.before with
  | .none => .leaf
  | .some _ t => t

/-- The block with a number. One that isn't there counts as 32 times the same value, so every row has as many elements as `size` says. -/
def block (r : Row α) (i : Nat) : Vector α 32 :=
  match r.full.get? i with
  | some b => b
  | none => Vector.replicate 32 default

/-- The elements of the first `n` blocks, in front of `rest`. -/
def blocksOnto (r : Row α) : (n : Nat) → (rest : List α) → List α
  | 0, rest => rest
  | n + 1, rest => blocksOnto r n ((r.block n).toList ++ rest)

/-- The elements, in order. -/
def toList (r : Row α) : List α := r.blocksOnto r.blocks r.last.toList

/-- `f` on the elements, one after the other: of the blocks, the last one first. -/
@[specialize] def foldl {β : Type} (f : β → α → β) (b : β) (r : Row α) : β :=
  let rec blocks (b : β) : (n : Nat) → β
    | 0 => b
    | n + 1 => blocks ((r.block n).toArray.foldl f b) n
  r.last.foldl f (blocks b r.blocks)

/-- How many elements there are. -/
def size (r : Row α) : Nat := 32 * r.blocks + r.last.size

/-- The element at an index; `none` beyond the last. -/
def get? (r : Row α) (i : Nat) : Option α :=
  match Nat.blt i (32 * r.blocks) with
  | true => (r.block (Nat.div i 32))[Nat.mod i 32]?
  | false => r.last[i - 32 * r.blocks]?

/-- One element more, at the end. -/
def push (r : Row α) (a : α) : Row α :=
  let last := r.last.push a
  if h : last.size = 32 then { before := .some (r.blocks + 1) (r.full.insert ⟨last, h⟩ r.blocks) }
  else { r with last }

/-- Some elements more, at the end. -/
def pushAll (r : Row α) : List α → Row α
  | [] => r
  | a :: as => pushAll (r.push a) as

/-- The row with these elements. -/
def ofList (as : List α) : Row α := pushAll {} as

/-- The row with another element at an index, if there is one. -/
def set (r : Row α) (i : Nat) (a : α) : Row α :=
  match Nat.blt i (32 * r.blocks) with
  | true => 
    { r with before := .some r.blocks (r.full.insert ((r.block (Nat.div i 32)).setIfInBounds (Nat.mod i 32) a) (Nat.div i 32)) }
  | false => { r with last := r.last.setIfInBounds (i - 32 * r.blocks) a }

/-! ## What they give -/

theorem blocksOnto_eq (r : Row α) : ∀ (n : Nat) (rest : List α), r.blocksOnto n rest = r.blocksOnto n [] ++ rest
  | 0, _ => rfl
  | n + 1, rest => by
    unfold blocksOnto
    rw [blocksOnto_eq r n, blocksOnto_eq r n (_ ++ []), List.append_nil, List.append_assoc]

/-- One block more is behind the others. -/
theorem blocksOnto_succ (r : Row α) (n : Nat) : r.blocksOnto (n + 1) [] = r.blocksOnto n [] ++ (r.block n).toList := by
  show r.blocksOnto n ((r.block n).toList ++ []) = _
  rw [blocksOnto_eq, List.append_nil]

theorem blocksOnto_congr {r s : Row α} : ∀ {n : Nat}, (∀ i, i < n → r.block i = s.block i) → r.blocksOnto n [] = s.blocksOnto n []
  | 0, _ => rfl
  | n + 1, h => by
    rw [blocksOnto_succ, blocksOnto_succ, h n (Nat.lt_succ_self n), blocksOnto_congr fun i hi => h i (by omega)]

theorem toList_eq (r : Row α) : r.toList = r.blocksOnto r.blocks [] ++ r.last.toList := blocksOnto_eq ..

theorem length_blocksOnto (r : Row α) : ∀ n, (r.blocksOnto n []).length = 32 * n
  | 0 => rfl
  | n + 1 => by
    rw [blocksOnto_succ, List.length_append, length_blocksOnto r n, Vector.length_toList]; omega

theorem length_toList (r : Row α) : r.toList.length = r.size := by
  rw [toList_eq, List.length_append, length_blocksOnto, Array.length_toList]; rfl

theorem getElem?_blocksOnto (r : Row α) : ∀ (n i : Nat), i < 32 * n → (r.blocksOnto n [])[i]? = (r.block (i / 32))[i % 32]?
  | 0, i, h => by omega
  | n + 1, i, h => by
    rw [blocksOnto_succ]
    by_cases hi : i < 32 * n
    · rw [List.getElem?_append_left (by rw [length_blocksOnto]; exact hi), getElem?_blocksOnto r n i hi]
    · rw [List.getElem?_append_right (by rw [length_blocksOnto]; omega), length_blocksOnto,
        show i / 32 = n by omega, show i % 32 = i - 32 * n by omega]
      simp

theorem get?_eq (r : Row α) (i : Nat) : r.get? i = r.toList[i]? := by
  unfold get?
  rw [toList_eq]
  by_cases h : i < 32 * r.blocks
  · rw [show Nat.blt i (32 * r.blocks) = true by rw [Nat.blt_eq]; exact h,
      List.getElem?_append_left (by rw [length_blocksOnto]; exact h), getElem?_blocksOnto r _ _ h]
    rfl
  · rw [show Nat.blt i (32 * r.blocks) = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h,
      List.getElem?_append_right (by rw [length_blocksOnto]; omega), length_blocksOnto]
    simp

theorem block_insert (r : Row α) (b : Vector α 32) (k i n : Nat) (last : Array α) :
    ({ before := .some n (r.full.insert b k), last } : Row α).block i = if i = k then b else r.block i := by
  show (match (r.full.insert b k).get? i with | some b => b | none => Vector.replicate 32 default) =
    if i = k then b else match r.full.get? i with | some b => b | none => Vector.replicate 32 default
  rw [Trie.get?_insert]
  by_cases h : i = k
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem toList_push (r : Row α) (a : α) : (r.push a).toList = r.toList ++ [a] := by
  unfold push
  simp only
  split
  · next h =>
    rw [toList_eq, toList_eq]
    show blocksOnto _ (r.blocks + 1) [] ++ [] = _
    rw [List.append_nil, blocksOnto_succ, block_insert, ite_eq_left rfl, blocksOnto_congr (s := r) fun i hi => by
      rw [block_insert, ite_eq_right (by omega)], List.append_assoc]
    congr 1
    show (r.last.push a).toList = _
    simp
  · next h =>
    rw [toList_eq, toList_eq, List.append_assoc]
    show blocksOnto { r with last := _ } r.blocks [] ++ (r.last.push a).toList = _
    rw [blocksOnto_congr (r := { r with last := r.last.push a }) (s := r) fun _ _ => rfl]
    simp

theorem toList_pushAll : ∀ (as : List α) (r : Row α), (r.pushAll as).toList = r.toList ++ as
  | [], r => (List.append_nil _).symm
  | a :: as, r => by
    show (pushAll (r.push a) as).toList = _
    rw [toList_pushAll as, toList_push, List.append_assoc]; rfl

theorem toList_ofList (as : List α) : (ofList as).toList = as := (toList_pushAll as {}).trans (List.nil_append _)

theorem get?_of (r : Row α) (i : Nat) :
    r.get? i = if i < 32 * r.blocks then (r.block (i / 32))[i % 32]? else r.last[i - 32 * r.blocks]? := by
  unfold get?
  by_cases h : i < 32 * r.blocks
  · rw [show Nat.blt i (32 * r.blocks) = true by rw [Nat.blt_eq]; exact h, ite_eq_left h]; rfl
  · rw [show Nat.blt i (32 * r.blocks) = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h, ite_eq_right h]

theorem get?_set (r : Row α) (i j : Nat) (a : α) :
    (r.set i a).get? j = if i = j then if i < r.size then some a else none else r.get? j := by
  unfold set size
  by_cases h : i < 32 * r.blocks
  · rw [show Nat.blt i (32 * r.blocks) = true by rw [Nat.blt_eq]; exact h]
    show ({ r with before := .some r.blocks _ } : Row α).get? j = _
    rw [get?_of, get?_of]
    show (if j < 32 * r.blocks then _ else r.last[j - 32 * r.blocks]?) = _
    by_cases hj : j < 32 * r.blocks
    · rw [ite_eq_left hj, ite_eq_left hj, block_insert]
      show (if j / 32 = i / 32 then _ else _)[j % 32]? = _
      by_cases hd : j / 32 = i / 32
      · rw [ite_eq_left hd]
        show ((r.block (i / 32)).setIfInBounds (i % 32) a)[j % 32]? = _
        rw [Vector.getElem?_setIfInBounds]
        by_cases he : i = j
        · subst he
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (Nat.mod_lt _ (by decide)), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right he, hd]
      · rw [ite_eq_right hd, ite_eq_right (by intro h; subst h; exact hd rfl)]
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right (by omega)]
  · rw [show Nat.blt i (32 * r.blocks) = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h]
    show ({ r with last := r.last.setIfInBounds (i - 32 * r.blocks) a } : Row α).get? j = _
    rw [get?_of, get?_of]
    show (if j < 32 * r.blocks then (r.block (j / 32))[j % 32]? else (r.last.setIfInBounds (i - 32 * r.blocks) a)[j - 32 * r.blocks]?) = _
    by_cases hj : j < 32 * r.blocks
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega)]
    · rw [ite_eq_right hj, ite_eq_right hj, Array.getElem?_setIfInBounds]
      by_cases he : i = j
      · subst he
        rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases hs : i < 32 * r.blocks + r.last.size
        · rw [ite_eq_left hs, ite_eq_left (by omega)]
        · rw [ite_eq_right hs, ite_eq_right (by omega)]
      · rw [ite_eq_right he, ite_eq_right (by omega)]

theorem toList_set (r : Row α) (i : Nat) (a : α) : (r.set i a).toList = r.toList.set i a := by
  apply List.ext_getElem?
  intro j
  rw [← get?_eq, List.getElem?_set, ← get?_eq, length_toList, get?_set]

/-- spec 011 FR3: 100 elements, one after the other and all at once, make the same row, and one of them is replaced. -/
example : let r : Row Nat := ofList (List.range 100); r.blocks = 3 ∧ r.last.size = 4 ∧ r.toList = List.range 100 ∧ r.get? 70 = some 70 ∧
    r.get? 99 = some 99 ∧ r.get? 100 = none ∧ (r.set 33 7).toList = (List.range 100).set 33 7 ∧ (ofList (List.range 99)).push 99 = r := by
  decide +kernel

end Row

end EcmaEngine
