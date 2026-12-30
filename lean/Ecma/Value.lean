import Ecma.CharSet
import Ecma.Math
import Ecma.ParseNode
import Ecma.Real
import Ecma.Notation.Utf16

/-!
# Values

What the algorithms of the specification compute with (§6): ECMAScript language values and
specification values, over the carriers a model chooses for Numbers, BigInts and Strings.

Values are first-order data (spec 011 FR13). A value with identity (§5.2.8: "each value with identity
is unique and therefore only equal to itself") is an address in the store: Objects, Symbols, Lists and
every kind of Record, Environment Records, Realm Records, execution contexts and Private Names
included. Completion Records are the exception: no algorithm changes one in place or compares two for
identity, so a Completion Record is its three fields.
-/

namespace Ecma

/-- An address in the store. -/
abbrev Ref := Nat

/-- The id of an algorithm: its name. -/
abbrev AlgId := Name

/-- The carriers a model chooses: how it represents what JavaScript programs hold. -/
structure Sorts where
  /-- The Number type (§6.1.6.1). -/
  Number : Type
  /-- The BigInt type (§6.1.6.2). -/
  BigInt : Type
  /-- The String type (§6.1.4). -/
  Str    : Type

/-- A value of the specification's algorithms (§6). -/
inductive Val (S : Sorts) where
  /-- *undefined* (§6.1.1) -/
  | undefined
  /-- *null* (§6.1.2) -/
  | null
  /-- *true* or *false* (§6.1.3) -/
  | bool (b : Bool)
  /-- A String (§6.1.4). -/
  | str (s : S.Str)
  /-- A Symbol (§6.1.5); its [[Description]] is in the store. -/
  | sym (r : Ref)
  /-- A Number (§6.1.6.1). -/
  | num (n : S.Number)
  /-- A BigInt (§6.1.6.2). -/
  | big (n : S.BigInt)
  /-- An Object (§6.1.7); its properties, internal slots and internal methods are in the store. -/
  | obj (r : Ref)
  /-- An extended mathematical value (§5.2.6). Code units and code points are their numeric values. -/
  | math (x : Math)
  /-- An enum, such as ~empty~ (§6.2.1). -/
  | enum (e : Name)
  /-- A List (§6.2.2). -/
  | list (r : Ref)
  /-- A Record (§6.2.2), an execution context (§9.4) or a Private Name (§6.2.12). -/
  | record (r : Ref)
  /-- A Completion Record (§6.2.4): its [[Type]], [[Value]] and [[Target]]. -/
  | completion (type : Name) (value target : Val S)
  /-- An Abstract Closure (§6.2.8): the algorithm that holds its steps, and the captured values, which
  are that algorithm's first parameters. -/
  | closure (alg : AlgId) (captured : List (Val S))
  /-- An algorithm, where the text passes one around: the behaviour of a built-in function, the
  definition of an internal method. -/
  | alg (a : AlgId)
  /-- A Parse Node (§5.1.4). `tree` is the address of the record of its source text. -/
  | node (tree : Ref) (n : ParseNode)
  /-- ECMAScript source text, "a sequence of Unicode code points" (§11.1), in its UTF-16 encoding. It
  is not a String. -/
  | text (s : S.Str)
  /-- A real number that is not computed, only approximated by a Number (§21.3). -/
  | real (x : RealTerm)
  /-- A CharSet (§22.2.2.1), "a mathematical set": it has no identity. -/
  | charSet (A : CharSet)
  /-- A List of `count` consecutive integers, from `first` on, upwards or `down`. The text makes one for a loop over the indices
  of an array, and there can be 2^53 - 1 of those (§23.1.3.12.1). No step changes such a List or compares it with another, so it
  is not in the store. -/
  | interval (first : Int) (count : Nat) (down : Bool)
  /-- An own property of an object ("Let _X_ be _O_'s own property whose key is _P_"). -/
  | prop (o : Ref) (key : Val S)
  /-- The elements a "For each" step has still to visit. Never the value of an alias. -/
  | rest (elements : List (Val S))
  /-- No value: an optional parameter that is not present, a field that is absent, a binding that is
  not initialized. -/
  | absent
deriving Inhabited

namespace Val

variable {S : Sorts}

section Eq
variable [DecidableEq S.Number] [DecidableEq S.BigInt] [DecidableEq S.Str]

mutual
/-- Whether two values are the same data. -/
def beq : Val S → Val S → Bool
  | undefined, undefined => true
  | null, null => true
  | bool a, bool b => a == b
  | str a, str b => decide (a = b)
  | sym a, sym b => Nat.beq a b
  | num a, num b => decide (a = b)
  | big a, big b => decide (a = b)
  | obj a, obj b => Nat.beq a b
  | math a, math b => decide (a = b)
  | enum a, enum b => Nat.beq a b
  | list a, list b => Nat.beq a b
  | record a, record b => Nat.beq a b
  | completion t v w, completion t' v' w' => Nat.beq t t' && beq v v' && beq w w'
  | closure a cs, closure b ds => Nat.beq a b && beqList cs ds
  | alg a, alg b => Nat.beq a b
  | node t n, node t' n' => Nat.beq t t' && decide (n = n')
  | text a, text b => decide (a = b)
  | real x, real y => decide (x = y)
  | charSet A, charSet B => decide (A = B)
  | interval a n d, interval b m e => decide (a = b) && Nat.beq n m && d == e
  | prop o k, prop o' k' => Nat.beq o o' && beq k k'
  | rest vs, rest ws => beqList vs ws
  | absent, absent => true
  | _, _ => false
/-- `beq` for lists of values. -/
def beqList : List (Val S) → List (Val S) → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqList as bs
  | _, _ => false
end

mutual
theorem beq_iff : ∀ a b : Val S, beq a b = true ↔ a = b
  | undefined, b => by cases b <;> simp [beq]
  | null, b => by cases b <;> simp [beq]
  | bool _, b => by cases b <;> simp [beq]
  | str _, b => by cases b <;> simp [beq]
  | sym _, b => by cases b <;> simp [beq]
  | num _, b => by cases b <;> simp [beq]
  | big _, b => by cases b <;> simp [beq]
  | obj _, b => by cases b <;> simp [beq]
  | math _, b => by cases b <;> simp [beq]
  | enum _, b => by cases b <;> simp [beq]
  | list _, b => by cases b <;> simp [beq]
  | record _, b => by cases b <;> simp [beq]
  | completion _ v w, b => by cases b <;> simp [beq, beq_iff v, beq_iff w, and_assoc]
  | closure _ cs, b => by cases b <;> simp [beq, beqList_iff cs]
  | alg _, b => by cases b <;> simp [beq]
  | node _ _, b => by cases b <;> simp [beq]
  | text _, b => by cases b <;> simp [beq]
  | real _, b => by cases b <;> simp [beq]
  | charSet _, b => by cases b <;> simp [beq]
  | interval _ _ _, b => by cases b <;> simp [beq, and_assoc]
  | prop _ k, b => by cases b <;> simp [beq, beq_iff k]
  | rest vs, b => by cases b <;> simp [beq, beqList_iff vs]
  | absent, b => by cases b <;> simp [beq]
theorem beqList_iff : ∀ as bs : List (Val S), beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [beqList]
  | a :: as, bs => by cases bs <;> simp [beqList, beq_iff a, beqList_iff as]
end

/-- spec 011 FR13: values have decidable equality. -/
instance : DecidableEq (Val S) := fun a b => decidable_of_iff _ (beq_iff a b)

end Eq

/-! ## Loops over a List -/

/-- The integer after `a` in an interval. -/
def after (down : Bool) (a : Int) : Int :=
  match down with
  | true => a - 1
  | false => a + 1

/-- The elements of an interval. -/
def integers (down : Bool) : (first : Int) → (count : Nat) → List (Val S)
  | _, 0 => []
  | a, n + 1 => math (.int a) :: integers down (after down a) n

/-- `integers` in a loop. -/
def integersLoop (down : Bool) : (done : List (Val S)) → (first : Int) → (count : Nat) → List (Val S)
  | done, _, 0 => done.reverse
  | done, a, n + 1 => integersLoop down (math (.int a) :: done) (after down a) n

theorem integersLoop_eq (down : Bool) : ∀ (n : Nat) (a : Int) (done : List (Val S)),
    integersLoop down done a n = done.reverse ++ integers down a n
  | 0, _, done => by simp [integersLoop, integers]
  | n + 1, a, done => by rw [integersLoop, integers, integersLoop_eq down n]; simp

def integersByLoop (down : Bool) (first : Int) (count : Nat) : List (Val S) := integersLoop down [] first count

@[csimp] theorem integers_eq : @integers = @integersByLoop := by
  funext S down first count; rw [integersByLoop, integersLoop_eq]; rfl

/-- What a "For each" step does with the elements it has still to visit: the next one and those after it, or *none* when there
are no more. -/
def visit : Val S → Option (Option (Val S × Val S))
  | rest (v :: vs) => some (some (v, rest vs))
  | rest [] => some none
  | interval a (n + 1) d => some (some (math (.int a), interval (after d a) n d))
  | interval _ 0 _ => some none
  | _ => none

/-- spec 011 FR2: a loop over an interval visits the elements that the List has, in their order. -/
theorem visit_interval (a : Int) (n : Nat) (d : Bool) :
    (visit (interval a n d : Val S) = some none ∧ integers (S := S) d a n = []) ∨
    ∃ v b m, visit (interval a n d) = some (some (v, interval b m d)) ∧ integers (S := S) d a n = v :: integers d b m := by
  cases n with
  | zero => exact .inl ⟨rfl, rfl⟩
  | succ n => exact .inr ⟨_, _, _, rfl, rfl⟩

/-- spec 011 FR2: "a List of the integers in the interval from" `a` "(inclusive) to" `a + n` "(exclusive), in ascending order". -/
theorem getElem?_integers : ∀ (n i : Nat) (a : Int),
    (integers false a n : List (Val S))[i]? = if i < n then some (math (.int (a + i))) else none
  | 0, i, a => by simp [integers]
  | n + 1, 0, a => by simp [integers]
  | n + 1, i + 1, a => by
    have h : a + 1 + (i : Int) = a + ((i + 1 : Nat) : Int) := by omega
    simp only [integers, List.getElem?_cons_succ, getElem?_integers n i, after, Nat.add_lt_add_iff_right, h]

theorem integers_append (d : Bool) : ∀ (n : Nat) (a : Int),
    (integers d a (n + 1) : List (Val S)) = integers d a n ++ [math (.int (match d with | true => a - n | false => a + n))]
  | 0, a => by cases d <;> simp [integers]
  | n + 1, a => by
    rw [integers, integers_append d n]
    cases d <;> simp only [integers, after, List.cons_append] <;> congr 5 <;> omega

/-- The same integers, the other way around: from the last one. -/
def reversed (a : Int) (n : Nat) (d : Bool) : Val S :=
  interval (match d with | true => a - n + 1 | false => a + n - 1) n (!d)

/-- spec 011 FR2: "in descending order". -/
theorem reverse_integers (d : Bool) : ∀ (n : Nat) (a : Int),
    (integers d a n : List (Val S)).reverse = integers (!d) (match d with | true => a - n + 1 | false => a + n - 1) n
  | 0, a => rfl
  | n + 1, a => by
    rw [integers_append, List.reverse_append, reverse_integers d n]
    cases d <;> simp only [Bool.not_true, Bool.not_false, integers, after, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.cons.injEq, math.injEq, Math.int.injEq] <;> refine ⟨by omega, ?_⟩ <;> congr 1 <;> omega

/-- `NormalCompletion(value)` (§6.2.4.1). -/
def normal (v : Val S) : Val S := completion n%"normal" v (enum n%"empty")

/-- `ThrowCompletion(value)` (§6.2.4.2). -/
def throw (v : Val S) : Val S := completion n%"throw" v (enum n%"empty")

/-- Whether a value is an ECMAScript language value (§6.1). -/
def isLanguageValue : Val S → Bool
  | undefined | null | bool _ | str _ | sym _ | num _ | big _ | obj _ => true
  | _ => false

end Val

/-- A value of the language (§6.1), which is what a property of an object and a variable of a program have. "Specification type values may be used to
describe intermediate results of ECMAScript expression evaluation but such values cannot be stored as properties of objects or values of ECMAScript
language variables" (§6.2): not a List, a Record, an enum or a mathematical value. -/
structure LanguageValue (S : Sorts) where
  val : Val S
  isLanguageValue : val.isLanguageValue = true

namespace LanguageValue
variable {S : Sorts}

def undefined : LanguageValue S := ⟨.undefined, rfl⟩
def str (s : S.Str) : LanguageValue S := ⟨.str s, rfl⟩
def num (x : S.Number) : LanguageValue S := ⟨.num x, rfl⟩

end LanguageValue

/-- The value as one of the language, if it is one. -/
@[inline] def Val.language? {S : Sorts} (v : Val S) : Option (LanguageValue S) :=
  match h : v.isLanguageValue with
  | true => some ⟨v, h⟩
  | false => none

theorem Val.language?_eq_some {S : Sorts} {v : Val S} {w : LanguageValue S} : v.language? = some w ↔ w.val = v := by
  obtain ⟨w, hw⟩ := w
  unfold Val.language?
  split
  · simp only [Option.some.injEq, LanguageValue.mk.injEq]; exact eq_comm
  · next h => simp only [reduceCtorEq, false_iff]; rintro rfl; rw [hw] at h; cases h

/-- A property key: "either a String or a Symbol" (§6.1.7). -/
inductive Key (S : Sorts) where
  | str (s : S.Str)
  | sym (r : Ref)

/-- The key as a value. -/
def Key.val {S : Sorts} : Key S → Val S
  | str s => .str s
  | sym r => .sym r

/-- The key a value is, if it is one. -/
def Val.key? {S : Sorts} : Val S → Option (Key S)
  | .str s => some (.str s)
  | .sym r => some (.sym r)
  | _ => none

/-- An own property of an object: the attributes of a data property or of an accessor property
(§6.1.7.1). -/
inductive Property (S : Sorts) where
  | data (value : LanguageValue S) (writable enumerable configurable : Bool)
  | accessor (get set : LanguageValue S) (enumerable configurable : Bool)

/-- A binding of a Declarative Environment Record (§9.1.1.1), or of a Module one (§9.1.1.5). -/
inductive Binding (S : Sorts) where
  /-- A binding with its value and what the steps that create it record: whether it is mutable, whether it is a strict binding, whether
  it may be deleted. -/
  | direct (value : LanguageValue S) (mutable strict deletable : Bool)
  /-- The same before it is initialized: it has no value. -/
  | uninitialized (mutable strict deletable : Bool)
  /-- "an immutable indirect binding … that references _M_ and _N2_ as its target binding"
  (§9.1.1.5.5, CreateImportBinding). -/
  | indirect (module : Val S) (name : S.Str)

/-- One activation of an algorithm: which one, which instruction is next, its aliases, and the local of
the caller that receives its result. A `resumed` frame marks where the evaluation of a suspended
execution context was resumed (§9.4): the frames above it belong to that context. -/
inductive Frame (S : Sorts) where
  | alg (id : AlgId) (pc : Nat) (locals : Array (Val S)) (dst : Nat)
  | resumed (context : Ref) (dst : Nat)

section Eq
variable {S : Sorts} [DecidableEq S.Number] [DecidableEq S.BigInt] [DecidableEq S.Str]

instance : DecidableEq (Key S)
  | .str a, .str b => decidable_of_iff (a = b) (by simp)
  | .sym a, .sym b => decidable_of_iff (a = b) (by simp)
  | .str _, .sym _ => isFalse (by simp)
  | .sym _, .str _ => isFalse (by simp)

instance : DecidableEq (LanguageValue S)
  | ⟨v, _⟩, ⟨w, _⟩ => decidable_of_iff (v = w) (by simp)

instance : DecidableEq (Property S)
  | .data v w e c, .data v' w' e' c' =>
    decidable_of_iff (v = v' ∧ w = w' ∧ e = e' ∧ c = c') (by simp)
  | .accessor g s e c, .accessor g' s' e' c' =>
    decidable_of_iff (g = g' ∧ s = s' ∧ e = e' ∧ c = c') (by simp)
  | .data .., .accessor .. => isFalse (by simp)
  | .accessor .., .data .. => isFalse (by simp)

instance : DecidableEq (Binding S)
  | .direct v m s d, .direct v' m' s' d' =>
    decidable_of_iff (v = v' ∧ m = m' ∧ s = s' ∧ d = d') (by simp)
  | .uninitialized m s d, .uninitialized m' s' d' => decidable_of_iff (m = m' ∧ s = s' ∧ d = d') (by simp)
  | .indirect m n, .indirect m' n' => decidable_of_iff (m = m' ∧ n = n') (by simp)
  | .direct .., .uninitialized .. | .direct .., .indirect .. => isFalse (by simp)
  | .uninitialized .., .direct .. | .uninitialized .., .indirect .. => isFalse (by simp)
  | .indirect .., .direct .. | .indirect .., .uninitialized .. => isFalse (by simp)

instance : DecidableEq (Frame S)
  | .alg i p l d, .alg i' p' l' d' =>
    decidable_of_iff (i = i' ∧ p = p' ∧ l = l' ∧ d = d') (by simp)
  | .resumed c d, .resumed c' d' => decidable_of_iff (c = c' ∧ d = d') (by simp)
  | .alg .., .resumed .. => isFalse (by simp)
  | .resumed .., .alg .. => isFalse (by simp)

end Eq

end Ecma
