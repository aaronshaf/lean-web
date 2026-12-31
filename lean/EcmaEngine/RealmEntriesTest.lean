import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model

/-!
# An object of a new realm and its entry

How `RealmTest` holds an intrinsic object to its entry: its kind, its internal slots with the values, what it inherits from, and its properties. The kernel looks at 40 of the
objects at a time, in modules that are checked beside each other. -/

namespace EcmaEngine.RealmTest

open Ecma Ecma.Notation Ecma.Machine

/-! ## The step -/

/-- Creating a realm parses nothing. -/
def parser : ParserOps where
  parse goal _ _ _ := .error (.unsupported goal)

/-- A new realm of a program: the program and the agent, the Record in [[Intrinsics]], and the store. -/
structure Made (M : Model) where
  env : Env M
  realm : Ref
  intrinsics : Ref
  store : M.Store

/-- The step that creates the intrinsic objects, of an agent that has the well-known symbols. -/
def make (M : Model) (P : Notation.Program) : Option (Made M) :=
  let P : Machine.Program := lower { intrinsics := P.intrinsics, objects := P.objects, symbols := P.symbols } parser
  match createAgent P M 0 none M.empty with
  | (agent, σ) => match M.alloc σ n%"Realm Record" [] with
    | (realm, σ) => match M.alloc σ n%"Record" [] with
      | (is, σ) =>
        let E : Env M := { prog := P, callers := [], context := [], agent }
        match Realm.createIntrinsics E realm is σ with
        | .ok _ σ => some ⟨E, realm, is, σ⟩
        | .fail _ _ => none

/-! ## An object and its entry -/

variable {M : Model}

/-- Whether an entry is a function, and whether it is a constructor. -/
def isFunction (i : Intrinsic) : Bool := match i.kind with | .function _ => true | _ => false
def isConstructor (i : Intrinsic) : Bool := match i.kind with | .function f => f.constructor | _ => false

/-- Whether an object is of the kind of its entry. A function object is an ordinary object with a [[Call]] of its own (§10.3). -/
def isOfItsKind (R : Made M) (i : Intrinsic) (o : Ref) : Bool :=
  let has (m : Name) := hasInternalMethod R.env R.store m (.obj o)
  (match i.kind with
    | .exotic kind => isExotic R.env R.store kind (.obj o) && !isOrdinary R.env R.store o
    | .ordinary | .function _ => isOrdinary R.env R.store o) &&
  has n%"Call" == isFunction i && has n%"Construct" == isConstructor i

/-- Whether a value is what a literal of an entry says: a String with these code units, "the Number value for" the number, the object that [[Intrinsics]]
has under the name, the well-known symbol of the agent, or an enum. An entry has no other literals. -/
def isLiteral (R : Made M) (l : Lit) (v : Value M) : Bool :=
  match l, v with
  | .undefined, .undefined | .null, .null => true
  | .bool b, .bool b' => b == b'
  | .string s, .str t => M.strUnits t == s.units
  | .number .nan, .num x => decide (M.numView x = .nan)
  | .number (.infinity b), .num x => decide (M.numView x = if b then .negInf else .posInf)
  | .number .negativeZero, .num x => decide (M.numView x = .negZero)
  | .number (.rational n d), .num x => M.numIs x (M.numOf (Prim.ratio n d))
  | .intrinsic x, .obj o => match M.field R.store R.intrinsics x with | .obj o' => Nat.beq o o' | _ => false
  | .symbol x, .sym r => match M.field R.store R.env.agent x with | .sym r' => Nat.beq r r' | _ => false
  | .enum x, .enum y => Nat.beq x y
  | _, _ => false

mutual

/-- Whether a slot has what its entry says: a literal, a List, a Record with these fields in their order, or a Symbol of its own. For what a text leaves to the implementation, a Record that says by which name
it is asked: no answer is in an entry. -/
def isSlot (R : Made M) : SlotValue → Value M → Bool
  | .lit l, v => isLiteral R l v
  | .list items, .list r => areSlots R items (M.elems R.store r)
  | .record fields items, .record r => (M.fields R.store r).map (·.1) == fields && areSlots R items ((M.fields R.store r).map (·.2))
  | .newSymbol description, .sym r => match M.fields R.store r with
    | [(f, .str s)] => Nat.beq f n%"Description" && M.strUnits s == description.units
    | _ => false
  | .implementation name, .record r => match M.fields R.store r with
    | [(f, .enum x)] => Nat.beq f Prim.askedBy && Nat.beq x name
    | _ => false
  | _, _ => false

def areSlots (R : Made M) : List SlotValue → List (Value M) → Bool
  | [], [] => true
  | s :: items, v :: vs => isSlot R s v && areSlots R items vs
  | _, _ => false

end

/-- The internal methods that are an object's own, with their algorithms: all that §10.4 defines for its kind, or those of a built-in function object (§10.3), of which
[[Construct]] is there only for a constructor. The others are those of every ordinary object, and the machine takes them from there. -/
def methodsOf (R : Made M) (i : Intrinsic) : List (Name × Name) :=
  let of (kind : Name) := (R.env.prog.objects.find? kind).getD []
  match i.kind with
  | .ordinary => []
  | .function f => (of n%"built-in function object").filter fun m => f.constructor || !Nat.beq m.1 n%"Construct"
  | .exotic kind => of kind

/-- The internal slots that the entry of an object gives it, with what each has to be, and `own` where the machine keeps its internal methods: the slots that every object
has (§6.1.7.2), those of a built-in function object (§10.3), and those that the entry names. -/
def slotsOf (R : Made M) (i : Intrinsic) (own : List (Name × (Value M → Bool))) : List (Name × (Value M → Bool)) :=
  let function := match i.kind with
    | .function f => [(n%"InitialName", isLiteral R (.string f.name)), (n%"Realm", isSame (.record R.realm)), (n%"Async", isLiteral R (.bool f.async)),
        (n%"Behaviour", isSame (.alg f.alg))]
    | _ => []
  let isNoElements (v : Value M) : Bool := match v with | .list r => Nat.beq (M.length R.store r) 0 | _ => false
  [(n%"Prototype", isLiteral R ((i.prototype.map Lit.intrinsic).getD .null)), (n%"Extensible", isLiteral R (.bool i.extensible))] ++ function ++ own ++
    [(n%"PrivateElements", isNoElements)] ++ i.slots.map fun (f, s) => (f, isSlot R s)

/-- Whether an object has these internal slots and internal methods with these values, and no others. -/
def hasItsSlots (R : Made M) (i : Intrinsic) (o : Ref) : Bool :=
  agree (slotsOf R i ((methodsOf R i).map fun (m, a) => (m, isSame (.alg a)))) (M.fields R.store o)
where
  agree : List (Name × (Value M → Bool)) → List (Name × Value M) → Bool
    | [], [] => true
    | (f, is) :: ss, (g, v) :: vs => Nat.beq f g && is v && agree ss vs
    | _, _ => false

/-- The keys of the two properties that every built-in function has. -/
def lengthAndName : List PropKey := [.string u%"length", .string u%"name"]

def keyOf : PropertyDef → PropKey
  | .data k .. | .accessor k .. => k
  | .only _ _ p => keyOf p

/-- The properties that an object has by its entry and the profile: a function has a *"length"* and a *"name"* first, with the attributes that §18 gives
them unless the entry has them, too. -/
def propertiesOf (has : Name → Bool) (i : Intrinsic) : List PropertyDef :=
  let own := i.properties.filterMap (·.under has)
  match i.kind with
  | .function f =>
    let given : List PropertyDef := [.data (.string u%"length") (.lit (.number (.rational f.length 1))) false false true,
      .data (.string u%"name") (.lit (.string f.name)) false false true]
    (given.map fun p => (own.find? fun q => keyOf q == keyOf p).getD p) ++ own.filter fun p => !lengthAndName.contains (keyOf p)
  | _ => own

/-- Whether the own properties of an object are these, in this order, with their values and attributes. `isNew` says whether a value is a function that was
created for the property. -/
def hasProperties (R : Made M) (isNew : FunctionObject → Value M → Bool) (o : Ref) (ps : List PropertyDef) : Bool :=
  agree ps (M.propKeys R.store o)
where
  is (p : PropValue) (v : Value M) : Bool := match p with
    | .lit l => isLiteral R l v
    | .function f => isNew f v
    | .globalThis => false
  isAccessor (p : Option PropValue) (v : Value M) : Bool := match p with
    | some p => is p v && hasInternalMethod R.env R.store n%"Call" v
    | none => isLiteral R .undefined v
  isProperty (p : PropertyDef) (key : Key M.toSorts) : Bool := match p, M.prop R.store o key with
    | .data _ v w e c, some (.data v' w' e' c') => is v v'.val && w == w' && e == e' && c == c'
    | .accessor _ g s e c, some (.accessor g' s' e' c') => isAccessor g g'.val && isAccessor s s'.val && e == e' && c == c'
    | _, _ => false
  isKey (k : PropKey) (key : Key M.toSorts) : Bool := match k, key with
    | .string s, .str t => M.strUnits t == s.units
    | .symbol x, .sym r => isLiteral R (.symbol x) (.sym r)
    | _, _ => false
  agree : List PropertyDef → List (Key M.toSorts) → Bool
    | [], [] => true
    | p :: ps, k :: ks => isKey (keyOf p) k && isProperty p k && agree ps ks
    | _, _ => false

/-- What the entry of a function that is created for a property would be: its [[Prototype]] is %Function.prototype%, and it has no other properties than those that
every function has (§10.3, §18). -/
def entryOf (f : FunctionObject) : Intrinsic := { id := f.alg, clause := n%"", kind := .function f, prototype := some n%"Function.prototype" }

/-- Whether a value is such a function. Of its internal methods only [[Call]] and [[Construct]] are its own, so it is an ordinary object. -/
def isNew (R : Made M) (f : FunctionObject) : Value M → Bool
  | .obj o => hasItsSlots R (entryOf f) o && hasProperties R (fun _ _ => false) o (propertiesOf M.has (entryOf f))
  | _ => false

/-- The functions that are created for the properties of an object, as the object has them. -/
def newOnes (R : Made M) (o : Ref) (ps : List PropertyDef) : List Ref := ps.flatMap fun p => match (Prim.keyOf R.env R.store (keyOf p)).key? with
  | some key => match p, M.prop R.store o key with
    | .data _ (.function _) .., some (.data ⟨.obj f, _⟩ ..) => [f]
    | .accessor _ g s .., some (.accessor g' s' ..) => of g g'.val ++ of s s'.val
    | _, _ => []
  | none => []
where
  of : Option PropValue → Value M → List Ref
    | some (.function _), .obj f => [f]
    | _, _ => []

/-- Whether each number is greater than the one before it. -/
def isIncreasing : List Nat → Bool
  | a :: b :: rest => Nat.blt a b && isIncreasing (b :: rest)
  | _ => true

/-- The object of an entry in a realm. -/
def objectOf (R : Made M) (i : Intrinsic) : List Ref := match M.field R.store R.intrinsics i.id with
  | .obj o => [o]
  | _ => []

/-- Whether the object of an entry is what the entry says. -/
def isEntry (R : Made M) (i : Intrinsic) : Bool := match objectOf R i with
  | [o] => isOfItsKind R i o && hasItsSlots R i o && hasProperties R (isNew R) o (propertiesOf M.has i)
  | _ => false

/-- Whether no two of the objects of these entries and of the functions that are created for their properties are the same object: they come one after the other, as they are
created. -/
def areApart (R : Made M) (is : List Intrinsic) : Bool :=
  isIncreasing (is.flatMap (objectOf R) ++ is.flatMap fun i => (objectOf R i).flatMap fun o => newOnes R o (propertiesOf M.has i))

/-- Whether the intrinsic objects of a realm are what these entries say. -/
def isAs (R : Made M) (is : List Intrinsic) : Bool := is.all (isEntry R) && areApart R is

/-- Whether something holds of the realm of a program. -/
def inRealm (M : Model) (P : Notation.Program) (holds : Made M → Bool) : Bool := match make M P with
  | some R => holds R
  | none => false

/-- The entries of a program. -/
def entriesOf (P : Notation.Program) : List Intrinsic := P.intrinsics.toList.map (·.2)

/-- Whether every intrinsic object of a program is what its entry says. -/
def isAsItsData (M : Model) (P : Notation.Program) : Bool :=
  P.intrinsics.toList.all (fun (x, i) => Nat.beq x i.id) && inRealm M P fun R => isAs R (entriesOf P)

/-- The entries from the `40 * k`-th on, 40 of them. -/
def part (k : Nat) (P : Notation.Program) : List Intrinsic := ((entriesOf P).drop (40 * k)).take 40

/-- The kernel keeps what it computes for a theorem until the theorem is done, and all objects at once are more than 2 GB for stock Lean. So the entries are looked at in five
theorems, 40 in each. -/
theorem of_parts {M : Model} {P : Notation.Program} (hk : P.intrinsics.toList.all (fun (x, i) => Nat.beq x i.id) = true) (hn : (entriesOf P).length ≤ 200)
    (h0 : inRealm M P (fun R => (part 0 P).all (isEntry R)) = true) (h1 : inRealm M P (fun R => (part 1 P).all (isEntry R)) = true)
    (h2 : inRealm M P (fun R => (part 2 P).all (isEntry R)) = true) (h3 : inRealm M P (fun R => (part 3 P).all (isEntry R)) = true)
    (h4 : inRealm M P (fun R => (part 4 P).all (isEntry R)) = true)
    (ha : inRealm M P (fun R => areApart R (entriesOf P)) = true) : isAsItsData M P = true := by
  have he : entriesOf P = part 0 P ++ (part 1 P ++ (part 2 P ++ (part 3 P ++ part 4 P))) := by
    have h (l : List Intrinsic) (hl : l.length ≤ 200) : l = l.take 40 ++ ((l.drop 40).take 40 ++ ((l.drop 80).take 40 ++ ((l.drop 120).take 40 ++ (l.drop 160).take 40))) := by
      have (n : Nat) : (l.drop n).take 40 ++ l.drop (n + 40) = l.drop n := by rw [← List.drop_drop, List.take_append_drop]
      rw [List.take_of_length_le (l := l.drop 160) (by rw [List.length_drop]; omega), this 120, this 80, this 40, List.take_append_drop]
    exact h _ hn
  unfold isAsItsData
  rw [hk, Bool.true_and]
  unfold inRealm at *
  cases h : make M P with
  | none => rw [h] at h0; exact h0
  | some R =>
    rw [h] at h0 h1 h2 h3 h4 ha
    have hall : (entriesOf P).all (isEntry R) = true := by
      rw [he, List.all_append, List.all_append, List.all_append, List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨h0, Bool.and_eq_true_iff.mpr ⟨h1, Bool.and_eq_true_iff.mpr ⟨h2, Bool.and_eq_true_iff.mpr ⟨h3, h4⟩⟩⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨hall, ha⟩

end EcmaEngine.RealmTest
