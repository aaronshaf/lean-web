import Ecma.Laws
import Ecma.Refs

/-!
# Garbage

"At any time, if a set of objects and/or symbols _S_ is not live, an ECMAScript implementation may perform the following steps
atomically" (§9.9.3): the WeakRefs that refer to one of them, the cells of FinalizationRegistries, and the entries of WeakMaps and
WeakSets lose it. "Liveness as defined here is undecidable. In practice, engines use conservative approximations such as
reachability" (§9.9.2). So does this: a set may be taken when nothing in it can be reached from what a run still uses, other than
through the places that do not keep their values alive: "keys in a WeakMap, members of a WeakSet, as well as the [[WeakRefTarget]]
and [[UnregisterToken]] fields of a FinalizationRegistry Cell record".

`Alive` says what is reached, and `reached` finds it (`reached_iff`). `together` says what can be taken of the rest when some of it
is chosen (`together_spec`), and `collect` takes that (`collect_spec`).
-/

namespace Ecma.Machine.Garbage

variable {M : Model} {σ : M.Store} {home : Name}

/-! ## What is alive -/

/-- The fields that do not keep their values alive (§9.9.2). A WeakMap and a WeakSet have a List of their entries. -/
def isWeak (f : Name) : Bool :=
  Nat.beq f n%"WeakRefTarget" || Nat.beq f n%"UnregisterToken" || Nat.beq f n%"WeakMapData" || Nat.beq f n%"WeakSetData"

/-- What is at the address `r` refers to what is at `s`, and not weakly. -/
inductive Refers (σ : M.Store) (r s : Ref) : Prop where
  | field {f v} (h : (f, v) ∈ M.fields σ r) (hf : isWeak f = false) (hs : s ∈ v.refs)
  | elem {v} (h : v ∈ M.elems σ r) (hs : s ∈ v.refs)
  | prop {k p} (h : (k, p) ∈ M.props σ r) (hs : s ∈ k.val.refs ∨ s ∈ p.refs)
  | binding {n b} (h : (n, b) ∈ M.bindings σ r) (hs : s ∈ b.refs)
  | frame {f} (h : f ∈ M.suspended σ r) (hs : s ∈ f.refs)

/-- Whether what is at an address is a Record of another agent than `home`, one with an [[AgentSignifier]] that is not its own.
Agents share WaiterList Records (§9.7, §25.4.2), and such a List has the Waiter Records of all of them, with their promises.
What another agent uses is not known here, so its objects are not looked at, and none of them is taken. -/
def isForeign (home : Name) (σ : M.Store) (r : Ref) : Bool :=
  match M.field σ r n%"AgentSignifier" with
  | .enum a => !Nat.beq a home
  | _ => false

/-- What is at the address `r` keeps what is at `s` alive for the agent `home`, while it is alive itself. -/
def Keeps (home : Name) (σ : M.Store) (r s : Ref) : Prop := isForeign home σ r = false ∧ Refers σ r s

/-- The Records that are the entries of a WeakMap. -/
def entriesOf (σ : M.Store) (map : Ref) : List Ref :=
  match M.field σ map n%"WeakMapData" with
  | .list es => Val.refsOfList (M.elems σ es)
  | _ => []

/-- What is alive for the agent `home`, which uses `roots`: they, and what something alive keeps alive: "if a key in a WeakMap is not live, then its
corresponding value is not necessarily live either" (§9.9.2). A WeakMap that is alive keeps the value of an entry alive while the key
is alive too. -/
inductive Alive (home : Name) (σ : M.Store) (roots : List Ref) : Ref → Prop where
  | root {r} (h : r ∈ roots) : Alive home σ roots r
  | keeps {r s} (h : Alive home σ roots r) (hs : Keeps home σ r s) : Alive home σ roots s
  | value {map p k s} (h : Alive home σ roots map) (hp : p ∈ entriesOf σ map) (hk : k ∈ (M.field σ p n%"Key").refs)
      (ha : Alive home σ roots k) (hs : s ∈ (M.field σ p n%"Value").refs) : Alive home σ roots s

theorem Alive.trans {roots roots' : List Ref} (hr : ∀ r ∈ roots, Alive home σ roots' r) {r : Ref} (h : Alive home σ roots r) :
    Alive home σ roots' r := by
  induction h with
  | root h => exact hr _ h
  | keeps _ hs ih => exact .keeps ih hs
  | value _ hp hk _ hs ih ih' => exact .value ih hp hk ih' hs

theorem Alive.mono {roots roots' : List Ref} (hr : ∀ r ∈ roots, r ∈ roots') {r : Ref} (h : Alive home σ roots r) : Alive home σ roots' r :=
  h.trans fun r h => .root (hr r h)

/-- spec 013 FR5: a step reads a property or a binding by its key or name, and `Refers` speaks of all that are there. -/
theorem refers_of_prop {r s : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ r k = some p) (hs : s ∈ p.refs) :
    Refers σ r s := by
  obtain ⟨k', h⟩ := M.laws.props_spec σ r k p h
  exact .prop h (.inr hs)

theorem refers_of_binding {r s : Ref} {n : M.Str} {b : Binding M.toSorts} (h : M.binding σ r n = some b) (hs : s ∈ b.refs) :
    Refers σ r s := by
  obtain ⟨n', h⟩ := M.laws.bindings_spec σ r n b h
  exact .binding h hs

theorem refers_of_field {r s : Ref} {f : Name} (hf : isWeak f = false) (hs : s ∈ (M.field σ r f).refs) : Refers σ r s := by
  rw [M.laws.fields_eq] at hs
  have : ∀ fs : List (Name × Value M), s ∈ ((find? f fs).getD .absent).refs → ∃ v, (f, v) ∈ fs ∧ s ∈ v.refs := by
    intro fs
    induction fs with
    | nil => intro h; cases h
    | cons p fs ih =>
      obtain ⟨g, w⟩ := p
      simp only [find?]
      split
      · next h => rw [Nat.beq_eq] at h; subst h; exact fun hs => ⟨w, .head _, hs⟩
      · exact fun hs => let ⟨v, hv, hs⟩ := ih hs; ⟨v, .tail _ hv, hs⟩
  obtain ⟨v, hv, hs⟩ := this _ hs
  exact .field hv hf hs

/-! ## Its addresses -/

def addFields : List (Name × Value M) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (f, v) :: fs, acc => addFields fs (match isWeak f with | true => acc | false => v.addRefs acc)

/-- The addresses in the first `n` elements at an address. A Data Block can have millions, so there is no List of them here. -/
def addElems (σ : M.Store) (r : Ref) : (n : Nat) → (acc : List Ref) → List Ref
  | 0, acc => acc
  | n + 1, acc => addElems σ r n (match M.elem σ r n with | some v => v.addRefs acc | none => acc)

def addProps : List (Key M.toSorts × Property M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (k, p) :: ps, acc => addProps ps (k.val.addRefs (p.addRefs acc))

def addBindings : List (M.Str × Binding M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | (_, b) :: bs, acc => addBindings bs (b.refs ++ acc)

def addFrames : List (Frame M.toSorts) → (acc : List Ref) → List Ref
  | [], acc => acc
  | f :: fs, acc => addFrames fs (f.refs ++ acc)

/-- What is kept alive by what is at an address, in front of `acc`. -/
def kept (home : Name) (σ : M.Store) (r : Ref) (acc : List Ref) : List Ref :=
  match isForeign home σ r with
  | true => acc
  | false => addFields (M.fields σ r) <| addElems σ r (M.length σ r) <| addProps (M.props σ r) <| addBindings (M.bindings σ r) <|
      addFrames (M.suspended σ r) acc

theorem mem_addFields {s : Ref} : ∀ {fs : List (Name × Value M)} {acc : List Ref},
    s ∈ addFields fs acc ↔ (∃ f v, (f, v) ∈ fs ∧ isWeak f = false ∧ s ∈ v.refs) ∨ s ∈ acc
  | [], acc => by simp [addFields]
  | (g, w) :: fs, acc => by
    rw [addFields, mem_addFields]
    cases hg : isWeak g with
    | true =>
      refine or_congr_left ⟨fun ⟨f, v, h, hf, hs⟩ => ⟨f, v, .tail _ h, hf, hs⟩, fun ⟨f, v, h, hf, hs⟩ => ?_⟩
      cases h with
      | head => rw [hg] at hf; cases hf
      | tail _ h => exact ⟨f, v, h, hf, hs⟩
    | false =>
      simp only [Val.mem_addRefs]
      constructor
      · rintro (⟨f, v, h, hf, hs⟩ | hs | hs)
        · exact .inl ⟨f, v, .tail _ h, hf, hs⟩
        · exact .inl ⟨g, w, .head _, hg, hs⟩
        · exact .inr hs
      · rintro (⟨f, v, h, hf, hs⟩ | hs)
        · cases h with
          | head => exact .inr (.inl hs)
          | tail _ h => exact .inl ⟨f, v, h, hf, hs⟩
        · exact .inr (.inr hs)

theorem mem_addElems {r s : Ref} : ∀ {n : Nat} {acc : List Ref},
    s ∈ addElems σ r n acc ↔ (∃ i v, i < n ∧ (M.elems σ r)[i]? = some v ∧ s ∈ v.refs) ∨ s ∈ acc
  | 0, acc => by simp [addElems]
  | n + 1, acc => by
    rw [addElems, mem_addElems, M.laws.elem_eq]
    constructor
    · rintro (⟨i, v, hi, h⟩ | hs)
      · exact .inl ⟨i, v, Nat.lt_succ_of_lt hi, h⟩
      · split at hs
        · next v hv => rcases Val.mem_addRefs.1 hs with hs | hs
                       · exact .inl ⟨n, v, Nat.lt_succ_self n, hv, hs⟩
                       · exact .inr hs
        · exact .inr hs
    · rintro (⟨i, v, hi, h, hs⟩ | hs)
      · rcases Nat.lt_or_ge i n with hi' | hi'
        · exact .inl ⟨i, v, hi', h, hs⟩
        · obtain rfl : i = n := by omega
          rw [h]
          exact .inr (Val.mem_addRefs.2 (.inl hs))
      · refine .inr ?_
        split
        · exact Val.mem_addRefs.2 (.inr hs)
        · exact hs

theorem mem_addProps {s : Ref} : ∀ {ps : List (Key M.toSorts × Property M.toSorts)} {acc : List Ref},
    s ∈ addProps ps acc ↔ (∃ k p, (k, p) ∈ ps ∧ (s ∈ k.val.refs ∨ s ∈ p.refs)) ∨ s ∈ acc
  | [], acc => by simp [addProps]
  | (j, q) :: ps, acc => by
    rw [addProps, mem_addProps, Val.mem_addRefs, Property.mem_addRefs]
    constructor
    · rintro (⟨k, p, h, hs⟩ | hs | hs | hs)
      · exact .inl ⟨k, p, .tail _ h, hs⟩
      · exact .inl ⟨j, q, .head _, .inl hs⟩
      · exact .inl ⟨j, q, .head _, .inr hs⟩
      · exact .inr hs
    · rintro (⟨k, p, h, hs⟩ | hs)
      · cases h with
        | head => exact .inr (hs.elim .inl fun hs => .inr (.inl hs))
        | tail _ h => exact .inl ⟨k, p, h, hs⟩
      · exact .inr (.inr (.inr hs))

theorem mem_addBindings {s : Ref} : ∀ {bs : List (M.Str × Binding M.toSorts)} {acc : List Ref},
    s ∈ addBindings bs acc ↔ (∃ n b, (n, b) ∈ bs ∧ s ∈ b.refs) ∨ s ∈ acc
  | [], acc => by simp [addBindings]
  | (m, c) :: bs, acc => by
    rw [addBindings, mem_addBindings, List.mem_append]
    constructor
    · rintro (⟨n, b, h, hs⟩ | hs | hs)
      · exact .inl ⟨n, b, .tail _ h, hs⟩
      · exact .inl ⟨m, c, .head _, hs⟩
      · exact .inr hs
    · rintro (⟨n, b, h, hs⟩ | hs)
      · cases h with
        | head => exact .inr (.inl hs)
        | tail _ h => exact .inl ⟨n, b, h, hs⟩
      · exact .inr (.inr hs)

theorem mem_addFrames {s : Ref} : ∀ {fs : List (Frame M.toSorts)} {acc : List Ref},
    s ∈ addFrames fs acc ↔ (∃ f ∈ fs, s ∈ f.refs) ∨ s ∈ acc
  | [], acc => by simp [addFrames]
  | g :: fs, acc => by
    rw [addFrames, mem_addFrames, List.mem_append]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem mem_kept {r s : Ref} {acc : List Ref} : s ∈ kept home σ r acc ↔ Keeps home σ r s ∨ s ∈ acc := by
  unfold kept Keeps
  cases hh : isForeign home σ r with
  | true => simp
  | false =>
  simp only [true_and]
  rw [mem_addFields, mem_addElems, mem_addProps, mem_addBindings, mem_addFrames]
  constructor
  · rintro (⟨f, v, h, hf, hs⟩ | ⟨i, v, _, h, hs⟩ | ⟨k, p, h, hs⟩ | ⟨n, b, h, hs⟩ | ⟨f, h, hs⟩ | hs)
    · exact .inl (.field h hf hs)
    · exact .inl (.elem (List.mem_of_getElem? h) hs)
    · exact .inl (.prop h hs)
    · exact .inl (.binding h hs)
    · exact .inl (.frame h hs)
    · exact .inr hs
  · rintro (h | hs)
    · cases h with
      | field h hf hs => exact .inl ⟨_, _, h, hf, hs⟩
      | elem h hs =>
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        refine .inr (.inl ⟨i, _, ?_, hi, hs⟩)
        rw [M.laws.length_eq]
        exact (List.getElem?_eq_some_iff.1 hi).1
      | prop h hs => exact .inr (.inr (.inl ⟨_, _, h, hs⟩))
      | binding h hs => exact .inr (.inr (.inr (.inl ⟨_, _, h, hs⟩)))
      | frame h hs => exact .inr (.inr (.inr (.inr (.inl ⟨_, h, hs⟩))))
    · exact .inr (.inr (.inr (.inr (.inr hs))))

/-! ## Sets of addresses -/

/-- A set of addresses: a List of its own in a copy of the store, with *true* at the indices that are in the set. -/
structure Marks (M : Model) where
  store : M.Store
  list : Ref

namespace Marks

/-- The empty set. -/
def new (σ : M.Store) : Marks M :=
  match M.alloc σ n%"List" [] with
  | (list, store) => { store, list }

/-- Whether an element is *true*. -/
def isTrue : Option (Value M) → Bool
  | some (.bool b) => b
  | _ => false

def has (m : Marks M) (r : Ref) : Bool := isTrue (M.elem m.store m.list r)

/-- Makes the List longer by `n`. -/
def extend (list : Ref) : (n : Nat) → M.Store → M.Store
  | 0, σ => σ
  | n + 1, σ => extend list n (M.push σ list (.bool false))

def add (m : Marks M) (r : Ref) : Marks M :=
  match m with
  | { store, list } =>
    { store := M.setElem (extend list (r + 1 - M.length store list) store) list r (.bool true), list }

def addAll : List Ref → Marks M → Marks M
  | [], m => m
  | r :: rs, m => addAll rs (m.add r)

/-- Whether one of the addresses in a value is in the set. -/
def hasAny (m : Marks M) (v : Value M) : Bool := v.refs.any m.has

/-- The List is there. -/
def Ok (m : Marks M) : Prop := M.kind m.store m.list ≠ none

theorem new_spec (σ : M.Store) : (new σ).Ok ∧ ∀ r, (new σ).has r = false := by
  have h := M.laws.alloc_contents σ n%"List" [] (M.alloc σ n%"List" []).1
  simp only [↓reduceIte] at h
  constructor
  · show M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 ≠ none
    rw [show M.kind _ _ = some n%"List" from congrArg Contents.kind h]
    simp
  · intro r
    unfold has
    rw [show M.elem (new σ).store (new σ).list r = none by
      rw [M.laws.elem_eq, show M.elems (new σ).store (new σ).list = [] from congrArg Contents.elems h]; rfl]
    rfl

theorem extend_spec {list : Ref} : ∀ {n : Nat} {σ : M.Store}, M.kind σ list ≠ none →
    M.kind (extend list n σ) list ≠ none ∧ M.elems (extend list n σ) list = M.elems σ list ++ List.replicate n (.bool false)
  | 0, σ, hk => ⟨hk, by simp [extend]⟩
  | n + 1, σ, hk => by
    have h := M.laws.push_eq σ list (.bool false) hk list
    simp only [↓reduceIte] at h
    have hk' : M.kind (M.push σ list (.bool false)) list ≠ none := by
      rw [show M.kind (M.push σ list (.bool false)) list = M.kind σ list from congrArg Contents.kind h]; exact hk
    have he : M.elems (M.push σ list (.bool false)) list = M.elems σ list ++ [.bool false] := congrArg Contents.elems h
    have ih := extend_spec (n := n) hk'
    refine ⟨ih.1, ?_⟩
    rw [extend, ih.2, he, List.replicate_succ, List.append_assoc]
    rfl

theorem isTrue_set (vs : List (Value M)) (r s : Nat) :
    isTrue ((vs ++ List.replicate (r + 1 - vs.length) (Val.bool false)).set r (.bool true))[s]? = true ↔
      s = r ∨ isTrue vs[s]? = true := by
  rw [List.getElem?_set]
  by_cases hs : r = s
  · subst hs
    have : r < (vs ++ List.replicate (r + 1 - vs.length) (Val.bool false)).length := by
      rw [List.length_append, List.length_replicate]; omega
    simp only [this, ↓reduceIte, isTrue, true_or]
  · simp only [hs, ↓reduceIte, Ne.symm hs, false_or]
    rcases Nat.lt_or_ge s vs.length with hl | hl
    · rw [List.getElem?_append_left hl]
    · rw [List.getElem?_append_right hl, List.getElem?_replicate, List.getElem?_eq_none hl]
      split <;> simp [isTrue]

theorem add_spec {m : Marks M} (hm : m.Ok) (r : Ref) : (m.add r).Ok ∧ ∀ s, (m.add r).has s = true ↔ s = r ∨ m.has s = true := by
  obtain ⟨σ, l⟩ := m
  have hm : M.kind σ l ≠ none := hm
  obtain ⟨hk, he⟩ := extend_spec (n := r + 1 - M.length σ l) hm
  have h := M.laws.setElem_eq (extend l (r + 1 - M.length σ l) σ) l r (.bool true) hk l
  simp only [↓reduceIte] at h
  have hk' := congrArg Contents.kind h
  have he' := congrArg Contents.elems h
  refine ⟨?_, fun s => ?_⟩
  · exact fun hn => hk (hk'.symm.trans hn)
  · show isTrue (M.elem (M.setElem (extend l (r + 1 - M.length σ l) σ) l r (.bool true)) l s) = true ↔
      s = r ∨ isTrue (M.elem σ l s) = true
    rw [M.laws.elem_eq, M.laws.elem_eq, ← isTrue_set]
    refine iff_of_eq (congrArg (fun vs => isTrue (vs[s]?) = true) (he'.trans ?_))
    show (M.elems (extend l (r + 1 - M.length σ l) σ) l).set r (.bool true) = _
    rw [he, M.laws.length_eq]

theorem addAll_spec : ∀ (rs : List Ref) {m : Marks M}, m.Ok →
    (addAll rs m).Ok ∧ ∀ s, (addAll rs m).has s = true ↔ s ∈ rs ∨ m.has s = true
  | [], m, hm => ⟨hm, by simp [addAll]⟩
  | r :: rs, m, hm => by
    obtain ⟨hk, h⟩ := add_spec hm r
    obtain ⟨hk', h'⟩ := addAll_spec rs hk
    refine ⟨hk', fun s => ?_⟩
    rw [addAll, h' s, h s, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem hasAny_iff {m : Marks M} {v : Value M} : m.hasAny v = true ↔ ∃ r ∈ v.refs, m.has r = true := List.any_eq_true

end Marks

/-! ## The search -/

/-- Whether a field makes the value that has it hold something weakly. -/
def isHolding (f : Name) : Bool :=
  Nat.beq f n%"WeakRefTarget" || Nat.beq f n%"WeakMapData" || Nat.beq f n%"WeakSetData" || Nat.beq f n%"Cells"

/-- WeakRefs, WeakMaps, WeakSets, FinalizationRegistries and the cells of these. -/
def isHolder (σ : M.Store) (r : Ref) : Bool := (M.fields σ r).any fun p => isHolding p.1

/-- What a search has found. -/
structure Found (M : Model) where
  marks : Marks M
  count : Nat := 0
  /-- Those that hold something weakly, the last one first. -/
  holders : List Ref := []

/-- Finds everything that can be reached from `todo`. `fuel` bounds how many references it follows; without enough of it there is no
answer. -/
def search (home : Name) (σ : M.Store) : (fuel : Nat) → (todo : List Ref) → Found M → Option (Found M)
  | _, [], F => some F
  | 0, _ :: _, _ => none
  | n + 1, r :: todo, F => match F.marks.has r with
    | true => search home σ n todo F
    | false => search home σ n (kept home σ r todo)
      { marks := F.marks.add r
        count := F.count + 1
        holders := match isHolder σ r with
          | true => r :: F.holders
          | false => F.holders }

/-- The values in the entries of WeakMaps whose keys were found. -/
def valuesOfFoundKeys (σ : M.Store) (F : Found M) : List Ref :=
  (F.holders.flatMap (entriesOf σ)).flatMap fun p => match F.marks.hasAny (M.field σ p n%"Key") with
    | true => (M.field σ p n%"Value").refs
    | false => []

/-- Goes on from those values as long as that finds something new. -/
def close (home : Name) (σ : M.Store) (fuel : Nat) : (rounds : Nat) → Found M → Option (Found M)
  | 0, _ => none
  | n + 1, F => match search home σ fuel (valuesOfFoundKeys σ F) F with
    | none => none
    | some F' => match Nat.beq F'.count F.count with
      | true => some F'
      | false => close home σ fuel n F'

/-- Finds everything that is alive. A search follows at most a million million references. -/
def reached (home : Name) (σ : M.Store) (roots : List Ref) : Option (Found M) :=
  match search home σ 1000000000000 roots { marks := .new σ } with
  | none => none
  | some F => close home σ 1000000000000 1000000000000 F

/-- What holds of the result of every search. -/
structure Searched (home : Name) (σ : M.Store) (todo : List Ref) (F F' : Found M) : Prop where
  ok : F'.marks.Ok
  mono : ∀ s, F.marks.has s = true → F'.marks.has s = true
  found : ∀ s ∈ todo, F'.marks.has s = true
  /-- What is new comes with everything that it keeps alive, and is noted if it holds something weakly. -/
  closed : ∀ r, F'.marks.has r = true → F.marks.has r = true ∨
    (∀ s, Keeps home σ r s → F'.marks.has s = true) ∧ (isHolder σ r = true → r ∈ F'.holders)
  holders : ∀ r ∈ F.holders, r ∈ F'.holders
  count : F.count ≤ F'.count
  same : F'.count = F.count → F' = F
  /-- It finds nothing else. -/
  only : ∀ A : Ref → Prop, (∀ r s, A r → Keeps home σ r s → A s) → (∀ r ∈ todo, A r) → (∀ r, F.marks.has r = true → A r) →
    (∀ r ∈ F.holders, A r) → (∀ r, F'.marks.has r = true → A r) ∧ ∀ r ∈ F'.holders, A r

theorem search_spec : ∀ (n : Nat) (todo : List Ref) (F F' : Found M), F.marks.Ok → search home σ n todo F = some F' →
    Searched home σ todo F F'
  | n, [], F, F', hF, h => by
    obtain rfl : F = F' := by cases n <;> simpa [search] using h
    exact ⟨hF, fun _ h => h, by simp, fun _ h => .inl h, fun _ h => h, Nat.le_refl _, fun _ => rfl, fun _ _ _ h h' => ⟨h, h'⟩⟩
  | 0, _ :: _, _, _, _, h => by simp [search] at h
  | n + 1, r :: todo, F, F', hF, h => by
    unfold search at h
    split at h
    · next hr =>
      have ih := search_spec n todo F F' hF h
      refine { ih with found := fun s hs => ?_, only := fun A hA ht => ih.only A hA fun r hr => ht r (.tail _ hr) }
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ih.mono s hr
      · exact ih.found s hs
    · next hr =>
      obtain ⟨hok, hadd⟩ := Marks.add_spec hF r
      have ih := search_spec n _ _ F' hok h
      have hr' : F'.marks.has r = true := ih.mono r ((hadd r).2 (.inl rfl))
      refine ⟨ih.ok, fun s hs => ih.mono s ((hadd s).2 (.inr hs)), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
        Nat.le_trans (Nat.le_succ _) ih.count, fun he => ?_, fun A hA ht hm hh => ?_⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact hr'
        · exact ih.found s (mem_kept.2 (.inr hs))
      · rcases ih.closed s hs with hs | hs
        · rcases (hadd s).1 hs with rfl | hs
          · refine .inr ⟨fun t ht => ih.found t (mem_kept.2 (.inl ht)), fun hh => ih.holders s ?_⟩
            simp only [hh, List.mem_cons, true_or]
          · exact .inl hs
        · exact .inr hs
      · refine ih.holders s ?_
        simp only
        split
        · exact .tail _ hs
        · exact hs
      · have := ih.count
        simp only at this
        omega
      · have hAr : A r := ht r (.head _)
        refine ih.only A hA (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
        · rcases mem_kept.1 hs with hs | hs
          · exact hA r s hAr hs
          · exact ht s (.tail _ hs)
        · rcases (hadd s).1 hs with rfl | hs
          · exact hAr
          · exact hm s hs
        · simp only at hs
          split at hs
          · rcases List.mem_cons.1 hs with rfl | hs
            · exact hAr
            · exact hh s hs
          · exact hh s hs

/-- What a search has found that began at `roots`. -/
structure From (home : Name) (σ : M.Store) (roots : List Ref) (F : Found M) : Prop where
  ok : F.marks.Ok
  begun : ∀ s ∈ roots, F.marks.has s = true
  keeps : ∀ r, F.marks.has r = true → ∀ s, Keeps home σ r s → F.marks.has s = true
  holders : ∀ r, F.marks.has r = true → isHolder σ r = true → r ∈ F.holders
  alive : ∀ r, F.marks.has r = true → Alive home σ roots r
  alive' : ∀ r ∈ F.holders, Alive home σ roots r

theorem From.search {roots todo : List Ref} {F F' : Found M} (h : From home σ roots F) (ht : ∀ r ∈ todo, Alive home σ roots r)
    (hs : Searched home σ todo F F') : From home σ roots F' where
  ok := hs.ok
  begun s hr := hs.mono s (h.begun s hr)
  keeps r hr s hrs := by
    rcases hs.closed r hr with hr | hr
    · exact hs.mono s (h.keeps r hr s hrs)
    · exact hr.1 s hrs
  holders r hr hh := by
    rcases hs.closed r hr with hr | hr
    · exact hs.holders r (h.holders r hr hh)
    · exact hr.2 hh
  alive := (hs.only _ (fun _ _ => .keeps) ht h.alive h.alive').1
  alive' := (hs.only _ (fun _ _ => .keeps) ht h.alive h.alive').2

theorem mem_valuesOfFoundKeys {F : Found M} {s : Ref} : s ∈ valuesOfFoundKeys σ F ↔
    ∃ map ∈ F.holders, ∃ p ∈ entriesOf σ map, (∃ k ∈ (M.field σ p n%"Key").refs, F.marks.has k = true) ∧
      s ∈ (M.field σ p n%"Value").refs := by
  unfold valuesOfFoundKeys
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨p, ⟨map, hm, hp⟩, hs⟩
    split at hs
    · next h => exact ⟨map, hm, p, hp, Marks.hasAny_iff.1 h, hs⟩
    · cases hs
  · rintro ⟨map, hm, p, hp, hk, hs⟩
    refine ⟨p, ⟨map, hm, hp⟩, ?_⟩
    rw [Marks.hasAny_iff.2 hk]
    exact hs

theorem close_spec {roots : List Ref} {fuel : Nat} : ∀ (n : Nat) (F F' : Found M), From home σ roots F → close home σ fuel n F = some F' →
    From home σ roots F' ∧ ∀ s ∈ valuesOfFoundKeys σ F', F'.marks.has s = true
  | 0, _, _, _, h => by cases h
  | n + 1, F, F', hF, h => by
    unfold close at h
    split at h
    · cases h
    · next F₁ hs =>
      have hs := search_spec _ _ _ _ hF.ok hs
      split at h
      · next hc =>
        cases h
        have he := hs.same (Nat.beq_eq.mp hc)
        subst he
        exact ⟨hF, hs.found⟩
      · refine close_spec n F₁ F' (hF.search (fun s hs => ?_) hs) h
        obtain ⟨map, hm, p, hp, ⟨k, hk, hk'⟩, hs⟩ := mem_valuesOfFoundKeys.1 hs
        exact .value (hF.alive' map hm) hp hk (hF.alive k hk') hs

theorem isHolder_of_field {r : Ref} {f : Name} (hf : isHolding f = true) (h : M.field σ r f ≠ .absent) : isHolder σ r = true := by
  rw [M.laws.fields_eq] at h
  have : ∀ fs : List (Name × Value M), (find? f fs).getD .absent ≠ .absent → ∃ v, (f, v) ∈ fs := by
    intro fs
    induction fs with
    | nil => intro h; exact absurd rfl h
    | cons p fs ih =>
      obtain ⟨g, w⟩ := p
      simp only [find?]
      split
      · next h => rw [Nat.beq_eq] at h; subst h; exact fun _ => ⟨w, .head _⟩
      · exact fun h => (ih h).imp fun _ => .tail _
  obtain ⟨v, hv⟩ := this _ h
  exact List.any_eq_true.2 ⟨_, hv, hf⟩

theorem reached_from {roots : List Ref} {F : Found M} (h : reached home σ roots = some F) :
    From home σ roots F ∧ ∀ s ∈ valuesOfFoundKeys σ F, F.marks.has s = true := by
  unfold reached at h
  split at h
  · cases h
  · next F₁ hs =>
    obtain ⟨hok, hnew⟩ := Marks.new_spec (M := M) σ
    have hs := search_spec _ _ _ _ hok hs
    have hno : ∀ r, (Marks.new σ).has r = true → False := fun r hr => by rw [hnew r] at hr; cases hr
    have ho := hs.only (Alive home σ roots) (fun _ _ => .keeps) (fun _ => .root) (fun r hr => (hno r hr).elim) (by simp)
    refine close_spec _ _ _ ⟨hs.ok, hs.found, fun r hr => ?_, fun r hr => ?_, ho.1, ho.2⟩ h
    · exact (hs.closed r hr).elim (fun hr => (hno r hr).elim) (·.1)
    · exact (hs.closed r hr).elim (fun hr => (hno r hr).elim) (·.2)

/-- spec 013 FR5, §9.9.2: the search finds exactly what is alive. -/
theorem reached_iff {roots : List Ref} {F : Found M} (h : reached home σ roots = some F) (r : Ref) :
    F.marks.has r = true ↔ Alive home σ roots r := by
  obtain ⟨hF, hv⟩ := reached_from h
  refine ⟨hF.alive r, fun ha => ?_⟩
  induction ha with
  | root hr => exact hF.begun _ hr
  | keeps _ hs ih => exact hF.keeps _ ih _ hs
  | @value map p k s _ hp hk _ hs ih ih' =>
    refine hv s (mem_valuesOfFoundKeys.2 ⟨map, hF.holders map ih ?_, p, hp, ⟨k, hk, ih'⟩, hs⟩)
    refine isHolder_of_field (f := n%"WeakMapData") (by decide) fun he => ?_
    unfold entriesOf at hp
    rw [he] at hp
    cases hp

/-- What holds something weakly and is alive is among the holders, and nothing else. -/
theorem mem_holders {roots : List Ref} {F : Found M} (h : reached home σ roots = some F) {r : Ref} (hh : isHolder σ r = true) :
    r ∈ F.holders ↔ Alive home σ roots r :=
  ⟨(reached_from h).1.alive' r, fun hr => (reached_from h).1.holders r ((reached_iff h r).2 hr) hh⟩

/-! ## What is held weakly -/

/-- The value of a List, if it is one. -/
def elemsOf (σ : M.Store) : Value M → List (Value M)
  | .list l => M.elems σ l
  | _ => []

/-- Whether a value can be held weakly (CanBeHeldWeakly, §9.13): an object or a symbol. -/
def isTarget : Value M → Bool
  | .obj _ | .sym _ => true
  | _ => false

/-- The objects and symbols that what is at an address holds weakly, not only as an [[UnregisterToken]]: nothing is ever read from
there. -/
def held (σ : M.Store) (r : Ref) : List (Value M) :=
  (M.field σ r n%"WeakRefTarget" :: elemsOf σ (M.field σ r n%"WeakSetData") ++
    (entriesOf σ r).map fun p => M.field σ p n%"Key").filter isTarget

/-- Those of some values that have none of their addresses in a set, each once. -/
def others : List (Value M) → Marks M → List (Value M)
  | [], _ => []
  | v :: vs, m => match m.hasAny v with
    | true => others vs m
    | false => v :: others vs (m.addAll v.refs)

/-- The objects and symbols that something alive holds weakly and that are not alive. -/
def garbage (home : Name) (σ : M.Store) (roots : List Ref) : Option (List (Value M)) :=
  (reached home σ roots).map fun F => others (F.holders.reverse.flatMap (held σ)) F.marks

/-! ## Taking them -/

def empty : Value M := .enum n%"empty"

/-- Sets a field to ~empty~, if there is something at the address. -/
def emptyField (r : Ref) (f : Name) (σ : M.Store) : M.Store :=
  match M.kind σ r with
  | some _ => M.setField σ r f empty
  | none => σ

/-- "Set _ref_.[[WeakRefTarget]] to ~empty~", and the same for a cell. -/
def emptyTarget (isTaken : Value M → Bool) (r : Ref) (σ : M.Store) : M.Store :=
  match isTaken (M.field σ r n%"WeakRefTarget") with
  | true => emptyField r n%"WeakRefTarget" σ
  | false => σ

/-- The members of a WeakSet, with ~empty~ in the place of those that are taken. -/
def emptyMembers (isTaken : Value M → Bool) : List (Value M) → List (Value M)
  | [] => []
  | v :: vs => (match isTaken v with | true => empty | false => v) :: emptyMembers isTaken vs

/-- "Replace the element of _set_.[[WeakSetData]] whose value is _value_ with an element whose value is ~empty~." -/
def emptySet (isTaken : Value M → Bool) (r : Ref) (σ : M.Store) : M.Store :=
  match M.field σ r n%"WeakSetData" with
  | .list l => match (M.elems σ l).any isTaken, M.kind σ l with
    | true, some _ => M.setElems σ l (emptyMembers isTaken (M.elems σ l))
    | _, _ => σ
  | _ => σ

/-- "Set _r_.[[Key]] to ~empty~. Set _r_.[[Value]] to ~empty~." -/
def emptyEntries (isTaken : Value M → Bool) : List Ref → M.Store → M.Store
  | [], σ => σ
  | p :: ps, σ => emptyEntries isTaken ps <| match isTaken (M.field σ p n%"Key") with
    | true => emptyField p n%"Value" (emptyField p n%"Key" σ)
    | false => σ

/-- The steps of §9.9.3 at some addresses. -/
def take (isTaken : Value M → Bool) : List Ref → M.Store → M.Store
  | [], σ => σ
  | r :: rs, σ => take isTaken rs <| emptyEntries isTaken (entriesOf σ r) <| emptySet isTaken r <| emptyTarget isTaken r σ

/-- Whether something is a FinalizationRegistry with a cell about something that is taken. -/
def hasTaken (σ : M.Store) (isTaken : Value M → Bool) (r : Ref) : Bool :=
  (Val.refsOfList (elemsOf σ (M.field σ r n%"Cells"))).any fun c => isTaken (M.field σ c n%"WeakRefTarget")

/-- What is taken. -/
structure Taking (M : Model) where
  /-- Everything alive that holds something weakly. -/
  holders : List Ref
  isTaken : Value M → Bool

/-- Which of `chosen` can be taken together: "it is not conformant for an implementation to empty a WeakRef pointing to a value _v_
without emptying out other WeakRefs that, if not emptied, could result in an execution that observes the value of _v_". So what is
held weakly and not chosen keeps alive what can be reached from there. *none* when a search has no answer. -/
def together (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (Taking M) :=
  match garbage home σ roots with
  | none => none
  | some vs =>
    let asked := Marks.addAll (Val.refsOfList chosen) (.new σ)
    match reached home σ (Val.addRefsOfList (vs.filter fun v => !asked.hasAny v) roots) with
    | none => none
    | some F => some { holders := F.holders.reverse, isTaken := fun v => asked.hasAny v && !F.marks.hasAny v }

/-- Takes what can be taken of `chosen`: the FinalizationRegistries with a cell about something of it, and the store after it. -/
def collect (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (List Ref × M.Store) :=
  (together home σ roots chosen).map fun t => (t.holders.filter (hasTaken σ t.isTaken), take t.isTaken t.holders σ)

/-- The addresses that a run uses: the agent, the execution contexts, and the activations under the current one. That one is the
algorithm that collects, and it has the garbage in its own locals. -/
def roots (callers : List (Frame M.toSorts)) (context : List Ref) (agent : Ref) : List Ref :=
  agent :: context ++ addFrames callers []

/-! ## What can be taken together -/

theorem others_subset {w : Value M} : ∀ {vs : List (Value M)} {m : Marks M}, w ∈ others vs m → w ∈ vs
  | v :: vs, m, h => by
    unfold others at h
    split at h
    · exact .tail _ (others_subset h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (others_subset h)

theorem mem_others {o : Ref} : ∀ {vs : List (Value M)} {m : Marks M} {v : Value M}, m.Ok → v ∈ vs → o ∈ v.refs →
    (∃ k ∈ v.refs, m.has k = true) ∨ ∃ w ∈ others vs m, ∃ k ∈ v.refs, k ∈ w.refs
  | w :: vs, m, v, hm, hv, ho => by
    unfold others
    split
    · next hw =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact .inl (Marks.hasAny_iff.1 hw)
      · exact mem_others hm hv ho
    · next hw =>
      by_cases hsame : ∃ k ∈ v.refs, k ∈ w.refs
      · exact .inr ⟨w, .head _, hsame⟩
      · obtain ⟨hm', h⟩ := Marks.addAll_spec w.refs hm
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd ⟨o, ho, ho⟩ hsame
        · rcases mem_others hm' hv ho with ⟨k, hk, hk'⟩ | ⟨u, hu, hk⟩
          · rcases (h k).1 hk' with hk' | hk'
            · exact absurd ⟨k, hk, hk'⟩ hsame
            · exact .inl ⟨k, hk, hk'⟩
          · exact .inr ⟨u, .tail _ hu, hk⟩

/-- Something that can be held weakly is one address. -/
theorem refs_of_isTarget {v : Value M} (h : isTarget v = true) : ∃ o, v.refs = [o] := by
  cases v with
  | obj o => exact ⟨o, rfl⟩
  | sym o => exact ⟨o, rfl⟩
  | _ => cases h

theorem isTarget_of_held {r : Ref} {v : Value M} (h : v ∈ held σ r) : isTarget v = true := (List.mem_filter.1 h).2

theorem isHolder_of_held {r : Ref} {v : Value M} (h : v ∈ held σ r) : isHolder σ r = true := by
  obtain ⟨h, ht⟩ := List.mem_filter.1 h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · refine isHolder_of_field (f := n%"WeakRefTarget") (by decide) fun he => ?_
      rw [he] at ht; cases ht
    · refine isHolder_of_field (f := n%"WeakSetData") (by decide) fun he => ?_
      rw [he] at h; cases h
  · obtain ⟨p, hp, _⟩ := List.mem_map.1 h
    refine isHolder_of_field (f := n%"WeakMapData") (by decide) fun he => ?_
    unfold entriesOf at hp
    rw [he] at hp; cases hp

/-- spec 013 FR5, §9.9.3: only what was chosen is taken, and nothing that is alive. And what is held weakly and not taken keeps all
that can be reached from there. -/
theorem together_spec {roots : List Ref} {chosen : List (Value M)} {t : Taking M} (h : together home σ roots chosen = some t) :
    (∀ v, t.isTaken v = true → (∃ o ∈ v.refs, o ∈ Val.refsOfList chosen) ∧ ∀ o ∈ v.refs, ¬Alive home σ roots o) ∧
    (∀ r v, Alive home σ roots r → v ∈ held σ r → t.isTaken v = false →
      ∀ w, t.isTaken w = true → ∀ o ∈ w.refs, ¬Alive home σ (v.refs ++ roots) o) ∧
    ∀ r, Alive home σ roots r → isHolder σ r = true → r ∈ t.holders := by
  unfold together at h
  split at h
  · cases h
  · next vs hvs =>
    unfold garbage at hvs
    cases hF₁ : reached home σ roots with
    | none => rw [hF₁] at hvs; cases hvs
    | some F₁ =>
      rw [hF₁] at hvs
      cases hvs
      simp only at h
      split at h
      · cases h
      · next F hF =>
        cases h
        obtain ⟨hnew, hnone⟩ := Marks.new_spec (M := M) σ
        obtain ⟨hok, hasked⟩ := Marks.addAll_spec (Val.refsOfList chosen) hnew
        have hmono : ∀ {r}, Alive home σ roots r → F.marks.has r = true := fun hr =>
          (reached_iff hF _).2 (hr.mono fun _ hr => Val.mem_addRefsOfList.2 (.inr hr))
        refine ⟨fun v hv => ?_, fun r v hr hv hn w hw o ho ha => ?_, fun r hr hh => ?_⟩
        · rw [Bool.and_eq_true, Bool.not_eq_true'] at hv
          refine ⟨?_, fun o ho ha => ?_⟩
          · obtain ⟨o, ho, ho'⟩ := Marks.hasAny_iff.1 hv.1
            rcases (hasked o).1 ho' with ho' | ho'
            · exact ⟨o, ho, ho'⟩
            · rw [hnone o] at ho'; cases ho'
          · have := Marks.hasAny_iff.2 ⟨o, ho, hmono ha⟩
            rw [this] at hv; cases hv.2
        · obtain ⟨k, hk⟩ := refs_of_isTarget (isTarget_of_held hv)
          have hkF : F.marks.has k = true := by
            rw [Bool.and_eq_false_iff, Bool.not_eq_false'] at hn
            rcases hn with hn | hn
            · have hmem : v ∈ F₁.holders.reverse.flatMap (held σ) := List.mem_flatMap.2
                ⟨r, List.mem_reverse.2 ((mem_holders hF₁ (isHolder_of_held hv)).2 hr), hv⟩
              rcases mem_others (reached_from hF₁).1.ok hmem (o := k) (by rw [hk]; exact .head _) with ⟨j, hj, hj'⟩ | ⟨u, hu, j, hj, hj'⟩
              · rw [hk, List.mem_singleton] at hj
                subst hj
                exact hmono ((reached_iff hF₁ _).1 hj')
              · rw [hk, List.mem_singleton] at hj
                subst hj
                obtain ⟨i, hi⟩ := refs_of_isTarget (by
                  obtain ⟨_, _, hu⟩ := List.mem_flatMap.1 (others_subset hu)
                  exact isTarget_of_held hu)
                rw [hi, List.mem_singleton] at hj'
                subst hj'
                refine (reached_iff hF _).2 (.root (Val.mem_addRefsOfList.2 (.inl ⟨u, List.mem_filter.2 ⟨hu, ?_⟩, ?_⟩)))
                · rw [Bool.not_eq_true', ← hn]
                  unfold Marks.hasAny
                  rw [hi, hk]
                · rw [hi]; exact .head _
            · obtain ⟨j, hj, hj'⟩ := Marks.hasAny_iff.1 hn
              rw [hk, List.mem_singleton] at hj
              exact hj ▸ hj'
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hw
          have : F.marks.has o = true := (reached_iff hF o).2 (ha.trans fun s hs => (by
            rcases List.mem_append.1 hs with hs | hs
            · rw [hk, List.mem_singleton] at hs
              exact hs ▸ (reached_iff hF k).1 hkF
            · exact .root (Val.mem_addRefsOfList.2 (.inr hs))))
          rw [Marks.hasAny_iff.2 ⟨o, ho, this⟩] at hw
          cases hw.2
        · exact List.mem_reverse.2 ((mem_holders hF hh).2 (hr.mono fun _ hr => Val.mem_addRefsOfList.2 (.inr hr)))

/-! ## What changes -/

theorem field_setField {r s : Ref} {f g : Name} {v : Value M} (hk : M.kind σ r ≠ none) :
    M.field (M.setField σ r f v) s g = if s = r ∧ g = f then v else M.field σ s g := by
  by_cases hs : s = r
  · subst hs
    rw [M.laws.field_setField σ s f g v hk]
    simp
  · have h : M.fields (M.setField σ r f v) s = M.fields σ s := by
      refine (congrArg Contents.fields (M.laws.setField_eq σ r f v hk s)).trans ?_
      rw [ite_eq_right hs]; rfl
    rw [M.laws.fields_eq, M.laws.fields_eq, h]
    simp [hs]

/-- What §9.9.3 changes: the store `σ'` is `σ` but for ~empty~ where something was that is taken, and in the [[Value]] of an entry
whose [[Key]] is. -/
structure Emptied (isTaken : Value M → Bool) (σ σ' : M.Store) : Prop where
  field : ∀ r f, M.field σ' r f = M.field σ r f ∨
    M.field σ' r f = empty ∧ (isTaken (M.field σ r f) = true ∨ f = n%"Value" ∧ isTaken (M.field σ r n%"Key") = true)
  elems : ∀ r, M.elems σ' r = M.elems σ r ∨ M.elems σ' r = emptyMembers isTaken (M.elems σ r)
  same : ∀ r, M.contents σ' r = { M.contents σ r with fields := M.fields σ' r, elems := M.elems σ' r }

theorem Emptied.refl {isTaken : Value M → Bool} : Emptied isTaken σ σ := ⟨fun _ _ => .inl rfl, fun _ => .inl rfl, fun _ => rfl⟩

theorem emptyMembers_again {isTaken : Value M → Bool} (he : isTaken empty = false) :
    ∀ vs : List (Value M), emptyMembers isTaken (emptyMembers isTaken vs) = emptyMembers isTaken vs
  | [] => rfl
  | v :: vs => by
    simp only [emptyMembers, emptyMembers_again he vs, List.cons.injEq, and_true]
    cases h : isTaken v with
    | true => simp only [he]
    | false => simp only [h]

theorem Emptied.trans {isTaken : Value M → Bool} (he : isTaken empty = false) {σ₁ σ₂ σ₃ : M.Store} (h : Emptied isTaken σ₁ σ₂)
    (h' : Emptied isTaken σ₂ σ₃) : Emptied isTaken σ₁ σ₃ where
  field r f := by
    rcases h'.field r f with h₂ | ⟨h₂, ht⟩
    · rw [h₂]; exact h.field r f
    · refine .inr ⟨h₂, ?_⟩
      rcases ht with ht | ⟨hf, ht⟩
      · rcases h.field r f with h₁ | ⟨h₁, _⟩
        · rw [← h₁]; exact .inl ht
        · rw [h₁, he] at ht; cases ht
      · rcases h.field r n%"Key" with h₁ | ⟨h₁, _⟩
        · rw [← h₁]; exact .inr ⟨hf, ht⟩
        · rw [h₁, he] at ht; cases ht
  elems r := by
    rcases h.elems r with h₁ | h₁ <;> rcases h'.elems r with h₂ | h₂
    · exact .inl (h₂.trans h₁)
    · exact .inr (h₂.trans (by rw [h₁]))
    · exact .inr (h₂.trans h₁)
    · exact .inr (h₂.trans (by rw [h₁, emptyMembers_again he]))
  same r := by rw [h'.same r, h.same r]

theorem contents_emptyField {r s : Ref} {f : Name} : M.contents (emptyField r f σ) s =
    { M.contents σ s with fields := M.fields (emptyField r f σ) s } := by
  unfold emptyField
  split
  · next k hk =>
    have h := M.laws.setField_eq σ r f empty (by rw [hk]; simp) s
    have hf : M.fields (M.setField σ r f empty) s = _ := congrArg Contents.fields h
    rw [h]
    split
    · next hs => subst hs; rw [hf, ite_eq_left rfl]
    · next hs => rw [hf, ite_eq_right hs]
  · rfl

theorem elems_emptyField {r s : Ref} {f : Name} : M.elems (emptyField r f σ) s = M.elems σ s :=
  congrArg Contents.elems contents_emptyField

theorem field_emptyField {r s : Ref} {f g : Name} : M.field (emptyField r f σ) s g = M.field σ s g ∨
    s = r ∧ g = f ∧ M.field (emptyField r f σ) s g = empty := by
  unfold emptyField
  split
  · next k hk =>
    rw [field_setField (by rw [hk]; simp)]
    split
    · next h => exact .inr ⟨h.1, h.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem same_of_fields {σ' : M.Store} (h : ∀ r, M.contents σ' r = { M.contents σ r with fields := M.fields σ' r }) (r : Ref) :
    M.contents σ' r = { M.contents σ r with fields := M.fields σ' r, elems := M.elems σ' r } := by
  have he : M.elems σ' r = M.elems σ r := congrArg Contents.elems (h r)
  rw [he]; exact h r

theorem emptied_emptyTarget {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : Emptied isTaken σ (emptyTarget isTaken r σ) := by
  unfold emptyTarget
  split
  · next ht =>
    refine ⟨fun s f => ?_, fun s => .inl elems_emptyField, same_of_fields fun _ => contents_emptyField⟩
    rcases field_emptyField (σ := σ) (r := r) (s := s) (f := n%"WeakRefTarget") (g := f) with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr ⟨h, .inl ht⟩
  · exact .refl

theorem emptied_emptySet {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : Emptied isTaken σ (emptySet isTaken r σ) := by
  unfold emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      have h := M.laws.setElems_eq σ l (emptyMembers isTaken (M.elems σ l)) (by rw [hk]; simp)
      have hf : ∀ s, M.fields (M.setElems σ l (emptyMembers isTaken (M.elems σ l))) s = M.fields σ s := fun s => by
        refine (congrArg Contents.fields (h s)).trans ?_
        split
        · next hs => rw [hs]; rfl
        · rfl
      refine ⟨fun s f => .inl (by rw [M.laws.fields_eq, M.laws.fields_eq, hf]), fun s => ?_, fun s => ?_⟩
      · by_cases hs : s = l
        · subst hs
          refine .inr ((congrArg Contents.elems (h s)).trans ?_)
          rw [ite_eq_left rfl]
        · refine .inl ((congrArg Contents.elems (h s)).trans ?_)
          rw [ite_eq_right hs]
          rfl
      · have he := congrArg Contents.elems (h s)
        refine (h s).trans ?_
        rw [hf s, show M.elems (M.setElems σ l _) s = _ from he]
        split
        · next hs => subst hs; rfl
        · rfl
    · exact .refl
  · exact .refl

theorem emptied_entry {isTaken : Value M → Bool} {p : Ref} (ht : isTaken (M.field σ p n%"Key") = true) :
    Emptied isTaken σ (emptyField p n%"Value" (emptyField p n%"Key" σ)) := by
  refine ⟨fun s f => ?_, fun s => .inl (elems_emptyField.trans elems_emptyField), same_of_fields fun r => ?_⟩
  · rcases field_emptyField (σ := emptyField p n%"Key" σ) (r := p) (s := s) (f := n%"Value") (g := f) with h | ⟨rfl, rfl, h⟩
    · rw [h]
      rcases field_emptyField (σ := σ) (r := p) (s := s) (f := n%"Key") (g := f) with h | ⟨rfl, rfl, h⟩
      · exact .inl h
      · exact .inr ⟨h, .inl ht⟩
    · exact .inr ⟨h, .inr ⟨rfl, ht⟩⟩
  · rw [contents_emptyField, contents_emptyField]

theorem emptied_emptyEntries {isTaken : Value M → Bool} (he : isTaken empty = false) : ∀ (ps : List Ref) (σ : M.Store),
    Emptied isTaken σ (emptyEntries isTaken ps σ)
  | [], _ => .refl
  | p :: ps, σ => by
    unfold emptyEntries
    refine Emptied.trans he ?_ (emptied_emptyEntries he ps _)
    split
    · next h => exact emptied_entry h
    · exact .refl

theorem emptied_take {isTaken : Value M → Bool} (he : isTaken empty = false) : ∀ (rs : List Ref) (σ : M.Store),
    Emptied isTaken σ (take isTaken rs σ)
  | [], _ => .refl
  | r :: rs, σ => (((emptied_emptyTarget r σ).trans he (emptied_emptySet r _)).trans he (emptied_emptyEntries he _ _)).trans he
      (emptied_take he rs _)

/-- spec 013 FR5, §9.9.3: collecting takes what `together` says, and changes nothing else. -/
theorem collect_spec {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} {σ' : M.Store}
    (h : collect home σ roots chosen = some (registries, σ')) :
    ∃ t, together home σ roots chosen = some t ∧ Emptied t.isTaken σ σ' ∧ registries = t.holders.filter (hasTaken σ t.isTaken) := by
  unfold collect at h
  cases ht : together home σ roots chosen with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    cases h
    refine ⟨t, rfl, emptied_take ?_ _ _, rfl⟩
    cases hn : t.isTaken empty with
    | false => rfl
    | true => obtain ⟨⟨o, ho, _⟩, _⟩ := (together_spec ht).1 _ hn; cases ho

/-- A field that refers to something alive keeps its value. -/
theorem field_of_alive {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} {σ' : M.Store}
    (h : collect home σ roots chosen = some (registries, σ')) {r o : Ref} {f : Name} (hf : f ≠ n%"Value")
    (ho : o ∈ (M.field σ r f).refs) (ha : Alive home σ roots o) : M.field σ' r f = M.field σ r f := by
  obtain ⟨t, ht, hs, _⟩ := collect_spec h
  rcases hs.field r f with h | ⟨_, h | ⟨h, _⟩⟩
  · exact h
  · exact absurd ha (((together_spec ht).1 _ h).2 o ho)
  · exact absurd h hf

/-- §9.9.2: "Any element in _S_ is included in any agent's [[KeptAlive]] List" makes a set live. -/
theorem alive_of_keptAlive {callers : List (Frame M.toSorts)} {context : List Ref} {agent l o : Ref} {more : List Ref} {v : Value M}
    (ha : isForeign home σ agent = false) (hl : M.field σ agent n%"KeptAlive" = .list l) (hl' : isForeign home σ l = false)
    (hv : v ∈ M.elems σ l) (ho : o ∈ v.refs) :
    Alive home σ (roots callers context agent ++ more) o := by
  have h₀ : Alive home σ (roots callers context agent ++ more) agent := .root (List.mem_append_left _ (.head _))
  have h₁ : Alive home σ (roots callers context agent ++ more) l := .keeps h₀ ⟨ha, refers_of_field (f := n%"KeptAlive") (by decide)
    (by rw [hl]; exact .head _)⟩
  exact .keeps h₁ ⟨hl', .elem hv ho⟩

end Ecma.Machine.Garbage
