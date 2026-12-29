import EcmaEngine.Trie

/-!
# Lists of pairs, and tables with many keys

What an object or an Environment Record has is a list of pairs, a key with its value, in the order in which the keys were added. `lookup`,
`write` and `erase` say what finding, setting and removing one are. They go through the list, which is the fastest way for the few keys
that nearly every object has.

With more keys the same is a `Table`. Its pairs have numbers, and an index has the numbers of the pairs whose keys have the same hash, so
finding one and adding one take a number of steps that hardly grows with the table (spec 011 FR3). A pair is part of the table when looking
for its key finds it. So every value of the type is a table, whatever is in it, and nothing has to be proved of one to have it. When its
numbers are used up it is made anew, with room for twice as many: that forgets the pairs whose keys were removed.
-/

namespace EcmaEngine

section Pairs
variable {κ α : Type} (same : κ → κ → Bool)

/-- The value of the first pair with a key. -/
@[specialize] def lookup (k : κ) : List (κ × α) → Option α
  | [] => none
  | (j, v) :: ps => match same k j with
    | true => some v
    | false => lookup k ps

/-- The pairs with the value at a key replaced, or added at the end. -/
@[specialize] def write (k : κ) (v : α) : List (κ × α) → List (κ × α)
  | [] => [(k, v)]
  | (j, w) :: ps => match same k j with
    | true => (j, v) :: ps
    | false => (j, w) :: write k v ps

/-- `write` in a loop. -/
@[specialize] def writeLoop (k : κ) (v : α) : (done ps : List (κ × α)) → List (κ × α)
  | done, [] => ((k, v) :: done).reverse
  | done, (j, w) :: ps => match same k j with
    | true => done.reverseAux ((j, v) :: ps)
    | false => writeLoop k v ((j, w) :: done) ps

theorem writeLoop_eq (k : κ) (v : α) : ∀ ps done : List (κ × α), writeLoop same k v done ps = done.reverse ++ write same k v ps
  | [], done => by simp [writeLoop, write]
  | (j, w) :: ps, done => by
    rw [writeLoop, write]
    split
    · simp [List.reverseAux_eq]
    · rw [writeLoop_eq k v ps]; simp

@[specialize] def writeByLoop (k : κ) (v : α) (ps : List (κ × α)) : List (κ × α) := writeLoop same k v [] ps

@[csimp] theorem write_eq : @write = @writeByLoop := by
  funext κ α same k v ps; rw [writeByLoop, writeLoop_eq]; rfl

/-- The pairs without those of a key. -/
@[specialize] def erase (k : κ) : List (κ × α) → List (κ × α)
  | [] => []
  | (j, w) :: ps => match same j k with
    | true => erase k ps
    | false => (j, w) :: erase k ps

/-- `erase` in a loop. -/
@[specialize] def eraseLoop (k : κ) : (done ps : List (κ × α)) → List (κ × α)
  | done, [] => done.reverse
  | done, (j, w) :: ps => match same j k with
    | true => eraseLoop k done ps
    | false => eraseLoop k ((j, w) :: done) ps

theorem eraseLoop_eq (k : κ) : ∀ ps done : List (κ × α), eraseLoop same k done ps = done.reverse ++ erase same k ps
  | [], done => by simp [eraseLoop, erase]
  | (j, w) :: ps, done => by
    rw [eraseLoop, erase]
    split <;> rw [eraseLoop_eq k ps] <;> simp

@[specialize] def eraseByLoop (k : κ) (ps : List (κ × α)) : List (κ × α) := eraseLoop same k [] ps

@[csimp] theorem erase_eq : @erase = @eraseByLoop := by
  funext κ α same k ps; rw [eraseByLoop, eraseLoop_eq]; rfl

/-- What a comparison of keys has to be for the operations above to be those of a map. -/
structure Lawful : Prop where
  refl : ∀ a, same a a = true
  symm : ∀ a b, same a b = same b a
  trans : ∀ a b c, same a b = true → same b c = true → same a c = true

variable {same}

theorem Lawful.congr (h : Lawful same) {a b : κ} (hab : same a b = true) (c : κ) :
    same a c = same b c := by
  cases hbc : same b c with
  | true => exact h.trans a b c hab hbc
  | false =>
    cases hac : same a c with
    | false => rfl
    | true => rw [← hbc]; exact (h.trans b a c (h.symm a b ▸ hab) hac).symm

theorem lookup_write (h : Lawful same) (k : κ) (v : α) (ps : List (κ × α)) (j : κ) :
    lookup same j (write same k v ps) = if same j k then some v else lookup same j ps := by
  induction ps with
  | nil => simp only [write, lookup]; split <;> simp_all
  | cons p ps ih =>
    obtain ⟨i, w⟩ := p
    simp only [write]
    cases hk : same k i with
    | true =>
      simp only [lookup]
      rw [← h.symm i j, ← h.congr hk j, h.symm k j]
      cases same j k <;> rfl
    | false =>
      simp only [lookup]
      cases hj : same j i with
      | false => simp only [ih]
      | true =>
        have : same j k = false := by
          rw [h.congr hj k, h.symm i k]; exact hk
        simp [this]

theorem lookup_erase (h : Lawful same) (k : κ) (ps : List (κ × α)) (j : κ) :
    lookup same j (erase same k ps) = if same j k then none else lookup same j ps := by
  induction ps with
  | nil => simp [erase, lookup]
  | cons p ps ih =>
    obtain ⟨i, w⟩ := p
    simp only [erase]
    cases hk : same i k with
    | true =>
      simp only [ih, lookup]
      cases hj : same j i with
      | false => rfl
      | true => rw [h.congr hj k, hk]; rfl
    | false =>
      simp only [lookup, ih]
      cases hj : same j i with
      | false => rfl
      | true => rw [h.congr hj k, hk]; rfl

theorem exists_of_lookup {k : κ} {a : α} : ∀ {ps : List (κ × α)}, lookup same k ps = some a → ∃ j, (j, a) ∈ ps
  | [], h => by cases h
  | (j, b) :: ps, h => by
    unfold lookup at h
    split at h
    · cases h; exact ⟨j, .head _⟩
    · exact (exists_of_lookup h).imp fun _ => .tail _

theorem isSome_lookup (k : κ) (ps : List (κ × α)) :
    (lookup same k ps).isSome = (ps.map Prod.fst).any (same k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, List.map_cons, List.any_cons]
    cases same k p.1 <;> simp [ih]

theorem keys_write (k : κ) (v : α) (ps : List (κ × α)) :
    (write same k v ps).map Prod.fst =
      if (ps.map Prod.fst).any (same k) then ps.map Prod.fst else ps.map Prod.fst ++ [k] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [write, List.map_cons, List.any_cons]
    cases same k p.1 with
    | true => simp
    | false =>
      simp only [List.map_cons, ih, Bool.false_or]
      split <;> simp

theorem keys_erase (k : κ) (ps : List (κ × α)) :
    (erase same k ps).map Prod.fst = (ps.map Prod.fst).filter fun j => !same j k := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [erase, List.map_cons, List.filter_cons]
    cases same p.1 k <;> simp [ih]

theorem lookup_iff (hs : ∀ a b, same a b = true ↔ a = b) {k : κ} {a : α} :
    ∀ {ps : List (κ × α)}, (ps.map (·.1)).Nodup → (lookup same k ps = some a ↔ (k, a) ∈ ps)
  | [], _ => by simp [lookup]
  | (j, w) :: ps, h => by
    rw [List.map_cons, List.nodup_cons] at h
    unfold lookup
    split
    · next hj =>
      have hj := (hs _ _).1 hj; subst hj
      constructor
      · intro e; cases e; exact .head _
      · intro e
        cases e with
        | head => rfl
        | tail _ e => exact absurd (List.mem_map.2 ⟨_, e, rfl⟩) h.1
    · next hj =>
      rw [lookup_iff hs h.2, List.mem_cons]
      constructor
      · exact .inr
      · rintro (e | e)
        · cases e; rw [(hs k k).2 rfl] at hj; cases hj
        · exact e

theorem write_new (k : κ) (a : α) : ∀ {ps : List (κ × α)}, (∀ p ∈ ps, same k p.1 = false) → write same k a ps = ps ++ [(k, a)]
  | [], _ => rfl
  | (j, w) :: ps, h => by
    rw [write, h (j, w) (.head _)]
    exact congrArg _ (write_new k a fun p hp => h p (.tail _ hp))

theorem write_old (hs : ∀ a b, same a b = true ↔ a = b) {k : κ} (a : α) :
    ∀ {ps : List (κ × α)}, (ps.map (·.1)).Nodup → k ∈ ps.map (·.1) →
      write same k a ps = ps.map fun p => if same k p.1 then (p.1, a) else p
  | [], _, h => by cases h
  | (j, w) :: ps, h, hk => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.mem_cons] at hk
    rw [write, List.map_cons]
    split
    · next hj =>
      have hj := (hs _ _).1 hj; subst hj
      rw [ite_eq_left ((hs k k).2 rfl)]
      refine congrArg _ (Eq.symm ?_)
      conv => rhs; rw [← List.map_id ps]
      refine List.map_congr_left fun p hp => ?_
      rw [ite_eq_right]; · rfl
      intro e
      exact h.1 (List.mem_map.2 ⟨p, hp, ((hs _ _).1 e).symm⟩)
    · next hj =>
      rw [ite_eq_right (by rw [hj]; exact Bool.false_ne_true)]
      refine congrArg _ (write_old hs a h.2 (hk.resolve_left ?_))
      rintro rfl; rw [(hs k k).2 rfl] at hj; cases hj

theorem erase_eq_filter (k : κ) : ∀ ps : List (κ × α), erase same k ps = ps.filter fun p => !same p.1 k
  | [] => rfl
  | (j, w) :: ps => by
    rw [erase, List.filter_cons]
    cases same j k <;> simp [erase_eq_filter k ps]

end Pairs

/-- Pairs with an index. -/
structure Table (κ α : Type) where
  /-- How many numbers there are. The hashes are taken modulo this. -/
  room : Nat
  /-- The number of the next pair. -/
  next : Nat
  pairs : Trie (κ × α)
  /-- The numbers of pairs, by the hash of their keys. -/
  index : Trie (List Nat)
deriving DecidableEq

namespace Table

variable {κ α : Type} (same : κ → κ → Bool) (hash : κ → Nat)

def bucket (t : Table κ α) (h : Nat) : List Nat :=
  match t.index.get? h with
  | some is => is
  | none => []

/-- Where the index has the numbers for a key. -/
@[specialize] def place (t : Table κ α) (k : κ) : Nat := Nat.mod (hash k) t.room

/-- Whether the pair with a number is there and has this key. -/
@[specialize] def hasKey (t : Table κ α) (k : κ) (i : Nat) : Bool :=
  match Nat.blt i t.next with
  | true => match t.pairs.get? i with
    | some (j, _) => same k j
    | none => false
  | false => false

/-- The number of the pair with a key. -/
@[specialize] def find? (t : Table κ α) (k : κ) : Option Nat := (t.bucket (t.place hash k)).find? (t.hasKey same k)

/-- The value at a key. -/
@[specialize] def get? (t : Table κ α) (k : κ) : Option α :=
  match t.find? same hash k with
  | some i => (t.pairs.get? i).map (·.2)
  | none => none

/-- The pair with a number, when it is part of the table. -/
@[specialize] def live (t : Table κ α) (i : Nat) : Option (κ × α) :=
  match t.pairs.get? i with
  | some p => match t.find? same hash p.1 with
    | some j => match Nat.beq j i with
      | true => some p
      | false => none
    | none => none
  | none => none

/-- The pairs, in order. -/
@[specialize] def toList (t : Table κ α) : List (κ × α) := (List.range t.next).filterMap (t.live same hash)

/-- The table with one pair more, whose key is new. -/
@[specialize] def add (t : Table κ α) (k : κ) (a : α) : Table κ α :=
  { t with next := t.next + 1, pairs := t.pairs.insert (k, a) t.next
           index := t.index.insert (t.bucket (t.place hash k) ++ [t.next]) (t.place hash k) }

/-- The table with some pairs more, whose keys are new. -/
@[specialize] def addAll (t : Table κ α) : List (κ × α) → Table κ α
  | [] => t
  | (k, a) :: ps => addAll (t.add hash k a) ps

/-- The table with these pairs, and room for as many more. -/
@[specialize] def ofList (ps : List (κ × α)) : Table κ α := addAll hash ⟨2 * ps.length + 1, 0, .leaf, .leaf⟩ ps

/-- The table with a value at a key: in its place, or at the end. -/
@[specialize] def set (t : Table κ α) (k : κ) (a : α) : Table κ α :=
  match t.find? same hash k with
  | some i => { t with pairs := t.pairs.modify (fun p => (p.1, a)) i }
  | none => match Nat.blt t.next t.room with
    | true => t.add hash k a
    | false => (ofList hash (t.toList same hash)).add hash k a

/-- The table without a key. -/
@[specialize] def remove (t : Table κ α) (k : κ) : Table κ α :=
  { t with index := t.index.insert ((t.bucket (t.place hash k)).filter fun i => !t.hasKey same k i) (t.place hash k) }

/-! ## What they give -/

variable {same hash}

theorem filterMap_congr {β γ : Type} {f g : β → Option γ} : ∀ {l : List β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (.head _), filterMap_congr fun y hy => h y (.tail _ hy)]

theorem hasKey_iff (hs : ∀ a b, same a b = true ↔ a = b) {t : Table κ α} {k : κ} {i : Nat} :
    t.hasKey same k i = true ↔ i < t.next ∧ ∃ a, t.pairs.get? i = some (k, a) := by
  unfold hasKey
  cases hi : Nat.blt i t.next with
  | false =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    rw [Nat.blt_eq.mpr h.1] at hi; cases hi
  | true =>
    have hi := Nat.blt_eq.mp hi
    cases hp : t.pairs.get? i with
    | none => exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
    | some p =>
      obtain ⟨j, a⟩ := p
      refine (hs k j).trans ⟨fun h => ⟨hi, a, by rw [h]⟩, fun ⟨_, _, h⟩ => ?_⟩
      cases h; rfl

/-- What is found has the key. -/
theorem of_find? (hs : ∀ a b, same a b = true ↔ a = b) {t : Table κ α} {k : κ} {i : Nat} (h : t.find? same hash k = some i) :
    i < t.next ∧ ∃ a, t.pairs.get? i = some (k, a) :=
  (hasKey_iff hs).1 (List.find?_some h)

theorem live_iff {t : Table κ α} {i : Nat} {p : κ × α} :
    t.live same hash i = some p ↔ t.pairs.get? i = some p ∧ t.find? same hash p.1 = some i := by
  unfold live
  split
  · next q hq =>
    rw [hq, Option.some.injEq]
    split
    · next j hj =>
      split
      · next hb =>
        have := Nat.eq_of_beq_eq_true hb; subst this
        rw [Option.some.injEq]
        exact ⟨fun h => ⟨h, h ▸ hj⟩, fun h => h.1⟩
      · next hb =>
        refine ⟨fun h => (by cases h), fun ⟨h, h'⟩ => ?_⟩
        subst h; rw [hj] at h'; cases h'
        rw [Nat.beq_refl] at hb; cases hb
    · next hj => exact ⟨fun h => (by cases h), fun ⟨h, h'⟩ => by subst h; rw [hj] at h'; cases h'⟩
  · next hq => exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => by rw [hq] at h; cases h⟩

theorem mem_toList (hs : ∀ a b, same a b = true ↔ a = b) {t : Table κ α} {k : κ} {a : α} :
    (k, a) ∈ t.toList same hash ↔ t.get? same hash k = some a := by
  unfold toList get?
  simp only [List.mem_filterMap, List.mem_range, live_iff]
  constructor
  · rintro ⟨i, _, hp, hf⟩
    rw [hf]; show (t.pairs.get? i).map _ = _; rw [hp]; rfl
  · intro h
    split at h
    · next i hf =>
      obtain ⟨hi, b, hp⟩ := of_find? hs hf
      rw [hp] at h; cases h
      exact ⟨i, hi, hp, hf⟩
    · cases h

/-- Each key is there once. -/
theorem nodup (t : Table κ α) : ((t.toList same hash).map (·.1)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.filterMap _ (fun i j hij p hp q hq e => ?_) (List.nodup_range (n := t.next))
  have h := (live_iff.1 hp).2
  rw [e, (live_iff.1 hq).2] at h
  exact hij (Option.some.inj h).symm

/-- spec 011 FR18, FR3: a key is found in a table as in the list of its pairs. -/
theorem found_as_in_the_list (hs : ∀ a b, same a b = true ↔ a = b) (t : Table κ α) (k : κ) :
    t.get? same hash k = lookup same k (t.toList same hash) :=
  Option.ext fun _ => (mem_toList hs).symm.trans (lookup_iff hs t.nodup).symm

theorem mem_keys (hs : ∀ a b, same a b = true ↔ a = b) {t : Table κ α} {k : κ} :
    k ∈ (t.toList same hash).map (·.1) ↔ t.find? same hash k ≠ none := by
  constructor
  · intro h
    obtain ⟨⟨j, a⟩, hm, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
    rw [(live_iff.1 hi).2]; exact nofun
  · intro h
    cases hf : t.find? same hash k with
    | none => exact absurd hf h
    | some i =>
      obtain ⟨hi, a, hp⟩ := of_find? hs hf
      exact List.mem_map.2 ⟨(k, a), List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, live_iff.2 ⟨hp, hf⟩⟩, rfl⟩

theorem bucket_insert (t : Trie (List Nat)) (is : List Nat) (h j : Nat) :
    (match (t.insert is h).get? j with | some is => is | none => []) =
      if j = h then is else match t.get? j with | some is => is | none => [] := by
  rw [Trie.get?_insert]
  by_cases e : j = h
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]

open Classical in
theorem find?_add (hs : ∀ a b, same a b = true ↔ a = b) {t : Table κ α} {k : κ} (a : α) (hk : t.find? same hash k = none) (j : κ) :
    (t.add hash k a).find? same hash j = if j = k then some t.next else t.find? same hash j := by
  have old (i : Nat) (hi : i ≠ t.next) : (t.add hash k a).hasKey same j i = t.hasKey same j i := by
    rw [Bool.eq_iff_iff, hasKey_iff hs, hasKey_iff hs]
    show i < t.next + 1 ∧ (∃ b, (t.pairs.insert (k, a) t.next).get? i = _) ↔ _
    rw [Trie.get?_insert, ite_eq_right hi, show i < t.next + 1 ↔ i < t.next by omega]
  have new : (t.add hash k a).hasKey same j t.next = true ↔ j = k := by
    rw [hasKey_iff hs]
    show t.next < t.next + 1 ∧ (∃ b, (t.pairs.insert (k, a) t.next).get? t.next = _) ↔ _
    rw [Trie.get?_insert, ite_eq_left rfl]
    exact ⟨fun ⟨_, _, h⟩ => by cases h; rfl, fun h => ⟨Nat.lt_succ_self _, a, by rw [h]⟩⟩
  have none_ : t.hasKey same j t.next = false := by
    rw [← Bool.not_eq_true, hasKey_iff hs]; exact fun h => Nat.lt_irrefl _ h.1
  have hb : (t.add hash k a).bucket ((t.add hash k a).place hash j) =
      if t.place hash j = t.place hash k then t.bucket (t.place hash k) ++ [t.next] else t.bucket (t.place hash j) :=
    bucket_insert ..
  unfold find?
  rw [hb]
  by_cases e : j = k
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hk : ∀ i ∈ t.bucket (t.place hash j), t.hasKey same j i = false := by
      intro i hi; rw [← Bool.not_eq_true]; exact List.find?_eq_none.1 hk i hi
    generalize t.bucket (t.place hash j) = is at hk
    induction is with
    | nil => rw [List.nil_append, List.find?_cons, new.2 rfl]
    | cons i is ih =>
      rw [List.cons_append, List.find?_cons]
      by_cases hi : i = t.next
      · rw [hi, new.2 rfl]
      · rw [old i hi, hk i (.head _)]; exact ih fun i hi => hk i (.tail _ hi)
  · rw [ite_eq_right e]
    have hn : (t.add hash k a).hasKey same j t.next = false := by rw [← Bool.not_eq_true, new]; exact e
    have hall : (t.add hash k a).hasKey same j = t.hasKey same j := by
      funext i
      by_cases hi : i = t.next
      · rw [hi, hn, none_]
      · exact old i hi
    rw [hall]
    split
    · next h => rw [h, List.find?_append, List.find?_cons, none_]; simp
    · rfl

/-- A pair whose key is new comes last. -/
theorem toList_add (hs : ∀ a b, same a b = true ↔ a = b) {t : Table κ α} {k : κ} (a : α) (hk : t.find? same hash k = none) :
    (t.add hash k a).toList same hash = t.toList same hash ++ [(k, a)] := by
  have here : (t.add hash k a).live same hash t.next = some (k, a) := by
    rw [live_iff, find?_add hs a hk, ite_eq_left rfl]
    exact ⟨(Trie.get?_insert ..).trans (ite_eq_left rfl), rfl⟩
  show (List.range (t.next + 1)).filterMap _ = _
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, here, List.filterMap_nil]
  congr 1
  refine filterMap_congr fun i hi => Option.ext fun p => ?_
  have hi := Nat.ne_of_lt (List.mem_range.1 hi)
  rw [live_iff, live_iff, find?_add hs a hk,
    show (t.add hash k a).pairs.get? i = t.pairs.get? i from (Trie.get?_insert ..).trans (ite_eq_right hi)]
  refine and_congr_right fun _ => ?_
  split
  · next e => rw [e, hk]; exact ⟨fun h => absurd (Option.some.inj h).symm hi, nofun⟩
  · rfl

theorem toList_addAll (hs : ∀ a b, same a b = true ↔ a = b) : ∀ (ps : List (κ × α)) (t : Table κ α),
    ((t.toList same hash ++ ps).map (·.1)).Nodup → (t.addAll hash ps).toList same hash = t.toList same hash ++ ps
  | [], t, _ => (List.append_nil _).symm
  | (k, a) :: ps, t, h => by
    have hk : t.find? same hash k = none := by
      by_cases e : t.find? same hash k = none
      · exact e
      · rw [List.map_append, List.nodup_append] at h
        exact absurd rfl (h.2.2 k ((mem_keys hs).2 e) k (.head _))
    have e := toList_add hs a hk
    rw [addAll, toList_addAll hs ps _ (by rw [e, List.append_assoc]; exact h), e, List.append_assoc]; rfl

theorem toList_ofList (hs : ∀ a b, same a b = true ↔ a = b) {ps : List (κ × α)} (h : (ps.map (·.1)).Nodup) :
    (ofList hash ps).toList same hash = ps := toList_addAll hs ps _ h

/-- spec 011 FR18, FR3: a value is set in a table as in the list of its pairs. -/
theorem toList_set (hs : ∀ a b, same a b = true ↔ a = b) (t : Table κ α) (k : κ) (a : α) :
    (t.set same hash k a).toList same hash = write same k a (t.toList same hash) := by
  unfold set
  split
  · next i hf =>
    obtain ⟨_, b, hb⟩ := of_find? hs hf
    rw [write_old hs a t.nodup ((mem_keys hs).2 (by rw [hf]; exact nofun))]
    have hkey (j : κ) : ({ t with pairs := t.pairs.modify (fun p => (p.1, a)) i } : Table κ α).hasKey same j = t.hasKey same j := by
      funext n
      show (match Nat.blt n t.next with | true => _ | false => false) = _
      unfold hasKey
      rw [Trie.get?_modify]
      by_cases e : n = i
      · rw [ite_eq_left e]; cases t.pairs.get? n <;> rfl
      · rw [ite_eq_right e]
    have hfind (j : κ) : ({ t with pairs := t.pairs.modify (fun p => (p.1, a)) i } : Table κ α).find? same hash j =
        t.find? same hash j := by
      unfold find?; rw [hkey]; rfl
    unfold toList
    rw [List.map_filterMap]
    refine filterMap_congr fun n _ => Option.ext fun p => ?_
    rw [live_iff, hfind, show ({ t with pairs := t.pairs.modify (fun p => (p.1, a)) i } : Table κ α).pairs.get? n = _ from Trie.get?_modify ..,
      Option.map_eq_some_iff]
    constructor
    · intro ⟨h, h'⟩
      split at h
      · next e =>
        subst e
        rw [hb] at h; cases h
        exact ⟨(k, b), live_iff.2 ⟨hb, hf⟩, ite_eq_left ((hs k k).2 rfl)⟩
      · next e =>
        refine ⟨p, live_iff.2 ⟨h, h'⟩, ite_eq_right fun hk => ?_⟩
        rw [← (hs _ _).1 hk, hf] at h'
        exact e (Option.some.inj h').symm
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h, h'⟩ := live_iff.1 hq
      by_cases hk : same k q.1 = true
      · have e := (hs _ _).1 hk
        rw [ite_eq_left hk]
        rw [← e, hf] at h'; cases h'
        exact ⟨by rw [ite_eq_left rfl, h]; rfl, by rw [← e]; exact hf⟩
      · rw [ite_eq_right hk]
        refine ⟨?_, h'⟩
        rw [ite_eq_right, h]
        rintro rfl
        rw [hb] at h; cases h
        exact hk ((hs k k).2 rfl)
  · next hk =>
    have no : ∀ p ∈ t.toList same hash, same k p.1 = false := fun p hp => by
      rw [← Bool.not_eq_true]; intro e
      exact (mem_keys hs).1 (List.mem_map.2 ⟨p, hp, ((hs _ _).1 e).symm⟩) hk
    rw [write_new k a no]
    split
    · exact toList_add hs a hk
    · have e := toList_ofList (hash := hash) hs (t.nodup (same := same) (hash := hash))
      rw [toList_add hs a, e]
      by_cases h : (ofList hash (t.toList same hash)).find? same hash k = none
      · exact h
      · have := (mem_keys hs).2 h
        rw [e] at this
        exact absurd hk ((mem_keys hs).1 this)

/-- spec 011 FR18, FR3: a key is removed from a table as from the list of its pairs. -/
theorem toList_remove (hs : ∀ a b, same a b = true ↔ a = b) (t : Table κ α) (k : κ) :
    (t.remove same hash k).toList same hash = erase same k (t.toList same hash) := by
  have hb (j : κ) : (t.remove same hash k).bucket ((t.remove same hash k).place hash j) =
      if t.place hash j = t.place hash k then (t.bucket (t.place hash k)).filter fun i => !t.hasKey same k i
      else t.bucket (t.place hash j) := bucket_insert ..
  have hfind (j : κ) : (t.remove same hash k).find? same hash j = open Classical in if j = k then none else t.find? same hash j := by
    unfold find?
    rw [hb, show (t.remove same hash k).hasKey same j = t.hasKey same j from rfl]
    by_cases e : j = k
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl, List.find?_eq_none]
      intro i hi h
      have := (List.mem_filter.1 hi).2
      rw [h] at this; cases this
    · rw [ite_eq_right e]
      split
      · next h =>
        rw [h, List.find?_filter]
        congr 1; funext i
        cases hi : t.hasKey same j i with
        | false => simp
        | true =>
          obtain ⟨_, a, ha⟩ := (hasKey_iff hs).1 hi
          have : t.hasKey same k i = false := by
            rw [← Bool.not_eq_true]; intro h'
            obtain ⟨_, b, hb⟩ := (hasKey_iff hs).1 h'
            rw [ha] at hb; cases hb; exact e rfl
          simp [this]
      · rfl
  rw [erase_eq_filter]
  unfold toList
  rw [List.filter_filterMap]
  refine filterMap_congr fun n _ => Option.ext fun p => ?_
  rw [live_iff, hfind, Option.filter_eq_some_iff, live_iff]
  show t.pairs.get? n = some p ∧ _ ↔ _
  by_cases e : p.1 = k
  · rw [ite_eq_left e, e, (hs k k).2 rfl]; simp
  · rw [ite_eq_right e]
    have : same p.1 k = false := by rw [← Bool.not_eq_true, hs]; exact e
    simp [this]

end Table

end EcmaEngine
