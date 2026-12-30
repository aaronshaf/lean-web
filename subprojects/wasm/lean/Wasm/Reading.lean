import Wasm.Reader

/-!
# Grammars with their readers

A `Reading` is a grammar together with a reader that accepts exactly what the grammar derives. Readings are put together as the productions of
the source are: one after the other, and by the byte that a production begins with. What such a reading derives can be read off, so that a
theorem that it is the production is a matter of writing the same thing in the other form (spec 016 FR2).
-/

namespace Wasm

structure Reading (α : Type) where
  read : Reader α
  derives : List Byte → α → Prop
  reads : ∀ n, Reads n read derives

namespace Reading

variable {α β γ δ ε : Type}

/-- The same reader for a grammar that says the same in other words. -/
@[inline] def of (r : Reading α) (G : List Byte → α → Prop) (same : ∀ bs v, r.derives bs v ↔ G bs v) : Reading α :=
  ⟨r.read, G, fun n => (r.reads n).congr same⟩

/-- No bytes. -/
def pure (v : α) : Reading α := ⟨.pure v, _, fun _ => .pure v⟩

def map (f : α → β) (r : Reading α) : Reading β := ⟨.map f r.read, _, fun n => (r.reads n).map f⟩

def map2 (f : α → β → γ) (r_1 : Reading α) (r_2 : Reading β) : Reading γ :=
  ⟨.map2 f r_1.read r_2.read, _, fun n => (r_1.reads n).map2 (r_2.reads n) f⟩

def map3 (f : α → β → γ → δ) (r_1 : Reading α) (r_2 : Reading β) (r_3 : Reading γ) : Reading δ :=
  ⟨.map3 f r_1.read r_2.read r_3.read, _, fun n => (r_1.reads n).map3 (r_2.reads n) (r_3.reads n) f⟩

def map4 (f : α → β → γ → δ → ε) (r_1 : Reading α) (r_2 : Reading β) (r_3 : Reading γ) (r_4 : Reading δ) : Reading ε :=
  ⟨.map4 f r_1.read r_2.read r_3.read r_4.read, _, fun n => (r_1.reads n).map4 (r_2.reads n) (r_3.reads n) (r_4.reads n) f⟩

/-- A value that has to be something else too. -/
def check (r : Reading α) (f : α → Option β) (why : Malformed) : Reading β := ⟨.check r.read f why, _, fun n => (r.reads n).check f why⟩

/-- What is read next depends on a value. -/
def bind (r : Reading α) (f : α → Reading β) : Reading β :=
  ⟨.bind r.read fun v => (f v).read, _, fun n => (r.reads n).bind fun v => (f v).reads n⟩

/-- Nothing: this is wrong. -/
def refuse (why : Malformed) : Reading α := ⟨.refuse why, _, fun _ => .refuse why⟩

/-! What each of them derives. -/

theorem pure_intro {v : α} : (pure v).derives [] v := ⟨rfl, rfl⟩

theorem map_intro {f : α → β} {r : Reading α} {bs : List Byte} {v : α} (g : r.derives bs v) : (map f r).derives bs (f v) := ⟨v, g, rfl⟩

theorem map2_intro {f : α → β → γ} {r_1 : Reading α} {r_2 : Reading β} {bs_1 bs_2 : List Byte} {x : α} {y : β} (g_1 : r_1.derives bs_1 x)
    (g_2 : r_2.derives bs_2 y) : (map2 f r_1 r_2).derives (bs_1 ++ bs_2) (f x y) := ⟨x, y, bs_1, bs_2, rfl, g_1, g_2, rfl⟩

theorem map3_intro {f : α → β → γ → δ} {r_1 : Reading α} {r_2 : Reading β} {r_3 : Reading γ} {bs_1 bs_2 bs_3 : List Byte} {x : α} {y : β} {z : γ}
    (g_1 : r_1.derives bs_1 x) (g_2 : r_2.derives bs_2 y) (g_3 : r_3.derives bs_3 z) :
    (map3 f r_1 r_2 r_3).derives (bs_1 ++ bs_2 ++ bs_3) (f x y z) := ⟨x, y, z, bs_1, bs_2, bs_3, rfl, g_1, g_2, g_3, rfl⟩

theorem map4_intro {f : α → β → γ → δ → ε} {r_1 : Reading α} {r_2 : Reading β} {r_3 : Reading γ} {r_4 : Reading δ} {bs_1 bs_2 bs_3 bs_4 : List Byte}
    {x : α} {y : β} {z : γ} {u : δ} (g_1 : r_1.derives bs_1 x) (g_2 : r_2.derives bs_2 y) (g_3 : r_3.derives bs_3 z) (g_4 : r_4.derives bs_4 u) :
    (map4 f r_1 r_2 r_3 r_4).derives (bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (f x y z u) :=
  ⟨x, y, z, u, bs_1, bs_2, bs_3, bs_4, rfl, g_1, g_2, g_3, g_4, rfl⟩

theorem check_intro {r : Reading α} {f : α → Option β} {why : Malformed} {bs : List Byte} {v : α} {w : β} (g : r.derives bs v) (h : f v = some w) :
    (check r f why).derives bs w := ⟨v, g, h⟩

end Reading

/-! ## Productions by their first byte -/

/-- A production that begins with a byte: how the rest of it is read, and that it is one of the grammar's. -/
structure Row {α : Type} (G : List Byte → α → Prop) where
  first : Byte
  rest : Reading α
  sound : ∀ bs v, rest.derives bs v → G (first :: bs) v

variable {α : Type} {G : List Byte → α → Prop}

/-- A production that is one byte. -/
def Row.byte (b : Byte) (v : α) (g : G [b] v) : Row G := ⟨b, .pure v, by rintro _ _ ⟨rfl, rfl⟩; exact g⟩

/-- The rows have every string of the grammar. -/
def Complete (rows : List (Row G)) : Prop :=
  ∀ bs v, G bs v → ∃ b rest row, bs = b :: rest ∧ rows.find? (·.first == b) = some row ∧ row.rest.derives rest v

theorem Complete.intro {rows : List (Row G)} {b : Byte} {rest : List Byte} {v : α} {row : Row G} (found : rows.find? (·.first == b) = some row)
    (d : row.rest.derives rest v) :
    ∃ b' rest' row, b :: rest = b' :: rest' ∧ rows.find? (·.first == b') = some row ∧ row.rest.derives rest' v := ⟨b, rest, row, rfl, found, d⟩

/-- By the first byte. `why` says what is wrong with one that no production has. -/
def byFirst (rows : List (Row G)) (why : Byte → Malformed) : Reader α := fun a i =>
  if h : i < a.size then
    match rows.find? (·.first == a[i]) with
    | some row => row.rest.read a (i + 1)
    | none => .fail (why a[i]) i
  else .fail .unexpectedEnd i

theorem reads_byFirst {rows : List (Row G)} (complete : Complete rows) (why : Byte → Malformed) (n : Nat) : Reads n (byFirst rows why) G := by
  intro a i hi low v j
  unfold byFirst
  constructor
  · intro h
    split at h
    · next inside =>
      split at h
      · next row found =>
        obtain ⟨bs, s, d⟩ := (row.rest.reads n a (i + 1) (by omega) (by omega) v j).mp h
        have e : row.first = a[i] := by simpa using List.find?_some found
        exact ⟨a[i] :: bs, Span.cons.mpr ⟨inside, rfl, s⟩, e ▸ row.sound bs v d⟩
      · cases h
    · cases h
  · rintro ⟨bs, s, g⟩
    obtain ⟨b, rest, row, rfl, found, d⟩ := complete bs v g
    obtain ⟨inside, rfl, s'⟩ := Span.cons.mp s
    rw [dite_eq_left inside]
    simp only [found]
    exact (row.rest.reads n a (i + 1) (by omega) (by omega) v j).mpr ⟨rest, s', d⟩

/-- A grammar with such rows. -/
def Reading.byFirst (rows : List (Row G)) (why : Byte → Malformed) (complete : Complete rows) : Reading α :=
  ⟨Wasm.byFirst rows why, G, reads_byFirst complete why⟩

/-! ## One of two grammars, told apart by the first byte -/

/-- Every string of the grammar begins with such a byte. -/
def Begins (G : List Byte → α → Prop) (p : Byte → Bool) : Prop := ∀ bs v, G bs v → ∃ b rest, bs = b :: rest ∧ p b = true

/-- The first one where the next byte is one that its strings begin with, and else the second one. -/
def Reader.either (p : Byte → Bool) (r_1 r_2 : Reader α) : Reader α := fun a i =>
  if h : i < a.size then if p a[i] then r_1 a i else r_2 a i else .fail .unexpectedEnd i

theorem Reads.either {n : Nat} {p : Byte → Bool} {r_1 r_2 : Reader α} {G H : List Byte → α → Prop} (h_1 : Reads n r_1 G) (h_2 : Reads n r_2 H)
    (first : Begins G p) (second : Begins H fun b => !p b) : Reads n (Reader.either p r_1 r_2) fun bs v => G bs v ∨ H bs v := by
  intro a i hi low v j
  unfold Reader.either
  -- Where bytes begin with one that is not the grammar's, it does not have them.
  constructor
  · intro h
    split at h
    · split at h
      · obtain ⟨bs, s, g⟩ := (h_1 a i hi low v j).mp h; exact ⟨bs, s, .inl g⟩
      · obtain ⟨bs, s, g⟩ := (h_2 a i hi low v j).mp h; exact ⟨bs, s, .inr g⟩
    · cases h
  · rintro ⟨bs, s, g | g⟩
    · obtain ⟨b, rest, rfl, hb⟩ := first bs v g
      obtain ⟨inside, rfl, _⟩ := Span.cons.mp s
      rw [dite_eq_left inside, ite_eq_left hb]
      exact (h_1 a i hi low v j).mpr ⟨_, s, g⟩
    · obtain ⟨b, rest, rfl, hb⟩ := second bs v g
      obtain ⟨inside, rfl, _⟩ := Span.cons.mp s
      rw [dite_eq_left inside, ite_eq_right (by simpa using hb)]
      exact (h_2 a i hi low v j).mpr ⟨_, s, g⟩

def Reading.either (p : Byte → Bool) (r_1 r_2 : Reading α) (first : Begins r_1.derives p) (second : Begins r_2.derives fun b => !p b) : Reading α :=
  ⟨.either p r_1.read r_2.read, _, fun n => (r_1.reads n).either (r_2.reads n) first second⟩

end Wasm
