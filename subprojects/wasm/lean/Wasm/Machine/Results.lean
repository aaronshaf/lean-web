/-!
# Results by number

Where the specification leaves the result of an operator open, the source has a list of all that it can be. That can be every NaN of a type, up to 2^52 of them, or every number. So the machine says how many there are, and
which one has a number: nothing makes the list (spec 016 FR3, FR14).
-/

namespace Wasm.Machine

/-- What can come of something. -/
structure Results (α : Type) where
  count : Nat
  /-- The one with a number below that. There is one, or no rule applies. -/
  get : Nat → Option α

namespace Results

variable {α β : Type}

def one (a : α) : Results α := ⟨1, fun _ => some a⟩

def ofList (as : List α) : Results α := ⟨as.length, fun k => as[k]?⟩

def map (f : α → β) (r : Results α) : Results β := ⟨r.count, fun k => (r.get k).map f⟩

/-- One of each, in every combination: a number has a digit for each. -/
def each : List (Results α) → Results (List α)
  | [] => one []
  | r :: rs =>
    let rest := each rs
    ⟨r.count * rest.count, fun k => do some ((← r.get (k / rest.count)) :: (← rest.get (k % rest.count)))⟩

/-- Whether something is one of them. -/
def Has (r : Results α) (a : α) : Prop := ∃ k, k < r.count ∧ r.get k = some a

theorem has_one {a b : α} : (one a).Has b ↔ b = a :=
  ⟨fun ⟨_, _, h⟩ => (Option.some.inj h).symm, fun h => ⟨0, Nat.zero_lt_one, congrArg some h.symm⟩⟩

theorem has_ofList {as : List α} {a : α} : (ofList as).Has a ↔ a ∈ as := by
  rw [List.mem_iff_getElem?]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, (List.getElem?_eq_some_iff.mp h).1, h⟩⟩

theorem has_map {f : α → β} {r : Results α} {b : β} : (r.map f).Has b ↔ ∃ a, r.Has a ∧ f a = b := by
  constructor
  · rintro ⟨k, h, e⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨a, ⟨k, h, ha⟩, rfl⟩
  · rintro ⟨a, ⟨k, h, ha⟩, rfl⟩
    exact ⟨k, h, by simp [map, ha]⟩

/-- One of each, side by side. -/
def OneOfEach : List (Results α) → List α → Prop
  | [], [] => True
  | r :: rs, a :: as => r.Has a ∧ OneOfEach rs as
  | _, _ => False

theorem has_each : ∀ {rs : List (Results α)} {as : List α}, (each rs).Has as ↔ OneOfEach rs as
  | [], [] => by simp [each, has_one, OneOfEach]
  | [], _ :: _ => by simp [each, has_one, OneOfEach]
  | r :: rs, [] => by
    simp only [OneOfEach, iff_false]
    rintro ⟨k, _, h⟩
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
  | r :: rs, a :: as => by
    rw [OneOfEach, ← has_each (rs := rs)]
    constructor
    · rintro ⟨k, small, h⟩
      simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at h small
      obtain ⟨b, hb, bs, hbs, rfl, rfl⟩ := h
      have some_ : 0 < (each rs).count := Nat.pos_of_ne_zero fun none => by rw [none, Nat.mul_zero] at small; exact Nat.not_lt_zero _ small
      exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact small), hb⟩, ⟨_, Nat.mod_lt _ some_, hbs⟩⟩
    · rintro ⟨⟨i, hi, ha⟩, ⟨j, hj, has⟩⟩
      have some_ : 0 < (each rs).count := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
      refine ⟨i * (each rs).count + j, ?_, ?_⟩
      · calc i * (each rs).count + j < i * (each rs).count + (each rs).count := Nat.add_lt_add_left hj _
          _ = (i + 1) * (each rs).count := by rw [Nat.succ_mul]
          _ ≤ r.count * (each rs).count := Nat.mul_le_mul_right _ hi
      · have q : (i * (each rs).count + j) / (each rs).count = i := by
          rw [Nat.mul_comm, Nat.mul_add_div some_, Nat.div_eq_of_lt hj, Nat.add_zero]
        have m : (i * (each rs).count + j) % (each rs).count = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp [each, q, m, ha, has]

end Results

end Wasm.Machine
