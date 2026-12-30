import Shaders.Syntax.Range

/-!
# Patterns of tokens

What a token looks like: a word as it is, or a regular expression as the texts of the languages write them. `Expression.longest` finds
the longest beginning of a text that is like an expression, by its derivatives, and `longest_is_longest` says that it does.
-/

namespace Shaders.Syntax

/-- Some characters. -/
inductive Letters where
  /-- Those between two, which belong to them: `[0-9]`. -/
  | range (low high : Char)
  /-- Those with a property: `\p{XID_Start}`. -/
  | among (ranges : Ranges)

/-- Whether a character is one of them. -/
def Letters.has (c : Char) : Letters → Bool
  | range low high => Nat.ble low.toNat c.toNat && Nat.ble c.toNat high.toNat
  | among ranges => ranges.has c.toNat

/-- A regular expression. -/
inductive Expression where
  /-- No text is like it. -/
  | none
  /-- The empty text. -/
  | empty
  /-- A character that is one of these. -/
  | one (letters : List Letters)
  /-- One and then the other. -/
  | seq (first second : Expression)
  /-- One of the two. -/
  | alt (first second : Expression)
  /-- None, one or more, one after the other. -/
  | star (inside : Expression)

namespace Expression

/-- The texts that are like an expression. -/
inductive Matches : Expression → List Char → Prop where
  | empty : Matches .empty []
  | one {letters : List Letters} {c : Char} (is : letters.any (·.has c) = true) : Matches (.one letters) [c]
  | seq {e f : Expression} {s t : List Char} : Matches e s → Matches f t → Matches (.seq e f) (s ++ t)
  | left {e f : Expression} {s : List Char} : Matches e s → Matches (.alt e f) s
  | right {e f : Expression} {s : List Char} : Matches f s → Matches (.alt e f) s
  | done {e : Expression} : Matches (.star e) []
  | more {e : Expression} {s t : List Char} : Matches e s → Matches (.star e) t → Matches (.star e) (s ++ t)

/-- Whether the empty text is like it. -/
def canEnd : Expression → Bool
  | none | one _ => false
  | empty | star _ => true
  | seq e f => e.canEnd && f.canEnd
  | alt e f => e.canEnd || f.canEnd

/-- One and then the other, without what adds nothing. -/
def followedBy : Expression → Expression → Expression
  | none, _ => none
  | empty, f => f
  | e, f => seq e f

/-- One of the two, without what no text is like. -/
def orElse : Expression → Expression → Expression
  | none, f => f
  | e, none => e
  | e, f => alt e f

/-- What the rest of a text is like whose first character is `c`. -/
def after (c : Char) : Expression → Expression
  | none | empty => none
  | one letters => if letters.any (·.has c) then empty else none
  | seq e f => if e.canEnd then ((e.after c).followedBy f).orElse (f.after c) else (e.after c).followedBy f
  | alt e f => (e.after c).orElse (f.after c)
  | star e => (e.after c).followedBy (star e)

/-- Whether it is `none`. -/
def isNone : Expression → Bool
  | none => true
  | _ => false

/-- The length of the longest beginning of a text that is like an expression: `count` characters have been read before it, and `best` is
the longest one that ends among them. -/
def longestFrom (count : Nat) (best : Option Nat) (e : Expression) : List Char → Option Nat
  | [] => if e.canEnd then some count else best
  | c :: rest =>
    let best := if e.canEnd then some count else best
    let next := e.after c
    if next.isNone then best else longestFrom (count + 1) best next rest

/-- The length of the longest beginning of a text that is like an expression, if one is. -/
def longest (e : Expression) (text : List Char) : Option Nat := e.longestFrom 0 Option.none text

/-! ## The longest one is the longest one -/

theorem not_matches_none (s : List Char) : ¬ Matches none s := nofun

theorem canEnd_iff (e : Expression) : e.canEnd = true ↔ Matches e [] := by
  induction e with
  | none => simp [canEnd, not_matches_none]
  | empty => simp [canEnd, Matches.empty]
  | one letters => exact ⟨nofun, nofun⟩
  | star e => simp [canEnd, Matches.done]
  | seq e f he hf =>
    simp only [canEnd, Bool.and_eq_true, he, hf]
    constructor
    · exact fun ⟨a, b⟩ => .seq a b
    · intro h
      generalize hs : ([] : List Char) = s at h
      cases h with
      | seq a b => obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hs.symm; exact ⟨a, b⟩
  | alt e f he hf =>
    simp only [canEnd, Bool.or_eq_true, he, hf]
    exact ⟨fun h => h.elim .left .right, fun h => by cases h with | left a => exact .inl a | right b => exact .inr b⟩

theorem matches_followedBy (e f : Expression) (s : List Char) : Matches (e.followedBy f) s ↔ Matches (.seq e f) s := by
  unfold followedBy
  split
  · exact ⟨nofun, fun h => by cases h with | seq a _ => cases a⟩
  · exact ⟨fun h => .seq .empty h, fun h => by cases h with | seq a b => cases a; exact b⟩
  · rfl

theorem matches_orElse (e f : Expression) (s : List Char) : Matches (e.orElse f) s ↔ Matches (.alt e f) s := by
  unfold orElse
  split
  · exact ⟨.right, fun h => by cases h with | left a => cases a | right b => exact b⟩
  · exact ⟨.left, fun h => by cases h with | left a => exact a | right b => cases b⟩
  · rfl

/-- A text is like an expression if what is behind its first character is like the derivative. -/
theorem matches_after (c : Char) (e : Expression) (s : List Char) : Matches (e.after c) s ↔ Matches e (c :: s) := by
  induction e generalizing s with
  | none => exact ⟨nofun, nofun⟩
  | empty => exact ⟨nofun, nofun⟩
  | one letters =>
    simp only [after]
    split
    · exact ⟨fun h => by cases h; exact .one ‹_›, fun h => by cases h; exact .empty⟩
    · exact ⟨nofun, fun h => by cases h; contradiction⟩
  | alt e f he hf =>
    rw [after, matches_orElse]
    constructor
    · intro h
      cases h with
      | left a => exact .left ((he s).1 a)
      | right b => exact .right ((hf s).1 b)
    · intro h
      cases h with
      | left a => exact .left ((he s).2 a)
      | right b => exact .right ((hf s).2 b)
  | seq e f he hf =>
    have first : Matches ((e.after c).followedBy f) s → Matches (.seq e f) (c :: s) := by
      rw [matches_followedBy]
      intro h
      cases h with
      | seq a b => exact .seq ((he _).1 a) b
    have split_seq : Matches (.seq e f) (c :: s) →
        Matches ((e.after c).followedBy f) s ∨ (e.canEnd = true ∧ Matches (f.after c) s) := by
      intro h
      generalize ht : c :: s = t at h
      cases h with
      | @seq _ _ u v a b =>
        cases u with
        | nil =>
          simp only [List.nil_append] at ht
          subst ht
          exact .inr ⟨(canEnd_iff e).2 a, (hf s).2 b⟩
        | cons d u =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj ht
          exact .inl ((matches_followedBy _ _ _).2 (.seq ((he u).2 a) b))
    rw [after]
    split
    · rename_i ends
      rw [matches_orElse]
      constructor
      · intro h
        cases h with
        | left a => exact first a
        | right b => exact .seq (s := []) ((canEnd_iff e).1 ends) ((hf s).1 b)
      · exact fun h => (split_seq h).elim .left fun h => .right h.2
    · rename_i ends
      exact ⟨first, fun h => (split_seq h).elim id fun h => absurd h.1 ends⟩
  | star e he =>
    rw [after, matches_followedBy]
    constructor
    · intro h
      cases h with
      | seq a b => exact .more ((he _).1 a) b
    · intro h
      generalize hr : star e = r at h
      generalize ht : c :: s = t at h
      induction h with
      | empty | one | seq | left | right => cases hr
      | done => cases ht
      | @more _ u v a b _ ih =>
        cases hr
        cases u with
        | nil => exact ih rfl ht
        | cons d u =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj ht
          exact .seq ((he u).2 a) b

/-- What `longestFrom` finds is `best`, or as long as a beginning of the text that is like the expression; and none is longer. -/
theorem longestFrom_spec (e : Expression) (text : List Char) (count : Nat) (best : Option Nat) :
    (e.longestFrom count best text = best ∧ ∀ n, n ≤ text.length → ¬ Matches e (text.take n)) ∨
    ∃ n, n ≤ text.length ∧ e.longestFrom count best text = some (count + n) ∧ Matches e (text.take n) ∧
      ∀ m, n < m → m ≤ text.length → ¬ Matches e (text.take m) := by
  induction text generalizing e count best with
  | nil =>
    simp only [longestFrom]
    by_cases ends : e.canEnd = true
    · refine .inr ⟨0, Nat.le_refl _, by simp [ends], (canEnd_iff e).1 ends, fun m lt le => ?_⟩
      exact absurd le (Nat.not_le.2 lt)
    · refine .inl ⟨by simp [ends], fun n _ h => ends ((canEnd_iff e).2 (by simpa using h))⟩
  | cons c rest ih =>
    simp only [longestFrom]
    -- What is like `e` and begins with `c` is what is like the derivative, behind it.
    have step (n : Nat) : Matches e ((c :: rest).take (n + 1)) ↔ Matches (e.after c) (rest.take n) := by
      rw [List.take_succ_cons, matches_after]
    have none_after : (e.after c).isNone = true → ∀ n, ¬ Matches (e.after c) (rest.take n) := by
      intro h n
      cases h' : e.after c <;> simp [h', isNone] at h
      exact not_matches_none _
    by_cases ends : e.canEnd = true
    · have zero : Matches e ((c :: rest).take 0) := (canEnd_iff e).1 ends
      simp only [ends, ite_true]
      split
      · rename_i stops
        refine .inr ⟨0, Nat.zero_le _, rfl, zero, fun m lt _ h => ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lt)
        exact none_after stops m ((step m).1 h)
      · rcases ih (e.after c) (count + 1) (some count) with ⟨is, no⟩ | ⟨n, le, is, yes, no⟩
        · refine .inr ⟨0, Nat.zero_le _, is, zero, fun m lt le h => ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lt)
          exact no m (Nat.le_of_succ_le_succ le) ((step m).1 h)
        · refine .inr ⟨n + 1, Nat.succ_le_succ le, by rw [is]; congr 1; omega, (step n).2 yes, fun m lt le h => ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
          exact no m (Nat.lt_of_succ_lt_succ lt) (Nat.le_of_succ_le_succ le) ((step m).1 h)
    · have zero : ¬ Matches e ((c :: rest).take 0) := fun h => ends ((canEnd_iff e).2 (by simpa using h))
      simp only [ends, ite_false, Bool.false_eq_true]
      split
      · rename_i stops
        refine .inl ⟨rfl, fun n _ h => ?_⟩
        cases n with
        | zero => exact zero h
        | succ n => exact none_after stops n ((step n).1 h)
      · rcases ih (e.after c) (count + 1) best with ⟨is, no⟩ | ⟨n, le, is, yes, no⟩
        · refine .inl ⟨is, fun n le h => ?_⟩
          cases n with
          | zero => exact zero h
          | succ n => exact no n (Nat.le_of_succ_le_succ le) ((step n).1 h)
        · refine .inr ⟨n + 1, Nat.succ_le_succ le, by rw [is]; congr 1; omega, (step n).2 yes, fun m lt le h => ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
          exact no m (Nat.lt_of_succ_lt_succ lt) (Nat.le_of_succ_le_succ le) ((step m).1 h)

/-- spec 067 FR1: `longest` finds a beginning of the text that is like the expression, and no longer one is. It finds none only if there is
none. -/
theorem longest_is_longest (e : Expression) (text : List Char) :
    match e.longest text with
    | some n => n ≤ text.length ∧ Matches e (text.take n) ∧ ∀ m, n < m → m ≤ text.length → ¬ Matches e (text.take m)
    | Option.none => ∀ n, n ≤ text.length → ¬ Matches e (text.take n) := by
  rcases longestFrom_spec e text 0 Option.none with ⟨is, no⟩ | ⟨n, le, is, yes, no⟩
  · simp only [longest, is]; exact no
  · simp only [longest, is, Nat.zero_add]; exact ⟨le, yes, no⟩

end Expression

/-- What a token looks like. -/
inductive Pattern where
  /-- These characters. -/
  | word (text : String)
  /-- What is like an expression. -/
  | like (expression : Expression)

/-- How many characters a word has if a text begins with it. -/
def lengthOfWord : (word text : List Char) → Option Nat
  | [], _ => some 0
  | _ :: _, [] => none
  | c :: word, d :: text => if c = d then (lengthOfWord word text).map (· + 1) else none

theorem lengthOfWord_spec {word text : List Char} {n : Nat} (h : lengthOfWord word text = some n) :
    n ≤ text.length ∧ text.take n = word := by
  induction word generalizing text n with
  | nil => cases h; exact ⟨Nat.zero_le _, rfl⟩
  | cons c word ih =>
    match text with
    | [] => cases h
    | d :: text =>
      simp only [lengthOfWord] at h
      split at h
      · rename_i same
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ih hm
        exact ⟨Nat.succ_le_succ this.1, by rw [List.take_succ_cons, this.2, same]⟩
      · cases h

/-- The texts that are like a pattern. -/
def Pattern.Matches : Pattern → List Char → Prop
  | word own, text => own.toList = text
  | like expression, text => expression.Matches text

/-- The length of the longest beginning of a text that is like a pattern, if one is. -/
def Pattern.longest (text : List Char) : Pattern → Option Nat
  | word own => lengthOfWord own.toList text
  | like expression => expression.longest text

theorem Pattern.longest_matches {p : Pattern} {text : List Char} {n : Nat} (h : p.longest text = some n) :
    n ≤ text.length ∧ p.Matches (text.take n) := by
  cases p with
  | word own => have := lengthOfWord_spec h; exact ⟨this.1, this.2.symm⟩
  | like expression =>
    have := Expression.longest_is_longest expression text
    simp only [Pattern.longest] at h
    simp only [h] at this
    exact ⟨this.1, this.2.1⟩

/-- Whether something that is like a pattern can begin with a character. -/
def Pattern.canBegin (c : Char) : Pattern → Bool
  | word own => own.toList.head? == some c
  | like expression => !(expression.after c).isNone

/-- Whether a pattern is a word as it is. -/
def Pattern.isWord : Pattern → Bool
  | word _ => true
  | like _ => false

end Shaders.Syntax
