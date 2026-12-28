import Ecma.Notation.Utf16
import EcmaParse.Syntax.Nodes
import EcmaParse.Syntax.Meaning

/-!
# The source text of a Parse Node

“The source text matched by a grammar production or Parse Node derived from it is the portion of the source
text that starts at the beginning of the first terminal that participated in the match and ends at the end
of the last terminal that participated in the match.” (§5.2.2)

`Ranged` says that of a Parse Node and of every node in it. `RangesCorrect.lean` proves it of what the parser
returns (`Parse.ranged`), and that the code units in the range of a token are its text (`Parse.texts`).
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Ranges

mutual
/-- The ranges of the terminals of a node that have text, in order: an inserted semicolon has none. -/
def terminals : ParseNode → List (Nat × Nat)
  | .absent => []
  | .term s e => if Nat.blt s e then [(s, e)] else []
  | .node _ _ _ _ _ _ ks _ => terminalsAll ks
/-- `terminals` of a list of nodes. -/
def terminalsAll : List ParseNode → List (Nat × Nat)
  | [] => []
  | k :: ks => terminals k ++ terminalsAll ks
end

/-- From the beginning of the first range to the end of the last; at one offset when there is none. -/
def Matched (rs : List (Nat × Nat)) (start stop : Nat) : Prop :=
  ∃ d, start = (rs.head?.map (·.1)).getD d ∧ stop = (rs.getLast?.map (·.2)).getD d

mutual
/-- Every node in `n`, those that others cover included, has the range of its terminals. -/
inductive Ranged : ParseNode → Prop where
  | absent : Ranged .absent
  | term {s e} : Ranged (.term s e)
  | node {id alt args strict s e kids covers} : Matched (terminalsAll kids) s e → RangedAll kids →
      RangedAll covers → Ranged (.node id alt args strict s e kids covers)
/-- `Ranged` for each of a list. -/
inductive RangedAll : List ParseNode → Prop where
  | nil : RangedAll []
  | cons {n ns} : Ranged n → RangedAll ns → RangedAll (n :: ns)
end

/-- The ranges have text and follow one another between the offsets `lo` and `hi`. -/
inductive InOrder : Nat → List (Nat × Nat) → Nat → Prop where
  | nil {lo hi} : lo ≤ hi → InOrder lo [] hi
  | cons {lo s e rs hi} : lo ≤ s → s < e → InOrder e rs hi → InOrder lo ((s, e) :: rs) hi

/-! ## Lists of ranges -/

theorem InOrder.le {lo hi : Nat} {rs : List (Nat × Nat)} (h : InOrder lo rs hi) : lo ≤ hi := by
  induction h with
  | nil h => exact h
  | cons h₁ h₂ _ ih => omega

theorem InOrder.append {lo mid hi : Nat} {rs rs' : List (Nat × Nat)} (h : InOrder lo rs mid)
    (h' : InOrder mid rs' hi) : InOrder lo (rs ++ rs') hi := by
  induction h with
  | @nil lo mid h =>
    cases h' with
    | nil h' => exact .nil (Nat.le_trans h h')
    | cons h₁ h₂ h₃ => exact .cons (Nat.le_trans h h₁) h₂ h₃
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ (ih h')

theorem InOrder.widen {lo lo' hi hi' : Nat} {rs : List (Nat × Nat)} (h : InOrder lo rs hi) (h₁ : lo' ≤ lo)
    (h₂ : hi ≤ hi') : InOrder lo' rs hi' := by
  have := (InOrder.nil h₁).append (h.append (.nil h₂))
  simpa using this

/-- The beginning of the first range is before the end of the last. -/
theorem InOrder.ends {lo hi : Nat} {rs : List (Nat × Nat)} (h : InOrder lo rs hi) :
    rs = [] ∨ ∃ a b, rs.head? = some a ∧ rs.getLast? = some b ∧ lo ≤ a.1 ∧ a.1 < b.2 ∧ b.2 ≤ hi := by
  induction h with
  | nil _ => exact .inl rfl
  | @cons lo s e rs hi h₁ h₂ h₃ ih =>
    refine .inr ?_
    rcases ih with rfl | ⟨a, b, _, hb, i₁, i₂, i₃⟩
    · exact ⟨(s, e), (s, e), rfl, rfl, h₁, h₂, h₃.le⟩
    · refine ⟨(s, e), b, rfl, ?_, h₁, by simp only; omega, i₃⟩
      cases rs with
      | nil => cases hb
      | cons r rs => simpa using hb

/-- The range of a node is empty exactly when it has no terminal with text. -/
theorem Matched.range {lo hi s e : Nat} {rs : List (Nat × Nat)} (h : InOrder lo rs hi)
    (hm : Matched rs s e) :
    (rs = [] ∧ s = e) ∨ (∃ a b, rs.head? = some a ∧ rs.getLast? = some b ∧ s = a.1 ∧ e = b.2 ∧
      lo ≤ s ∧ s < e ∧ e ≤ hi) := by
  obtain ⟨d, rfl, rfl⟩ := hm
  rcases h.ends with rfl | ⟨a, b, ha, hb, h₁, h₂, h₃⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨a, b, ha, hb, by simp [ha], by simp [hb], by simpa [ha] using h₁, by simpa [ha, hb] using h₂,
      by simpa [hb] using h₃⟩

/-! ## Code points -/

/-- The code points `cs` are those of the code units `us`, which start at the offset `p`. -/
inductive Units : Nat → List Ch → List Nat → Prop where
  | nil {p} : Units p [] []
  | cons {p c cs us} : Units (p + (Utf16.unitsOfCodePoint c).length) cs us →
      Units p (⟨p, p + (Utf16.unitsOfCodePoint c).length, c, []⟩ :: cs) (Utf16.unitsOfCodePoint c ++ us)

theorem unitsOfCodePoint_pos (c : Nat) : 0 < (Utf16.unitsOfCodePoint c).length := by
  unfold Utf16.unitsOfCodePoint; split <;> simp

theorem Units.of_eq {p c : Nat} {w : List Nat} {cs : List Ch} {us : List Nat}
    (e : Utf16.unitsOfCodePoint c = w) (h : Units (p + w.length) cs us) :
    Units p (⟨p, p + w.length, c, []⟩ :: cs) (w ++ us) := by
  subst e; exact .cons h

/-- `decode` gives the code points of a sequence of code units, each with its offsets. -/
theorem decode_units : ∀ (us : List Nat) (p : Nat), (∀ u ∈ us, u ≤ 0xFFFF) → Units p (decode p us) us
  | [], p, _ => .nil
  | [u], p, h => .of_eq (one (h u List.mem_cons_self)) .nil
  | u :: v :: us, p, h => by
    unfold decode
    split
    · rename_i hs
      simp only [isLeading, isTrailing, Bool.and_eq_true, Nat.ble_eq] at hs
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hs
      refine .of_eq (w := [u, v]) (pair h₁ h₂ h₃ h₄) (decode_units us (p + 2) fun w hw => h w ?_)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    · exact .of_eq (w := [u]) (one (h u List.mem_cons_self))
        (decode_units (v :: us) (p + 1) fun w hw => h w (List.mem_cons_of_mem _ hw))
where
  one {u : Nat} (h : u ≤ 0xFFFF) : Utf16.unitsOfCodePoint u = [u] := by
    unfold Utf16.unitsOfCodePoint; exact ite_eq_left h
  pair {u v : Nat} (h₁ : 0xD800 ≤ u) (h₂ : u ≤ 0xDBFF) (h₃ : 0xDC00 ≤ v) (h₄ : v ≤ 0xDFFF) :
      Utf16.unitsOfCodePoint ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) = [u, v] := by
    unfold Utf16.unitsOfCodePoint
    have h : ¬ (u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000 ≤ 0xFFFF := by omega
    rw [ite_eq_right h]
    have e₁ : ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000 - 0x10000) / 0x400 + 0xD800 = u := by omega
    have e₂ : ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000 - 0x10000) % 0x400 + 0xDC00 = v := by omega
    rw [e₁, e₂]
  ite_eq_left {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) : (if p then a else b) = a := by
    simp [h]
  ite_eq_right {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) : (if p then a else b) = b := by
    simp [h]

/-- The offset where the first `n` code points of `cs` end, when they start at `p`. -/
theorem Units.endOf_succ {p : Nat} {cs : List Ch} {us : List Nat} (h : Units p cs us) :
    ∀ {j : Nat} {c : Ch}, cs[j]? = some c → c.start = endOf p cs j ∧ c.stop = endOf p cs (j + 1) ∧
      c.start < c.stop := by
  induction h with
  | nil => intro j c hc; simp at hc
  | @cons p c' cs us _ ih =>
    intro j c hc
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      have := unitsOfCodePoint_pos c'
      cases cs <;> exact ⟨rfl, rfl, by simp only; omega⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hc
      obtain ⟨h₁, h₂, h₃⟩ := ih hc
      exact ⟨h₁, h₂, h₃⟩

/-- The code points from number `n` on, with the offset where they start. -/
theorem Units.drop {p : Nat} {cs : List Ch} {us : List Nat} (h : Units p cs us) :
    ∀ n : Nat, n ≤ cs.length → p ≤ endOf p cs n ∧ endOf p cs n ≤ p + us.length ∧
      us = ((cs.take n).map (·.cp)).flatMap Utf16.unitsOfCodePoint ++ us.drop (endOf p cs n - p) ∧
      Units (endOf p cs n) (cs.drop n) (us.drop (endOf p cs n - p)) := by
  induction h with
  | nil => intro n hn; cases n <;> exact ⟨Nat.le_refl _, Nat.le_refl _, by simp, by simpa [endOf] using .nil⟩
  | @cons p c cs us h ih =>
    intro n hn
    cases n with
    | zero => exact ⟨Nat.le_refl _, Nat.le_add_right _ _, by simp [endOf], by simpa [endOf] using .cons h⟩
    | succ n =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih n (by simpa using hn)
      have e : endOf p (⟨p, p + (Utf16.unitsOfCodePoint c).length, c, []⟩ :: cs) (n + 1) =
          endOf (p + (Utf16.unitsOfCodePoint c).length) cs n := rfl
      have d : (Utf16.unitsOfCodePoint c ++ us).drop
            (endOf (p + (Utf16.unitsOfCodePoint c).length) cs n - p) =
          us.drop (endOf (p + (Utf16.unitsOfCodePoint c).length) cs n -
            (p + (Utf16.unitsOfCodePoint c).length)) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        congr 1; omega
      rw [e, d]
      refine ⟨by omega, by rw [List.length_append]; omega, ?_, by simpa using h₄⟩
      simp only [List.take_succ_cons, List.map_cons, List.flatMap_cons, List.append_assoc]
      rw [← h₃]

end Ranges
end EcmaParse
