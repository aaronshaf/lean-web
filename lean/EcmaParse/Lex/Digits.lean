import EcmaParse.Lex.Chars

/-!
# Restrictions about the value of digits

`CodePoint :: HexDigits` “but only if the MV of |HexDigits| ≤ 0x10FFFF” (§12.9.6). |HexDigits| is complete after each of its digits. An engine that
asks the restriction there goes through all digits so far each time, which takes the square of their number, and there can be any number of zeros.

It is enough to ask once. Wherever the grammar has a |CodePoint| or a |NotCodePoint|, something follows that ends the digits: the `}` of
`\u{…}`, or `[lookahead ∉ HexDigit]`. So where another digit follows, the answer is of no use to any derivation. `atEndReading` has "no" there, and
`der_atEnd` says that the engine derives the same with both readings, but for nonterminals that end with such a restriction themselves
(`Tables.isOpen`). That the grammar is as said is `Tables.checkDigits`, which the kernel runs on each compiled grammar.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- The code points of |HexDigit| (§12.9.3). -/
def hexDigits : List Nat :=
  [0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46]

/-- Does the source go on with a |HexDigit|? -/
def digitAhead : List Ch → Bool
  | [] => false
  | c :: _ => hexDigits.any (Nat.beq c.cp)

/-- Whether a restriction is about the value of as many digits as there are. -/
def Check.isAboutDigits : Check → Bool
  | .onlyIf (.valueAtMost _ _) | .onlyIf (.valueAbove _ _) => true
  | _ => false

/-- `lexHolds`, but where a digit follows, a restriction about the value of the digits does not hold. -/
def holdsAtEnd (U : Unicode) (rest : List Ch) (k : Check) (ks : List Raw) : Bool :=
  match k.isAboutDigits && digitAhead rest with
  | true => false
  | false => lexHolds U rest k ks

/-- `lexReading` with `holdsAtEnd`. -/
def atEndReading (U : Unicode) (cs : List Ch) : Reading where
  elem := (lexReading U cs).elem
  holds j c ks := holdsAtEnd U (cs.drop j) c ks = true

/-! ## What the grammar has to be like -/

/-- No |HexDigit| is an instance of this. -/
def Elem.isNoDigit : Elem → Bool
  | .char c => !hexDigits.any (Nat.beq c)
  | _ => false

/-- `[lookahead ∉ HexDigit]`, or more than that. -/
def Check.refusesDigits : Check → Bool
  | .lookahead false seqs => hexDigits.all fun d => seqs.any fun s => decide (s = [.elem (.char d)])
  | _ => false

namespace Tables
variable (X : Tables)

/-- Whether the check number `c` is about the value of digits. -/
def isAboutDigits (c : Nat) : Bool :=
  match X.checks[c]? with
  | some k => k.isAboutDigits
  | none => false

/-- Whether a right-hand side ends with a restriction about the value of digits. -/
def endsOpen : List Sym → Bool
  | [] => false
  | [.z c] => X.isAboutDigits c
  | _ :: rest => endsOpen rest

/-- Whether an instance of `A` can end with one, so that a digit may follow what it matches. -/
def isOpen (C : CG) (A : Nat) : Bool := (C.prodsOf A).any fun q => X.endsOpen q.rhs

/-- Whether no digit can be where these symbols start. -/
def endsDigits : List Sym → Bool
  | .t a :: _ => match X.elems[a]? with
    | some e => e.isNoDigit
    | none => true
  | .z c :: rest => (match X.checks[c]? with
    | some k => k.refusesDigits
    | none => true) || endsDigits rest
  | .e _ :: rest => endsDigits rest
  | _ => false

/-- Whether the digits end after each restriction about their value, but for one at the end of all, and after each nonterminal that can end
with one. -/
def digitsEnd (C : CG) : List Sym → Bool
  | [] => true
  | .z c :: rest => (!X.isAboutDigits c || rest.isEmpty || X.endsDigits rest) && digitsEnd C rest
  | .n A :: rest => (!X.isOpen C A || X.endsDigits rest) && digitsEnd C rest
  | _ :: rest => digitsEnd C rest

/-- `digitsEnd` for every production. -/
def checkDigits (C : CG) : Bool := (List.range C.size).all fun A => (C.prodsOf A).all fun q => X.digitsEnd C q.rhs

theorem digitsEnd_of_check {C : CG} (tame : C.Tame) (h : X.checkDigits C = true) : ∀ A, ∀ q ∈ C.prodsOf A, X.digitsEnd C q.rhs = true :=
  fun A q hq => List.all_eq_true.mp (List.all_eq_true.mp h A (List.mem_range.mpr (tame.small A q hq))) q hq

variable {X} {C : CG} {U : Unicode} {cs : List Ch}

/-- After what `endsDigits` is true of, no digit is where it started. -/
theorem endsDigits_spec {rest : List Sym} {j i : Nat} {ks ks' : List Raw}
    (h : Ders C (X.input (lexReading U cs)) rest j i ks ks') : X.endsDigits rest = true → digitAhead (cs.drop j) = false := by
  induction h with
  | nil => intro he; cases he
  | @t a j r rest i ks ks' hk _ _ =>
    intro he
    obtain ⟨e, ha, c, hc, hh, _⟩ := hk
    simp only [endsDigits, ha] at he
    obtain ⟨hlt, hc⟩ := List.getElem?_eq_some_iff.mp hc
    rw [List.drop_eq_getElem_cons hlt, hc]
    cases e with
    | char d =>
      simp only [Elem.holds, Nat.beq_eq] at hh
      rw [digitAhead, hh]
      simpa only [Elem.isNoDigit, Bool.not_eq_true'] using he
    | _ => cases he
  | n _ _ _ _ _ => intro he; cases he
  | @z c rest j i ks ks' hz _ ih =>
    intro he
    obtain ⟨k, hk, hh⟩ := hz
    simp only [endsDigits, hk, Bool.or_eq_true] at he
    rcases he with he | he
    · -- the restriction says it
      cases hd : digitAhead (cs.drop j) with
      | false => rfl
      | true =>
        exfalso
        cases hcs : cs.drop j with
        | nil => rw [hcs] at hd; cases hd
        | cons c rest =>
          rw [hcs] at hd
          obtain ⟨d, hm, hcd⟩ := List.any_eq_true.mp hd
          have hcd := Nat.eq_of_beq_eq_true hcd
          cases k with
          | lookahead must seqs =>
            cases must with
            | true => cases he
            | false =>
              obtain ⟨s, hs, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp he d hm)
              have e := of_decide_eq_true e
              subst e
              have hh : lexHolds U (cs.drop j) (.lookahead false seqs) ks = true := hh
              rw [hcs] at hh
              simp only [lexHolds, beq_iff_eq, List.any_eq_false] at hh
              exact hh _ hs (by simp [comesNext, Elem.holds, hcd])
          | _ => cases he
    · exact ih he
  | e _ ih => intro he; exact ih he

/-- What is derived by `lexReading` is derived by `atEndReading`, where no digit follows what ends with a restriction about their value. -/
theorem ders_atEnd (ends : ∀ A, ∀ q ∈ C.prodsOf A, X.digitsEnd C q.rhs = true) {rhs : List Sym} {j i : Nat} {ks ks' : List Raw}
    (h : Ders C (X.input (lexReading U cs)) rhs j i ks ks') : X.digitsEnd C rhs = true →
      (X.endsOpen rhs = true → digitAhead (cs.drop i) = false) → Ders C (X.input (atEndReading U cs)) rhs j i ks ks' := by
  -- what is open with something in front of it is open
  have more : ∀ {x : Sym} {rest : List Sym}, X.endsOpen rest = true → X.endsOpen (x :: rest) = true := by
    intro x rest h
    cases rest with
    | nil => cases h
    | cons y rest => cases x <;> exact h
  induction h with
  | nil => intro _ _; exact .nil
  | t hk _ ih => intro hd ho; exact .t hk (ih hd fun h => ho (more h))
  | @n A q rest j m i ks ks' ks₁ hq _ h₂ ih₁ ih₂ =>
    intro hd ho
    simp only [digitsEnd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd
    refine .n hq (ih₁ (ends A q hq) fun h => ?_) (ih₂ hd.2 fun h => ho (more h))
    have open_ : X.isOpen C A = true := List.any_eq_true.mpr ⟨q, hq, h⟩
    rcases hd.1 with h | h
    · rw [open_] at h; cases h
    · exact endsDigits_spec h₂ h
  | @z c rest j i ks ks' hz h₂ ih =>
    intro hd ho
    obtain ⟨k, hk, hh⟩ := hz
    simp only [digitsEnd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd
    refine .z ⟨k, hk, ?_⟩ (ih hd.2 fun h => ho (more h))
    show holdsAtEnd U (cs.drop j) k ks = true
    have none_ : k.isAboutDigits = true → digitAhead (cs.drop j) = false := by
      intro ha
      have ha : X.isAboutDigits c = true := by simp only [Tables.isAboutDigits, hk, ha]
      rcases hd.1 with (h | h) | h
      · rw [ha] at h; cases h
      · cases rest with
        | nil => cases h₂; exact ho ha
        | cons _ _ => cases h
      · exact endsDigits_spec h₂ h
    have hh : lexHolds U (cs.drop j) k ks = true := hh
    unfold holdsAtEnd
    cases ha : k.isAboutDigits with
    | false => exact hh
    | true => rw [none_ ha]; exact hh
  | e _ ih => intro hd ho; exact .e (ih hd fun h => ho (more h))

/-- `atEndReading` lets nothing hold that `lexReading` does not. -/
theorem ders_of_atEnd {rhs : List Sym} {j i : Nat} {ks ks' : List Raw} (h : Ders C (X.input (atEndReading U cs)) rhs j i ks ks') :
    Ders C (X.input (lexReading U cs)) rhs j i ks ks' := by
  induction h with
  | nil => exact .nil
  | t hk _ ih => exact .t hk ih
  | n hq _ _ ih₁ ih₂ => exact .n hq ih₁ ih₂
  | z hz _ ih =>
    obtain ⟨k, hk, hh⟩ := hz
    refine .z ⟨k, hk, ?_⟩ ih
    have hh : holdsAtEnd U _ k _ = true := hh
    unfold holdsAtEnd at hh
    split at hh
    · cases hh
    · exact hh
  | e _ ih => exact .e ih

/-- spec 015 FR17: the engine derives the same with both readings, unless a digit follows a nonterminal that ends with a restriction about their
value. -/
theorem der_atEnd (ends : ∀ A, ∀ q ∈ C.prodsOf A, X.digitsEnd C q.rhs = true) {A j i : Nat} {t : Raw}
    (h : X.isOpen C A = false ∨ digitAhead (cs.drop i) = false) :
    Der C (X.input (lexReading U cs)) A j i t ↔ Der C (X.input (atEndReading U cs)) A j i t := by
  constructor
  · rintro ⟨q, hq, ks, hd, ht⟩
    refine ⟨q, hq, ks, ders_atEnd ends hd (ends A q hq) fun ho => ?_, ht⟩
    rcases h with h | h
    · have : X.isOpen C A = true := List.any_eq_true.mpr ⟨q, hq, ho⟩
      rw [h] at this; cases this
    · exact h
  · rintro ⟨q, hq, ks, hd, ht⟩
    exact ⟨q, hq, ks, ders_of_atEnd hd, ht⟩

end Tables
end EcmaParse
