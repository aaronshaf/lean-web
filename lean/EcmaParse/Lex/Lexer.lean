import EcmaParse.Engine.Ends
import EcmaParse.Lex.Digits

/-!
# The lexer

`Lexer.longest` runs the engine on source text and finds “the longest possible sequence of code
points” (§12) that a goal symbol derives. `Lexer.longest_spec` proves that it is.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Pair the elements of a list with their numbers, counted from `a`. -/
def number {α : Type} (a : Nat) : List α → List (Nat × α)
  | [] => []
  | e :: es => (a, e) :: number (a + 1) es

theorem mem_number {α : Type} {es : List α} : ∀ {a b : Nat} {e : α},
    (b, e) ∈ number a es ↔ ∃ k, b = a + k ∧ es[k]? = some e := by
  induction es with
  | nil => simp [number]
  | cons x es ih =>
    intro a b e
    simp only [number, List.mem_cons, _root_.Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨k, rfl, h⟩)
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨k + 1, by omega, by simpa using h⟩
    · rintro ⟨k, rfl, h⟩
      cases k with
      | zero => left; simp at h; exact ⟨rfl, h.symm⟩
      | succ k => exact .inr ⟨k, by omega, by simpa using h⟩

/-- The code point an element is, when it is a single one. -/
def Elem.char? : Nat × Elem → Option Nat
  | (_, .char c) => some c
  | _ => none

/-- A compiled lexical grammar, with its elements sorted for lookup. -/
structure Lexer where
  X : Tables
  C : CG
  /-- The single code points among the elements, by code point. -/
  chars : Tab (List (Nat × Elem))
  /-- The other elements. -/
  classes : List (Nat × Elem)
  /-- For each code point below 128, the numbers of the elements that it is. -/
  ascii : Tab (List Nat)
  U : Unicode

namespace Lexer

/-- The numbers of the elements among `es` that hold of `c`. -/
def classIds (U : Unicode) (c : Nat) : List (Nat × Elem) → List Nat
  | [] => []
  | (a, e) :: es => match e.holds U c with
    | true => a :: classIds U c es
    | false => classIds U c es

/-- The numbers of the elements that the code point `c` is, by a lookup and a test of the others. -/
def idsAt (U : Unicode) (chars : Tab (List (Nat × Elem))) (classes : List (Nat × Elem)) (c : Nat) :
    List Nat :=
  (chars.list c).map (·.1) ++ classIds U c classes

/-- `idsAt` for every code point below 128. Most source text is made of these. -/
def asciiOf (U : Unicode) (chars : Tab (List (Nat × Elem))) (classes : List (Nat × Elem)) :
    Tab (List Nat) :=
  .ofList ((List.range 128).map (idsAt U chars classes))

/-- The lexer of a compiled grammar. -/
def ofTables (X : Tables) (C : CG) (U : Unicode) : Lexer where
  X := X
  C := C
  chars := .file Elem.char? (number 0 X.elems)
  classes := (number 0 X.elems).filter fun e => (Elem.char? e).isNone
  ascii := asciiOf U (.file Elem.char? (number 0 X.elems))
    ((number 0 X.elems).filter fun e => (Elem.char? e).isNone)
  U := U

/-- What the lexer relies on. -/
structure Ok (G : Prods) (L : Lexer) : Prop where
  compiled : Compiled G .codePoints L.X L.C
  tables : L = ofTables L.X L.C L.U
  fits : ∀ e ∈ number 0 L.X.elems, ∀ c, Elem.char? e = some c → Tab.fits c = true
  /-- Something ends the digits after each restriction about their value. -/
  digits : ∀ A, ∀ q ∈ L.C.prodsOf A, L.X.digitsEnd L.C q.rhs = true

/-- `ofTables` makes a lexer that is right when its grammar is what `compile` makes of the transcription, no
element of it is beyond what the tables can index, and digits end where they have to. -/
theorem Ok.of_tables {G : Prods} {L : Lexer} {X : Tables} {C : CG} {U : Unicode}
    (compiled : Compiled G .codePoints X C) (h : L = ofTables X C U)
    (fits : ((number 0 X.elems).all fun e => ((Elem.char? e).map Tab.fits).getD true) = true)
    (digits : X.checkDigits C = true) : L.Ok G := by
  subst h
  refine ⟨compiled, rfl, fun e he c hc => ?_, X.digitsEnd_of_check compiled.tame digits⟩
  have := List.all_eq_true.mp fits e he
  rw [hc] at this; exact this

variable (L : Lexer)

/-- A code point as an input element of the engine: each element that it is, with its leaf. -/
def tok (c : Ch) : Tok :=
  let r := .leaf c.start c.stop c.cp
  let ids := match L.ascii.get? c.cp with
    | some as => as
    | none => idsAt L.U L.chars L.classes c.cp
  ⟨ids.map fun a => (a, r)⟩

/-- The tree of the last child; no restriction looks at the others. -/
def lastKid : List Kid → List Raw
  | [] => []
  | k :: _ => [k.full]

/-- Whether a restriction is about the last child. The tree of that one is only made then, for it can be as long as the text. -/
def looksBack : Check → Bool
  | .butNot _ | .onlyIf _ => true
  | _ => false

/-- The answer of the check number `c` where the source goes on with `rest`: `holdsAtEnd`. -/
def check (rest : List Ch) (c : Nat) (ks : List Kid) : Bool :=
  match L.X.checks[c]? with
  | some k => match looksBack k with
    | true => match k.isAboutDigits && digitAhead rest with
      | true => false
      | false => lexHolds L.U rest k (lastKid ks)
    | false => lexHolds L.U rest k []
  | none => false

/-- The input of the engine for source text that starts with `cs`. -/
def input (cs : List Ch) : Input := L.X.input (atEndReading L.U cs)

/-- A match: the engine's state after it, and the source that is left. -/
structure Match where
  st : St
  rest : List Ch

/-- A goal symbol, or another nonterminal, to look for in source text. What the engine starts from is
part of it, so that it is worked out once and not at every token. -/
structure Goal where
  /-- The number of the nonterminal. -/
  id : Nat
  /-- What a match answers for: the nonterminal, and others. -/
  all : List Nat
  /-- The first items for them. -/
  start : List Thread × Nat
deriving Repr, Inhabited

/-- Look for `id`; a match answers for `others` too. -/
def goal (id : Nat) (others : List Nat) : Goal where
  id := id
  all := id :: others
  start := St.goals L.C (id :: others)

/-- Read on from the state `s`, keeping the last boundary where the instance number `g` is
complete. -/
def scan (g : Nat) : List Ch → St → Option Match → Res (Option Match)
  | [], _, best => .ok best
  | c :: cs, s, best =>
    match s.feed L.C (L.tok c) (L.check cs) with
    | none => .ok best
    | some (.ok s') =>
      scan g cs s' (if s'.has g then some ⟨s', cs⟩ else best)
    | some .ambiguous => .ambiguous
    | some .limit => .limit

/-- The longest match of the goal `g` at the start of `cs`. The state it comes with also tells which of
`g.all` match exactly the same text. -/
def longest (g : Goal) (cs : List Ch) : Res (Option Match) :=
  match St.initFrom L.C g.start (L.check cs) with
  | .ok s => L.scan g.id cs s none
  | .ambiguous => .ambiguous
  | .limit => .limit

/-- Read exactly `n` more code points; `none` when no instance of a goal goes that far. -/
def readOn : Nat → List Ch → St → Res (Option St)
  | 0, _, s => .ok (some s)
  | _ + 1, [], _ => .ok none
  | n + 1, c :: cs, s =>
    match s.feed L.C (L.tok c) (L.check cs) with
    | none => .ok none
    | some (.ok s') => readOn n cs s'
    | some .ambiguous => .ambiguous
    | some .limit => .limit

/-- Read the first `n` code points of `cs`: the state tells which of the instances `goals` they
are. -/
def exactly (goals : List Nat) (cs : List Ch) (n : Nat) : Res (Option St) :=
  match St.init L.C goals (L.check cs) with
  | .ok s => L.readOn n cs s
  | .ambiguous => .ambiguous
  | .limit => .limit

variable {L} {G : Prods}

theorem mem_classIds {U : Unicode} {c a : Nat} : ∀ {es : List (Nat × Elem)},
    a ∈ classIds U c es ↔ ∃ e, (a, e) ∈ es ∧ e.holds U c = true := by
  intro es
  induction es with
  | nil => simp [classIds]
  | cons x es ih =>
    obtain ⟨b, e⟩ := x
    simp only [classIds]
    cases h : e.holds U c with
    | true =>
      simp only [List.mem_cons, ih, _root_.Prod.mk.injEq]
      constructor
      · rintro (rfl | ⟨e', h₁, h₂⟩)
        · exact ⟨e, .inl ⟨rfl, rfl⟩, h⟩
        · exact ⟨e', .inr h₁, h₂⟩
      · rintro ⟨e', ⟨rfl, rfl⟩ | h₁, h₂⟩
        · exact .inl rfl
        · exact .inr ⟨e', h₁, h₂⟩
    | false =>
      simp only [List.mem_cons, ih, _root_.Prod.mk.injEq]
      constructor
      · rintro ⟨e', h₁, h₂⟩; exact ⟨e', .inr h₁, h₂⟩
      · rintro ⟨e', ⟨rfl, rfl⟩ | h₁, h₂⟩
        · rw [h] at h₂; cases h₂
        · exact ⟨e', h₁, h₂⟩

theorem holds_char {U : Unicode} {c : Nat} {e : Nat × Elem} {d : Nat} (h : Elem.char? e = some d) :
    e.2.holds U c = true ↔ d = c := by
  obtain ⟨a, e⟩ := e
  cases e <;> simp only [Elem.char?] at h <;> cases h
  simp only [Elem.holds, Nat.beq_eq]; exact eq_comm

/-- A code point is given with exactly the elements that hold of it. -/
theorem tok_terms (ok : L.Ok G) (c : Ch) (a : Nat) (r : Raw) : (a, r) ∈ (L.tok c).terms ↔
    r = .leaf c.start c.stop c.cp ∧ ∃ e, L.X.elems[a]? = some e ∧ e.holds L.U c.cp = true := by
  have hc : L.chars = .file Elem.char? (number 0 L.X.elems) := by rw [ok.tables]; rfl
  have hs : L.classes = (number 0 L.X.elems).filter fun e => (Elem.char? e).isNone := by
    rw [ok.tables]; rfl
  have ha : L.ascii = asciiOf L.U L.chars L.classes := by rw [ok.tables]; rfl
  have num : ∀ a e, (a, e) ∈ number 0 L.X.elems ↔ L.X.elems[a]? = some e := by
    intro a e; rw [mem_number]
    constructor
    · rintro ⟨k, rfl, h⟩; simpa using h
    · intro h; exact ⟨a, by omega, h⟩
  -- the table of the first code points says what `idsAt` says
  have ids : (L.tok c).terms = (idsAt L.U L.chars L.classes c.cp).map fun a =>
      (a, .leaf c.start c.stop c.cp) := by
    simp only [tok]
    split
    · rename_i as h
      rw [ha, asciiOf, Tab.get?_ofList (by simp)] at h
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [List.getElem?_range (by have := (List.getElem?_eq_some_iff.mp hn).1; simpa using this)] at hn
      cases hn; rfl
    · rfl
  rw [ids]
  simp only [idsAt, List.mem_map, List.mem_append, mem_classIds, hc, hs, Tab.mem_file _ _ ok.fits,
    List.mem_filter, _root_.Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨e, ⟨h₁, h₂⟩, rfl⟩ | ⟨e, ⟨h₁, _⟩, h₂⟩, rfl, rfl⟩
    · exact ⟨rfl, e.2, (num _ _).mp h₁, (holds_char h₂).mpr rfl⟩
    · exact ⟨rfl, e, (num _ _).mp h₁, h₂⟩
  · rintro ⟨rfl, e, h₁, h₂⟩
    refine ⟨a, ?_, rfl, rfl⟩
    cases hd : Elem.char? (a, e) with
    | none => exact .inr ⟨e, ⟨(num _ _).mpr h₁, by simp [hd]⟩, h₂⟩
    | some d =>
      have := (holds_char (U := L.U) (c := c.cp) hd).mp h₂
      subst this
      exact .inl ⟨(a, e), ⟨(num _ _).mpr h₁, hd⟩, rfl⟩

/-- The code point `c` after boundary `j`, as an input element. -/
theorem gives (ok : L.Ok G) {cs : List Ch} {j : Nat} {c : Ch} (hc : cs[j]? = some c)
    (goals : List Nat) : Engine.Gives L.C (L.input cs) goals j (L.tok c) where
  sound a t h := by
    obtain ⟨rfl, e, he, hh⟩ := (tok_terms ok c a t).mp h
    exact ⟨e, he, c, hc, hh, rfl⟩
  all a t h _ := by
    obtain ⟨e, he, c', hc', hh, rfl⟩ := h
    rw [hc] at hc'; cases hc'
    exact (tok_terms ok c a _).mpr ⟨rfl, e, he, hh⟩

/-- What `check` does for a restriction is `holdsAtEnd`. -/
theorem holdsAtEnd_eq (rest : List Ch) (k : Check) (ks : List Kid) : holdsAtEnd L.U rest k (ks.map Kid.full) =
    match looksBack k with
    | true => match k.isAboutDigits && digitAhead rest with
      | true => false
      | false => lexHolds L.U rest k (lastKid ks)
    | false => lexHolds L.U rest k [] := by
  cases k with
  | butNot texts => cases ks <;> rfl
  | onlyIf c => cases ks <;> rfl
  | _ => cases ks <;> rfl

/-- `check` answers as the restrictions of the grammar do, those about digits where the digits end. -/
theorem check_iff (cs : List Ch) (j c : Nat) (ks : List Kid) :
    L.check (cs.drop j) c ks = true ↔ (L.input cs).zw j c (ks.map Kid.full) := by
  simp only [input, Tables.input, atEndReading, check]
  split
  · rename_i k hk
    rw [← holdsAtEnd_eq]
    constructor
    · intro h; exact ⟨k, hk, h⟩
    · rintro ⟨k', hk', h⟩; rw [hk] at hk'; cases hk'; exact h
  · rename_i hk
    constructor
    · intro h; cases h
    · rintro ⟨k', hk', _⟩; rw [hk] at hk'; cases hk'

/-- What the grammar derives from an instance is what the engine derives, where no digit follows one that ends with a restriction about the
value of digits. -/
theorem derives_iff (ok : L.Ok G) {nt : Name} {mask A : Nat} (hA : L.X.instId nt mask = some A) {cs : List Ch} {j i : Nat} {t : Raw}
    (h : L.X.isOpen L.C A = false ∨ digitAhead (cs.drop i) = false) :
    Derives G .codePoints (lexReading L.U cs) nt mask j i t ↔
      Der L.C (L.input cs) A j i t ∨ (j = i ∧ L.X.empties.get? A = some t) := by
  rw [compile_correct ok.compiled hA, Tables.der_atEnd ok.digits h]; rfl

/-- The first code point of what is left from a place, and what is left after it. -/
theorem cons_drop {cs₀ cs : List Ch} {c : Ch} {i : Nat} (h : c :: cs = cs₀.drop i) : cs₀[i]? = some c ∧ cs = cs₀.drop (i + 1) := by
  refine ⟨?_, ?_⟩
  · have := congrArg (·[0]?) h
    simpa using this.symm
  · have := congrArg List.tail h
    simpa [List.tail_drop] using this

/-- What is known of a match of `g` at the start of `cs`. -/
structure Match.Right (L : Lexer) (g : Nat) (goals : List Nat) (cs : List Ch) (m : Match) : Prop where
  right : m.st.Right L.C (L.input cs) goals
  rest : m.rest = cs.drop m.st.i
  le : m.st.i ≤ cs.length
  found : ∃ t, m.st.result g = some t

theorem scan_spec (ok : L.Ok G) {g : Nat} {goals : List Nat} (hg : g ∈ goals) {cs₀ : List Ch} :
    ∀ (cs : List Ch) (s : St) (best r : Option Match), L.scan g cs s best = .ok r →
      s.Right L.C (L.input cs₀) goals → cs = cs₀.drop s.i → s.i ≤ cs₀.length →
      (∀ m, best = some m → m.Right L g goals cs₀ ∧ m.st.i ≤ s.i ∧
        ∀ i t, Der L.C (L.input cs₀) g 0 i t → i ≤ s.i → i ≤ m.st.i) →
      (best = none → ∀ i t, Der L.C (L.input cs₀) g 0 i t → s.i < i) →
      (∀ m, r = some m → m.Right L g goals cs₀ ∧
        ∀ i t, Der L.C (L.input cs₀) g 0 i t → i ≤ m.st.i) ∧
      (r = none → ∀ i t, ¬ Der L.C (L.input cs₀) g 0 i t) := by
  have hC : L.C.Ok := ok.compiled.ok
  intro cs
  -- nothing reaches past a boundary where the next element is refused or missing
  have stop : ∀ (s : St) (best r : Option Match), .ok best = Res.ok r →
      (∀ i t, Der L.C (L.input cs₀) g 0 i t → i ≤ s.i) →
      (∀ m, best = some m → m.Right L g goals cs₀ ∧ m.st.i ≤ s.i ∧
        ∀ i t, Der L.C (L.input cs₀) g 0 i t → i ≤ s.i → i ≤ m.st.i) →
      (best = none → ∀ i t, Der L.C (L.input cs₀) g 0 i t → s.i < i) →
      (∀ m, r = some m → m.Right L g goals cs₀ ∧
        ∀ i t, Der L.C (L.input cs₀) g 0 i t → i ≤ m.st.i) ∧
      (r = none → ∀ i t, ¬ Der L.C (L.input cs₀) g 0 i t) := by
    intro s best r h hs hb hn
    cases h
    refine ⟨fun m hm => ⟨(hb m hm).1, fun i t hd => (hb m hm).2.2 i t hd (hs i t hd)⟩,
      fun he i t hd => ?_⟩
    have := hs i t hd; have := hn he i t hd; omega
  induction cs with
  | nil =>
    intro s best r h right hcs hle hb hn
    refine stop s best r h (fun i t hd => hd.stuck hg fun a t' hk => ?_) hb hn
    have : cs₀[s.i]? = none := by
      have := congrArg List.length hcs
      simp only [List.length_nil, List.length_drop] at this
      exact List.getElem?_eq_none (by omega)
    obtain ⟨_, _, c, hc, _⟩ := hk
    rw [this] at hc; cases hc
  | cons c cs ih =>
    intro s best r h right hcs hle hb hn
    have hc : cs₀[s.i]? = some c := by
      have := congrArg (·[0]?) hcs
      simpa using this.symm
    have hcs' : cs = cs₀.drop (s.i + 1) := by
      have := congrArg List.tail hcs
      simpa [List.tail_drop] using this
    have hk := gives ok hc goals
    have hle' : s.i + 1 ≤ cs₀.length := by
      have := (List.getElem?_eq_some_iff.mp hc).1; omega
    simp only [scan] at h
    split at h
    · rename_i hf
      exact stop s best r h (fun i t hd => hd.stuck hg (right.refused hC hk hf)) hb hn
    · rename_i s' hf
      obtain ⟨right', hi⟩ := St.feed_right hC right hk
        (fun c ks => by rw [hcs']; exact check_iff _ _ _ _) hf
      refine ih s' _ r h right' (by rw [hi]; exact hcs') (by omega) ?_ ?_
      · intro m hm
        split at hm
        · rename_i ht
          cases hm
          exact ⟨⟨right', by rw [hi]; exact hcs', by simp only; omega, right'.has_iff.mp ht⟩,
            Nat.le_refl _, fun i t _ h => h⟩
        · rename_i ht
          obtain ⟨h₁, h₂, h₃⟩ := hb m hm
          refine ⟨h₁, by omega, fun i t hd hi' => ?_⟩
          by_cases e : i = s'.i
          · subst e; exact absurd (right'.has_iff.mpr ⟨t, right'.result_complete hg hd⟩) ht
          · exact h₃ i t hd (by omega)
      · intro hm i t hd
        split at hm
        · cases hm
        · rename_i ht
          have := hn hm i t hd
          by_cases e : i = s'.i
          · subst e; exact absurd (right'.has_iff.mpr ⟨t, right'.result_complete hg hd⟩) ht
          · omega
    · cases h
    · cases h

/-- `longest` finds the longest match of `g`, or that there is none, and the state of a match
answers for every goal. -/
theorem longest_spec (ok : L.Ok G) {g : Nat} {others : List Nat} {cs : List Ch} {r : Option Match}
    (h : L.longest (L.goal g others) cs = .ok r) :
    (∀ m, r = some m → m.Right L g (g :: others) cs ∧
      ∀ i t, Der L.C (L.input cs) g 0 i t → i ≤ m.st.i) ∧
    (r = none → ∀ i t, ¬ Der L.C (L.input cs) g 0 i t) := by
  have hC : L.C.Ok := ok.compiled.ok
  simp only [longest] at h
  split at h
  · rename_i s hs
    obtain ⟨right, hi⟩ := St.init_right (goals := g :: others) (I := L.input cs) hC
      (fun c ks => check_iff cs 0 c ks) hs
    refine scan_spec ok List.mem_cons_self cs s none r h right (by simp [hi]) (by omega)
      (fun m hm => by cases hm) (fun _ i t hd => ?_)
    have := Engine.Der.lt hC hd; omega
  · cases h
  · cases h

/-! ## The lexer has an answer

The engine meets no limit in a text that its tables can index, so only an ambiguous text has none. -/

theorem scan_ends (ok : L.Ok G) {g : Nat} {goals : List Nat} {cs₀ : List Ch} (hl : cs₀.length < 2 ^ 63) :
    ∀ (cs : List Ch) (s : St) (best : Option Match), s.Right L.C (L.input cs₀) goals → cs = cs₀.drop s.i → s.i ≤ cs₀.length →
      L.scan g cs s best ≠ .limit := by
  have hC : L.C.Ok := ok.compiled.ok
  intro cs
  induction cs with
  | nil => intro s best _ _ _; exact nofun
  | cons c cs ih =>
    intro s best right hcs hle
    obtain ⟨hc, hcs'⟩ := cons_drop hcs
    have hlt := (List.getElem?_eq_some_iff.mp hc).1
    have hzw : ∀ c ks, L.check cs c ks = true ↔ (L.input cs₀).zw (s.i + 1) c (ks.map Kid.full) :=
      fun c ks => by rw [hcs']; exact check_iff _ _ _ _
    simp only [scan]
    split
    · exact nofun
    · rename_i s' hf
      obtain ⟨right', hi⟩ := St.feed_right hC right (gives ok hc goals) hzw hf
      exact ih s' _ right' (by rw [hi]; exact hcs') (by omega)
    · exact nofun
    · rename_i hf; exact absurd hf (St.feed_ends hC ok.compiled.tame right (gives ok hc goals) hzw (by omega))

theorem longest_ends (ok : L.Ok G) {g : Nat} {others : List Nat} {cs : List Ch} (hl : cs.length < 2 ^ 63) :
    L.longest (L.goal g others) cs ≠ .limit := by
  have hC : L.C.Ok := ok.compiled.ok
  have ends := St.init_ends (goals := g :: others) (I := L.input cs) hC ok.compiled.tame (fun c ks => check_iff cs 0 c ks)
  simp only [longest]
  split
  · rename_i s hs
    obtain ⟨right, hi⟩ := St.init_right (goals := g :: others) (I := L.input cs) hC (fun c ks => check_iff cs 0 c ks) hs
    exact scan_ends ok hl cs s none right (by simp [hi]) (by omega)
  · exact nofun
  · rename_i h; exact absurd h ends

theorem readOn_ends (ok : L.Ok G) {goals : List Nat} {cs₀ : List Ch} (hl : cs₀.length < 2 ^ 63) :
    ∀ (n : Nat) (cs : List Ch) (s : St), s.Right L.C (L.input cs₀) goals → cs = cs₀.drop s.i → L.readOn n cs s ≠ .limit := by
  have hC : L.C.Ok := ok.compiled.ok
  intro n
  induction n with
  | zero => intro cs s _ _; exact nofun
  | succ n ih =>
    intro cs s right hcs
    cases cs with
    | nil => exact nofun
    | cons c cs =>
      obtain ⟨hc, hcs'⟩ := cons_drop hcs
      have hlt := (List.getElem?_eq_some_iff.mp hc).1
      have hzw : ∀ c ks, L.check cs c ks = true ↔ (L.input cs₀).zw (s.i + 1) c (ks.map Kid.full) :=
        fun c ks => by rw [hcs']; exact check_iff _ _ _ _
      simp only [readOn]
      split
      · exact nofun
      · rename_i s' hf
        obtain ⟨right', hi⟩ := St.feed_right hC right (gives ok hc goals) hzw hf
        exact ih cs s' right' (by rw [hi]; exact hcs')
      · exact nofun
      · rename_i hf; exact absurd hf (St.feed_ends hC ok.compiled.tame right (gives ok hc goals) hzw (by omega))

theorem exactly_ends (ok : L.Ok G) {goals : List Nat} {cs : List Ch} {n : Nat} (hl : cs.length < 2 ^ 63) :
    L.exactly goals cs n ≠ .limit := by
  have hC : L.C.Ok := ok.compiled.ok
  have ends := St.init_ends (goals := goals) (I := L.input cs) hC ok.compiled.tame (fun c ks => check_iff cs 0 c ks)
  simp only [exactly]
  split
  · rename_i s hs
    obtain ⟨right, hi⟩ := St.init_right (goals := goals) (I := L.input cs) hC (fun c ks => check_iff cs 0 c ks) hs
    exact readOn_ends ok hl n cs s right (by rw [hi]; rfl)
  · exact nofun
  · rename_i h; exact absurd h ends

end Lexer
end EcmaParse
