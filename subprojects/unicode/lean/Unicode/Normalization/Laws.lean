import Unicode.Entries
import Unicode.Normalization.Ordering

/-!
# What the normalization forms come to, one after the other

UAX #15 §7: "any chain of normalizations is equivalent to a single normalization, which is: a compatibility normalization, if any
normalization is a compatibility normalization", and "a composition normalization, if the final normalization is a composition
normalization". That is `normalize_normalize`, and "[a]ll of the transformations are idempotent" is a case of it.

What it takes of the data is in `IsNormalizing`: decompositions end, composites are what they are decomposed to, and no mark has a
compatibility mapping. `editions_are_normalizing` says that it is so of every version that is here.
-/

namespace Unicode

namespace Database

variable (db : Database)

/-- What the laws of the normalization forms ask of the data of a version. -/
structure IsNormalizing : Prop where
  /-- "until no characters can be further decomposed" (D64): what a full decomposition has can't be. -/
  isFull (isCompatible : Bool) (c : Nat) : ∀ d ∈ db.decompose isCompatible c, db.mapping? isCompatible d = none
  /-- "a Primary Composite P which is canonically equivalent to the sequence <L, C>" (D117). -/
  ofComposite {l c p : Nat} : db.composite? l c = some p → db.mapping? false p = some [l, c]
  /-- A mapping says something. -/
  ofMapping {isCompatible : Bool} {c : Nat} {text : List Nat} : db.mapping? isCompatible c = some text → text ≠ []
  /-- A character that is no starter has a canonical mapping or none. -/
  ofMark {c : Nat} : db.isStarter c = false → db.mapping? true c = db.mapping? false c

variable {db}

/-! ## Mappings -/

/-- A canonical mapping is applied in the compatibility forms too. -/
theorem mapping?_true {c : Nat} {text : List Nat} (h : db.mapping? false c = some text) : db.mapping? true c = some text := by
  unfold mapping? at h ⊢
  cases hs : Hangul.mapping? c with
  | some _ => rw [hs] at h; exact h
  | none =>
    rw [hs] at h
    cases hm : db.decompositionMappingTable.sequence Gen.sequences c with
    | none => rw [hm] at h; cases h
    | some _ =>
      rw [hm] at h
      dsimp only at h ⊢
      cases ht : db.decompositionType c <;> rw [ht] at h <;> first | exact h | cases h

theorem mapping?_false {c : Nat} (h : db.mapping? true c = none) : db.mapping? false c = none := by
  cases hm : db.mapping? false c with
  | none => rfl
  | some text => rw [mapping?_true hm] at h; cases h

/-- What two functions make of each element is the same, and so is what they make of the list. -/
theorem flatMap_congr {f g : Nat → List Nat} {text : List Nat} (h : ∀ c ∈ text, f c = g c) : text.flatMap f = text.flatMap g := by
  induction text with
  | nil => rfl
  | cons c rest ih => rw [List.flatMap_cons, List.flatMap_cons, h c (by simp), ih fun d hd => h d (List.mem_cons_of_mem c hd)]

theorem decomposeWith_of_none {isCompatible : Bool} {c : Nat} (h : db.mapping? isCompatible c = none) :
    ∀ depth, db.decomposeWith isCompatible depth c = [c]
  | 0 => rfl
  | _ + 1 => by rw [decomposeWith, h]

theorem decompose_of_none {isCompatible : Bool} {c : Nat} (h : db.mapping? isCompatible c = none) :
    db.decompose isCompatible c = [c] := decomposeWith_of_none h _

/-- Characters that can't be decomposed stay as they are. -/
theorem flatMap_decompose {isCompatible : Bool} {text : List Nat} (h : ∀ c ∈ text, db.mapping? isCompatible c = none) :
    text.flatMap (db.decompose isCompatible) = text := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    rw [List.flatMap_cons, decompose_of_none (h c (by simp)), ih fun d hd => h d (List.mem_cons_of_mem _ hd)]; rfl

/-- To go deeper makes no difference when nothing is left to decompose. -/
theorem decomposeWith_succ {isCompatible : Bool} {depth c : Nat}
    (h : ∀ d ∈ db.decomposeWith isCompatible depth c, db.mapping? isCompatible d = none) :
    db.decomposeWith isCompatible (depth + 1) c = db.decomposeWith isCompatible depth c := by
  induction depth generalizing c with
  | zero => exact decomposeWith_of_none (h c (by simp [decomposeWith])) 1
  | succ depth ih =>
    rw [decomposeWith]
    cases hm : db.mapping? isCompatible c with
    | none => rw [decomposeWith, hm]
    | some text =>
      have hd : db.decomposeWith isCompatible (depth + 1) c = text.flatMap (db.decomposeWith isCompatible depth) := by
        rw [decomposeWith, hm]
      rw [hd] at h ⊢
      dsimp only
      have : ∀ d ∈ text, db.decomposeWith isCompatible (depth + 1) d = db.decomposeWith isCompatible depth d :=
        fun d hd => ih fun e he => h e (List.mem_flatMap.2 ⟨d, hd, he⟩)
      exact flatMap_congr this

/-- The decomposition of a character is that of what it is mapped to. -/
theorem IsNormalizing.decompose_of_mapping (h : db.IsNormalizing) {isCompatible : Bool} {c : Nat} {text : List Nat}
    (hm : db.mapping? isCompatible c = some text) : db.decompose isCompatible c = text.flatMap (db.decompose isCompatible) := by
  have hd : db.decompose isCompatible c = text.flatMap (db.decomposeWith isCompatible 2) := by
    show db.decomposeWith isCompatible (2 + 1) c = _
    rw [decomposeWith, hm]
  have hf := h.isFull isCompatible c
  rw [hd] at hf ⊢
  exact (flatMap_congr fun d hd => decomposeWith_succ (depth := 2) fun e he => hf e (List.mem_flatMap.2 ⟨d, hd, he⟩)).symm

/-- That of a composite is that of its two parts. -/
theorem IsNormalizing.decompose_composite (h : db.IsNormalizing) (isCompatible : Bool) {l c p : Nat}
    (hp : db.composite? l c = some p) : db.decompose isCompatible p =
    db.decompose isCompatible l ++ db.decompose isCompatible c := by
  have hm : db.mapping? isCompatible p = some [l, c] := by
    cases isCompatible with
    | false => exact h.ofComposite hp
    | true => exact mapping?_true (h.ofComposite hp)
  rw [h.decompose_of_mapping hm, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-! ## Composing changes no decomposition -/

theorem IsNormalizing.order_composeAfter (h : db.IsNormalizing) {isCompatible : Bool} {rest : List Nat}
    (hr : ∀ c ∈ rest, db.mapping? isCompatible c = none) (l : Nat) {between : List Nat}
    (hb : ∀ c ∈ between, db.mapping? isCompatible c = none) :
    db.order ((db.composeAfter l between rest).flatMap (db.decompose isCompatible)) =
      db.order (db.decompose isCompatible l ++ (between.reverse ++ rest)) := by
  have hb' {between : List Nat} (hb : ∀ c ∈ between, db.mapping? isCompatible c = none) :
      between.reverse.flatMap (db.decompose isCompatible) = between.reverse :=
    flatMap_decompose fun c hc => hb c (List.mem_reverse.1 hc)
  induction rest generalizing l between with
  | nil => rw [composeAfter, List.flatMap_cons, hb' hb, List.append_nil]
  | cons c rest ih =>
    have hc : db.mapping? isCompatible c = none := hr c (by simp)
    have hr := fun d hd => hr d (List.mem_cons_of_mem c hd)
    have hnot : db.order ((match db.isStarter c with
        | true => l :: (between.reverse ++ db.composeAfter c [] rest)
        | false => db.composeAfter l (c :: between) rest).flatMap (db.decompose isCompatible)) =
        db.order (db.decompose isCompatible l ++ (between.reverse ++ c :: rest)) := by
      split
      · rw [List.flatMap_cons, List.flatMap_append, hb' hb]
        refine db.order_append_congr _ (db.order_append_congr _ ?_)
        rw [ih hr c (by simp), decompose_of_none hc]; rfl
      · rw [ih hr l (by simpa [hc] using hb)]
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [composeAfter]
    split
    · next p hblocked hp =>
      rw [ih hr p hb, h.decompose_composite isCompatible hp, decompose_of_none hc, List.append_assoc]
      refine db.order_append_congr _ ?_
      refine db.order_move (fun b hb => ?_) rest
      have hall := List.any_eq_false.1 hblocked b (List.mem_reverse.1 hb)
      simp only [Bool.or_eq_true, not_or, Nat.ble_eq, isStarter, Nat.beq_eq] at hall
      exact db.isReorderable_iff.2 ⟨by omega, by omega⟩
    · exact hnot

theorem IsNormalizing.order_compose (h : db.IsNormalizing) {isCompatible : Bool} {text : List Nat}
    (ht : ∀ c ∈ text, db.mapping? isCompatible c = none) :
    db.order ((db.compose text).flatMap (db.decompose isCompatible)) = db.order text := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    have hc : db.mapping? isCompatible c = none := ht c (by simp)
    have hr := fun d hd => ht d (List.mem_cons_of_mem c hd)
    rw [compose]
    split
    · rw [h.order_composeAfter hr c (by simp), decompose_of_none hc]; rfl
    · rw [List.flatMap_cons, decompose_of_none hc]
      exact db.order_append_congr [c] (ih hr)

/-! ## Decompositions of decompositions -/

theorem IsNormalizing.isFull_decomposition (h : db.IsNormalizing) {isCompatible : Bool} {text : List Nat} :
    ∀ c ∈ db.decomposition isCompatible text, db.mapping? isCompatible c = none := by
  intro c hc
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.1 ((db.mem_order).1 hc)
  exact h.isFull isCompatible d c hd

/-- A text that is decomposed and in order is its own decomposition. -/
theorem decomposition_of_isFull {isCompatible : Bool} {text : List Nat} (hf : ∀ c ∈ text, db.mapping? isCompatible c = none)
    (ho : db.order text = text) : db.decomposition isCompatible text = text := by
  rw [decomposition, flatMap_decompose hf, ho]

/-- The compatibility decomposition of what the canonical one of a character has is that of the character. -/
theorem IsNormalizing.flatMap_decompose_decomposeWith (h : db.IsNormalizing) (depth c : Nat) :
    (db.decomposeWith false depth c).flatMap (db.decompose true) = db.decompose true c := by
  induction depth generalizing c with
  | zero => simp [decomposeWith]
  | succ depth ih =>
    rw [decomposeWith]
    cases hm : db.mapping? false c with
    | none => simp
    | some text =>
      dsimp only
      rw [h.decompose_of_mapping (mapping?_true hm), List.flatMap_assoc]
      exact flatMap_congr fun d _ => ih d

/-- What the canonical ordering exchanges is still exchanged when what else can be decomposed is. -/
theorem IsNormalizing.order_flatMap_insert (h : db.IsNormalizing) {a : Nat} {rest : List Nat}
    (ha : db.mapping? false a = none) (hr : ∀ c ∈ rest, db.mapping? false c = none) :
    db.order ((db.insert a rest).flatMap (db.decompose true)) = db.order ((a :: rest).flatMap (db.decompose true)) := by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    rw [insert]
    split
    · next hab =>
      have hc := db.isReorderable_iff.1 hab
      have mark {c : Nat} (hc : 0 < db.canonicalCombiningClass c) (hm : db.mapping? false c = none) :
          db.decompose true c = [c] := by
        have hs : db.isStarter c = false := by
          rw [Bool.eq_false_iff]; intro hs; have : db.canonicalCombiningClass c = 0 := Nat.eq_of_beq_eq_true hs; omega
        exact decompose_of_none ((h.ofMark hs).trans hm)
      have hb := mark hc.1 (hr b (by simp))
      have ha' := mark (by omega : 0 < db.canonicalCombiningClass a) ha
      have ih := ih fun c hc => hr c (List.mem_cons_of_mem b hc)
      rw [List.flatMap_cons, hb, db.order_append_congr [b] ih]
      simp only [List.flatMap_cons, ha', hb, List.cons_append, List.nil_append]
      rw [order, order, order, order, db.insert_insert hab]
    · rfl

theorem IsNormalizing.order_flatMap_order (h : db.IsNormalizing) {text : List Nat} (ht : ∀ c ∈ text, db.mapping? false c = none) :
    db.order ((db.order text).flatMap (db.decompose true)) = db.order (text.flatMap (db.decompose true)) := by
  induction text with
  | nil => rfl
  | cons a rest ih =>
    have hr := fun c hc => ht c (List.mem_cons_of_mem a hc)
    rw [order, h.order_flatMap_insert (ht a (by simp)) fun c hc => hr c ((db.mem_order).1 hc), List.flatMap_cons,
        List.flatMap_cons]
    exact db.order_append_congr _ (ih hr)

/-- The decomposition of a decomposition is by the compatibility mappings if one of the two is. -/
theorem IsNormalizing.decomposition_decomposition (h : db.IsNormalizing) (k k' : Bool) (text : List Nat) :
    db.decomposition k (db.decomposition k' text) = db.decomposition (k || k') text := by
  have hf : ∀ c ∈ db.decomposition k' text, db.mapping? k' c = none := h.isFull_decomposition
  match k, k' with
  | false, false | true, true => exact decomposition_of_isFull hf (db.order_order _)
  | false, true => exact decomposition_of_isFull (fun c hc => mapping?_false (hf c hc)) (db.order_order _)
  | true, false =>
    show db.order ((db.order (text.flatMap (db.decompose false))).flatMap (db.decompose true)) = _
    rw [h.order_flatMap_order fun c hc => by obtain ⟨d, _, hd⟩ := List.mem_flatMap.1 hc; exact h.isFull false d c hd,
        List.flatMap_assoc]
    exact congrArg db.order (flatMap_congr fun c _ => h.flatMap_decompose_decomposeWith _ c)

/-- Composing changes no decomposition. -/
theorem IsNormalizing.decomposition_compose (h : db.IsNormalizing) (k k' : Bool) (text : List Nat) :
    db.decomposition k (db.compose (db.decomposition k' text)) = db.decomposition (k || k') text := by
  have same (k : Bool) {d : List Nat} (hf : ∀ c ∈ d, db.mapping? k c = none) (ho : db.order d = d) :
      db.decomposition k (db.compose d) = d := (h.order_compose hf).trans ho
  have hf : ∀ c ∈ db.decomposition k' text, db.mapping? k' c = none := h.isFull_decomposition
  match k, k' with
  | false, false | true, true => exact same _ hf (db.order_order _)
  | false, true => exact same _ (fun c hc => mapping?_false (hf c hc)) (db.order_order _)
  | true, false =>
    have : db.decomposition false (db.compose (db.decomposition false text)) = db.decomposition false text :=
        same _ hf (db.order_order _)
    have h1 := h.decomposition_decomposition true false (db.compose (db.decomposition false text))
    rw [this, h.decomposition_decomposition] at h1
    exact h1.symm

/-! ## Chains of forms -/

/-- The form with these two properties. -/
def _root_.Unicode.Form.of : (isCompatible isComposed : Bool) → Form
  | false, false => .nfd
  | true, false => .nfkd
  | false, true => .nfc
  | true, true => .nfkc

theorem IsNormalizing.decomposition_normalize (h : db.IsNormalizing) (k : Bool) (g : Form) (text : List Nat) :
    db.decomposition k (db.normalize g text) = db.decomposition (k || g.isCompatible) text := by
  unfold normalize
  split
  · exact h.decomposition_decomposition k _ text
  · exact h.decomposition_compose k _ text

/-- UAX #15 §7: "any chain of normalizations is equivalent to a single normalization", for the data of a version that is as it has
to be. -/
theorem IsNormalizing.normalize_normalize (h : db.IsNormalizing) (f g : Form) (text : List Nat) :
    db.normalize f (db.normalize g text) = db.normalize (.of (f.isCompatible || g.isCompatible) f.isComposed) text := by
  have hof (a b : Bool) : (Form.of a b).isCompatible = a ∧ (Form.of a b).isComposed = b := by cases a <;> cases b <;> exact ⟨rfl,
      rfl⟩
  rw [normalize, h.decomposition_normalize]
  conv => rhs; rw [normalize, (hof _ _).1, (hof _ _).2]
end Database

end Unicode
