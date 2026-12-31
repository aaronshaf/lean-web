import Wasm.Binary.Types
import Wasm.Gen.BinaryInstructions

/-!
# Decoding what stands behind an opcode

A reader for each of the small grammars of `5.3-binary.instructions`, and the loop that reads instructions one after the other (spec 016 FR2).
-/

namespace Wasm.Binary

/-- `Bcastop` -/
def Bcastop : Reading CastOp := .byFirst (G := Spec.Bcastop)
  [.byte 0x00 _ .mk, .byte 0x01 _ .NULL, .byte 0x02 _ .NULL_2, .byte 0x03 _ .NULL_NULL] (fun _ => .castFlags) (by
    intro bs v g
    cases g <;> exact Complete.intro rfl Reading.pure_intro)

/-- `Bblocktype` -/
def Bblocktype : Reading BlockType :=
  (Reading.either isCode
    (Reading.either (· == 0x40) (.byFirst (G := fun bs v => bs = [0x40] ∧ v = BlockType.RESULT none) [.byte 0x40 _ ⟨rfl, rfl⟩] (fun _ => .blockType) (by
        rintro _ _ ⟨rfl, rfl⟩; exact Complete.intro rfl Reading.pure_intro))
      ((Bvaltype .blockType).map fun t => .RESULT (some t))
      (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl⟩)
      (by
        rintro _ _ ⟨_, g, rfl⟩
        obtain ⟨b, rest, rfl, h⟩ := valtype_begins g
        exact ⟨b, rest, rfl, by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; rintro rfl; revert h; decide⟩))
    (typeIndex.map .IDX)
    (by
      rintro _ _ (⟨rfl, rfl⟩ | ⟨_, g, rfl⟩)
      · exact ⟨_, _, rfl, rfl⟩
      · obtain ⟨b, rest, rfl, h⟩ := valtype_begins g
        exact ⟨b, rest, rfl, by simp only [isCode, Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    (by
      rintro _ _ ⟨_, g, rfl⟩
      obtain ⟨i, g, positive, _⟩ := typeIndex_derives.mp g
      exact positive_begins g positive)).of Spec.Bblocktype (by
    intro bs v
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨_, g, rfl⟩) | ⟨_, g, rfl⟩)
      · exact .RESULT
      · exact .RESULT_2 g
      · obtain ⟨i, g, positive, e⟩ := typeIndex_derives.mp g
        obtain ⟨n, e, e'⟩ := Option.bind_eq_some_iff.mp e
        exact .IDX g positive e e'
    · rintro (_ | g | ⟨g, positive, e, e'⟩)
      · exact .inl (.inl ⟨rfl, rfl⟩)
      · exact .inl (.inr ⟨_, g, rfl⟩)
      · exact .inr ⟨_, typeIndex_derives.mpr ⟨_, g, positive, Option.bind_eq_some_iff.mpr ⟨_, e, e'⟩⟩, rfl⟩)

/-- `Bcatch` -/
def Bcatch : Reading Catch := .byFirst (G := Spec.Bcatch)
  [⟨0x00, .map2 .CATCH Btagidx Blabelidx, by rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .CATCH g_1 g_2⟩,
    ⟨0x01, .map2 .CATCH_REF Btagidx Blabelidx, by rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .CATCH_REF g_1 g_2⟩,
    ⟨0x02, .map .CATCH_ALL Blabelidx, by rintro _ _ ⟨_, g, rfl⟩; exact .CATCH_ALL g⟩,
    ⟨0x03, .map .CATCH_ALL_REF Blabelidx, by rintro _ _ ⟨_, g, rfl⟩; exact .CATCH_ALL_REF g⟩]
  (fun _ => .catchKind) (by
    intro bs v g
    cases g with
    | CATCH g_1 g_2 | CATCH_REF g_1 g_2 => exact Complete.intro rfl (Reading.map2_intro g_1 g_2)
    | CATCH_ALL g | CATCH_ALL_REF g => exact Complete.intro rfl (Reading.map_intro g))

/-- The alignment, whose bit 6 says that the index of a memory follows. -/
def alignment : Reading U32 := Bu32.check (fun n => if n.toNat < 128 then some n else none) .memoryFlags

/-- What follows an alignment: the offset, and where bit 6 is there the index of the memory before it. -/
def afterAlignment (n : U32) : Reading MemIdxOp :=
  if n.toNat < 64 then Bu64.map fun m => (BitVec.ofNat 32 0, { ALIGN := n, OFFSET := m })
  else .map2 (fun x m => (x, { ALIGN := BitVec.ofNat 32 (n.toNat - 64), OFFSET := m })) Bmemidx Bu64

/-- `Bmemarg` -/
def Bmemarg : Reading MemIdxOp := (alignment.bind afterAlignment).of Spec.Bmemarg (by
    intro bs v
    constructor
    · rintro ⟨n, _, _, rfl, ⟨n', g, e⟩, g'⟩
      dsimp only at e
      split at e
      · next small =>
        cases e
        unfold afterAlignment at g'
        split at g'
        · next h => obtain ⟨_, g', rfl⟩ := g'; exact .u64 g g' h
        · next h =>
          obtain ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩ := g'
          rw [← List.append_assoc]
          exact .u64_2 g g_1 g_2 (by omega) small (uN.mk?_eq_some.mpr (toNat_small (by omega)))
      · cases e
    · rintro (⟨g, g', h⟩ | ⟨g, g_1, g_2, large, small, is⟩)
      · exact ⟨_, _, _, rfl, ⟨_, g, ite_eq_left (by omega)⟩, by unfold afterAlignment; rw [ite_eq_left h]; exact ⟨_, g', rfl⟩⟩
      · refine ⟨_, _, _, List.append_assoc .., ⟨_, g, ite_eq_left (by omega)⟩, ?_⟩
        unfold afterAlignment
        rw [ite_eq_right (by omega)]
        refine ⟨_, _, _, _, rfl, g_1, g_2, ?_⟩
        have := uN.mk?_eq_some.mp is
        rw [BitVec.eq_of_toNat_eq (this.trans (toNat_small (by omega)).symm)])

/-- `Blaneidx`: the byte itself. -/
def Blaneidx : Reading LaneIdx := (Bbyte.map fun b => BitVec.ofNat 8 b.toNat).of Spec.Blaneidx (by
    intro bs v
    constructor
    · rintro ⟨b, g, rfl⟩
      have := b.toNat_lt
      exact .mk (l := BitVec.ofNat 32 b.toNat) (Byte.mk?_eq_some.mpr (toNat_small (by omega)).symm) g
        (uN.mk?_eq_some.mpr ((toNat_small (by omega)).trans (toNat_small (by omega)).symm))
    · rintro ⟨e, g, e'⟩
      refine ⟨_, g, BitVec.eq_of_toNat_eq ?_⟩
      rw [uN.mk?_eq_some.mp e', ← Byte.mk?_eq_some.mp e, toNat_small (UInt8.toNat_lt _)])

/-! ## One after the other, up to a byte that begins none -/

/-- Values up to one of the bytes `stop`, which is left where it is. `k` is how many there can be at most. -/
def many {α : Type} (r : Reader α) (stop : Byte → Bool) : (k : Nat) → (before : List α) → Reader (List α)
  | 0, before, a, i => if h : i < a.size then if stop a[i] then .ok before.reverse i else .fail .unexpectedEnd i else .fail .unexpectedEnd i
  | k + 1, before, a, i =>
    if h : i < a.size then
      if stop a[i] then .ok before.reverse i
      else match r a i with
        | .ok v j => many r stop k (v :: before) a j
        | .fail why place => .fail why place
    else .fail .unexpectedEnd i

/-- What `many` accepts: strings of the grammar, one after the other, in front of a byte that stops it. -/
theorem many_ok {α : Type} {n : Nat} {r : Reader α} {G : List Byte → α → Prop} {stop : Byte → Bool} (hr : Reads n r G)
    (goes_on : Begins G fun b => !stop b) :
    ∀ (k : Nat) (before : List α) (a : ByteArray) (i j : Nat) (_ : i ≤ a.size) (_ : a.size ≤ i + n) (_ : a.size ≤ i + k) (ws : List α),
      many r stop k before a i = .ok ws j ↔
        ∃ vs bss, ws = before.reverse ++ vs ∧ Span a i bss.flatten j ∧ Each G bss vs ∧ ∃ h : j < a.size, stop a[j] = true := by
  intro k
  induction k with
  | zero =>
    intro before a i j hi low few ws
    unfold many
    rw [dite_eq_right (by omega)]
    constructor
    · nofun
    · rintro ⟨_, _, _, s, _, inside, _⟩; have := s.le; omega
  | succ k ih =>
    intro before a i j hi low few ws
    unfold many
    constructor
    · intro h
      split at h
      · next inside =>
        split at h
        · next stops =>
          obtain ⟨rfl, rfl⟩ := Read.ok.inj h
          exact ⟨[], [], by simp, Span.nil.mpr rfl, Each.nil.mpr rfl, inside, stops⟩
        · split at h
          · next v m e =>
            obtain ⟨bs, s, g⟩ := (hr a i hi low _ _).mp e
            obtain ⟨b, rest, rfl, _⟩ := goes_on _ _ g
            have some_byte := s.2
            simp only [List.length_cons] at some_byte
            obtain ⟨vs, bss, rfl, s', each, stops⟩ := (ih _ a m j (s.le_size hi) (by omega) (by omega) _).mp h
            exact ⟨v :: vs, _ :: bss, by simp, Span.append.mpr ⟨m, s, s'⟩, Each.cons.mpr ⟨_, bss, rfl, g, each⟩, stops⟩
          · cases h
      · cases h
    · rintro ⟨vs, bss, rfl, s, each, inside, stops⟩
      have := s.le
      rw [dite_eq_left (by omega)]
      cases vs with
      | nil =>
        obtain rfl := Each.nil.mp each
        obtain rfl := Span.nil.mp s
        rw [ite_eq_left stops]; simp
      | cons v vs =>
        obtain ⟨bs, bss, rfl, g, each⟩ := Each.cons.mp each
        obtain ⟨m, s, s'⟩ := Span.append.mp (show Span a i (bs ++ bss.flatten) j from s)
        have read := (hr a i hi low v m).mpr ⟨bs, s, g⟩
        have after := each
        obtain ⟨b, rest, rfl, no⟩ := goes_on _ _ g
        have some_byte := s.2
        simp only [List.length_cons] at some_byte
        obtain ⟨_, rfl, _⟩ := Span.cons.mp s
        rw [ite_eq_right (by simpa using no)]
        simp only [read]
        exact (ih _ a m j (s.le_size hi) (by omega) (by omega) _).mpr ⟨vs, bss, by simp, s', after, inside, stops⟩

/-! ## Instructions by their first byte, and by the number behind it -/

/-- An instruction whose operands are read by `rest`, behind its first byte. -/
abbrev Opcode := Row Spec.Binstr

variable {α β γ δ : Type}

def Opcode.one {f : α → Instr} (b : Byte) (r : Reading α) (h : ∀ {bs x}, r.derives bs x → Spec.Binstr ([b] ++ bs) (f x)) : Opcode :=
  ⟨b, r.map f, by rintro _ _ ⟨_, g, rfl⟩; exact h g⟩

def Opcode.two {f : α → β → Instr} (b : Byte) (r_1 : Reading α) (r_2 : Reading β)
    (h : ∀ {bs bs_1 x y}, r_1.derives bs x → r_2.derives bs_1 y → Spec.Binstr ([b] ++ bs ++ bs_1) (f x y)) : Opcode :=
  ⟨b, .map2 f r_1 r_2, by rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact h g_1 g_2⟩

/-- A production that begins with a number, by that number. -/
structure ByNumber {α : Type} (G : List Byte → α → Prop) where
  number : Nat
  rest : Reading α
  sound : ∀ bs_1 bs_2 v, Spec.Bu32 bs_1 (BitVec.ofNat 32 number) → rest.derives bs_2 v → G (bs_1 ++ bs_2) v

namespace ByNumber
variable {G : List Byte → α → Prop}

/-- The rows have every string of the grammar. -/
def Complete (rows : List (ByNumber G)) : Prop :=
  ∀ bs v, G bs v →
    ∃ (k : U32) (bs_1 bs_2 : List Byte) (row : ByNumber G), bs = bs_1 ++ bs_2 ∧ Spec.Bu32 bs_1 k ∧ rows.find? (·.number == k.toNat) = some row ∧ row.rest.derives bs_2 v

theorem Complete.intro {rows : List (ByNumber G)} {bs bs_1 bs_2 : List Byte} {v : α} {k : U32} {row : ByNumber G} (e : bs = bs_1 ++ bs_2)
    (g : Spec.Bu32 bs_1 k) (found : rows.find? (·.number == k.toNat) = some row) (d : row.rest.derives bs_2 v) :
    ∃ (k : U32) (bs_1 bs_2 : List Byte) (row : ByNumber G), bs = bs_1 ++ bs_2 ∧ Spec.Bu32 bs_1 k ∧ rows.find? (·.number == k.toNat) = some row ∧ row.rest.derives bs_2 v :=
  ⟨k, bs_1, bs_2, row, e, g, found, d⟩

/-- By the number. `why` says what is wrong with one that no production has, and the place is so many bytes before it. -/
def read (rows : List (ByNumber G)) (why : Nat → Malformed) (back : Nat) : Reader α := fun a i =>
  match u32 a i with
  | .ok k j => match rows.find? (·.number == k.toNat) with
    | some row => row.rest.read a j
    | none => .fail (why k.toNat) (i - back)
  | .fail why place => .fail why place

theorem reads {rows : List (ByNumber G)} (complete : Complete rows) (why : Nat → Malformed) (back n : Nat) : Reads n (read rows why back) G := by
  intro a i hi low v j
  unfold read
  constructor
  · intro h
    split at h
    · next k m e =>
      obtain ⟨bs, s, g⟩ := (reads_u32 n a i hi low _ _).mp e
      split at h
      · next row found =>
        obtain ⟨bs', s', d⟩ := (row.rest.reads n a m (s.le_size hi) (by have := s.le; omega) _ _).mp h
        have is : row.number = k.toNat := by simpa using List.find?_some found
        exact ⟨_, Span.append.mpr ⟨m, s, s'⟩, row.sound _ _ _ (by rw [is, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact g) d⟩
      · cases h
    · cases h
  · rintro ⟨_, s, g⟩
    obtain ⟨k, bs_1, bs_2, row, rfl, g, found, d⟩ := complete _ _ g
    obtain ⟨m, s, s'⟩ := Span.append.mp s
    simp only [(reads_u32 n a i hi low _ _).mpr ⟨_, s, g⟩, found]
    exact (row.rest.reads n a m (s.le_size hi) (by have := s.le; omega) _ _).mpr ⟨_, s', d⟩

/-- A grammar with such rows. -/
def reading (rows : List (ByNumber G)) (why : Malformed) (complete : Complete rows) : Reading α := ⟨read rows (fun _ => why) 0, G, reads complete _ _⟩

end ByNumber

/-- An instruction behind the byte `p`, by the number that follows it. -/
abbrev Numbered (p : Byte) := ByNumber fun bs v => Spec.Binstr (p :: bs) v

namespace Numbered
variable {p : Byte}

def alone {v : Instr} (k : Nat) (h : ∀ {bs}, Spec.Bu32 bs (BitVec.ofNat 32 k) → Spec.Binstr ([p] ++ bs) v) : Numbered p :=
  ⟨k, .pure v, by rintro _ _ _ g_0 ⟨rfl, rfl⟩; rw [List.append_nil]; exact h g_0⟩

def one {f : α → Instr} (k : Nat) (r : Reading α)
    (h : ∀ {bs bs_1 x}, Spec.Bu32 bs (BitVec.ofNat 32 k) → r.derives bs_1 x → Spec.Binstr ([p] ++ bs ++ bs_1) (f x)) : Numbered p :=
  ⟨k, r.map f, by rintro _ _ _ g_0 ⟨_, g, rfl⟩; exact h g_0 g⟩

def two {f : α → β → Instr} (k : Nat) (r_1 : Reading α) (r_2 : Reading β)
    (h : ∀ {bs bs_1 bs_2 x y}, Spec.Bu32 bs (BitVec.ofNat 32 k) → r_1.derives bs_1 x → r_2.derives bs_2 y →
      Spec.Binstr ([p] ++ bs ++ bs_1 ++ bs_2) (f x y)) : Numbered p :=
  ⟨k, .map2 f r_1 r_2, by
    rintro bs _ _ g_0 ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
    have := h g_0 g_1 g_2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this⟩

def four {f : α → β → γ → δ → Instr} (k : Nat) (r_1 : Reading α) (r_2 : Reading β) (r_3 : Reading γ) (r_4 : Reading δ)
    (h : ∀ {bs bs_1 bs_2 bs_3 bs_4 x y z u}, Spec.Bu32 bs (BitVec.ofNat 32 k) → r_1.derives bs_1 x → r_2.derives bs_2 y → r_3.derives bs_3 z →
      r_4.derives bs_4 u → Spec.Binstr ([p] ++ bs ++ bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (f x y z u)) : Numbered p :=
  ⟨k, .map4 f r_1 r_2 r_3 r_4, by
    rintro bs _ _ g_0 ⟨_, _, _, _, _, _, _, _, rfl, g_1, g_2, g_3, g_4, rfl⟩
    have := h g_0 g_1 g_2 g_3 g_4
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this⟩

/-- The rows have every instruction behind the byte. -/
abbrev Complete (rows : List (Numbered p)) : Prop := ByNumber.Complete rows

theorem Complete.intro {rows : List (Numbered p)} {bs bs_1 bs_2 : List Byte} {v : Instr} {k : U32} {row : Numbered p} (e : bs = bs_1 ++ bs_2)
    (g : Spec.Bu32 bs_1 k) (found : rows.find? (·.number == k.toNat) = some row) (d : row.rest.derives bs_2 v) :
    ∃ (k : U32) (bs_1 bs_2 : List Byte) (row : Numbered p), bs = bs_1 ++ bs_2 ∧ Spec.Bu32 bs_1 k ∧ rows.find? (·.number == k.toNat) = some row ∧ row.rest.derives bs_2 v :=
  ByNumber.Complete.intro e g found d

/-- All instructions behind the byte. -/
def _root_.Wasm.Binary.Opcode.numbered (rows : List (Numbered p)) (complete : Complete rows) : Opcode := 
  ⟨p, ⟨ByNumber.read rows (fun k => .illegalOpcode p (some k)) 1, _, ByNumber.reads complete _ _⟩, fun _ _ g => g⟩

end Numbered

/-- The index of a lane is a byte, and the source reads it as the index of a label first. -/
theorem lane_is (c : Wasm.uN 8) : uN.mk? 8 (BitVec.setWidth 32 c).toNat = some c :=
  uN.mk?_eq_some.mpr (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)])

/-! ## The two instructions with 16 bytes behind the number, and the one with a byte that is 0 -/

/-- One certain byte. -/
def exactly (b : Byte) (why : Malformed) : Reading Unit := Bbyte.check (fun b' => if b' = b then some () else none) why

theorem exactly_derives {b : Byte} {why : Malformed} {bs : List Byte} {u : Unit} : (exactly b why).derives bs u ↔ bs = [b] := by
  constructor
  · rintro ⟨b', ⟨g⟩, e⟩
    dsimp only at e
    split at e
    · next h => rw [h]
    · cases e
  · rintro rfl; exact ⟨b, .mk, ite_eq_left rfl⟩

/-- `atomic.fence` -/
def fence : Numbered 0xFE :=
  ⟨3, (exactly 0x00 .fenceByte).map fun _ => .ATOMIC_FENCE, by
    rintro bs _ _ g_0 ⟨_, g, rfl⟩
    obtain rfl := exactly_derives.mp g
    exact .ATOMIC_FENCE g_0⟩

theorem fence_complete {bs : List Byte} {rows : List (Numbered 0xFE)} (found : rows.find? (·.number == 3) = some fence)
    (g_0 : Spec.Bu32 bs (BitVec.ofNat 32 3)) :
    ∃ (k : U32) (b_1 b_2 : List Byte) (row : Numbered 0xFE), bs ++ [0x00] = b_1 ++ b_2 ∧ Spec.Bu32 b_1 k ∧
      rows.find? (·.number == k.toNat) = some row ∧ row.rest.derives b_2 .ATOMIC_FENCE :=
  Numbered.Complete.intro rfl g_0 found ⟨(), exactly_derives.mpr rfl, rfl⟩

/-- `n` values, one after the other. -/
def times {α : Type} (n : Nat) (r : Reading α) : Reading (List α) := ⟨Reader.times r.read n [], _, fun m => (r.reads m).times n⟩

theorem times_intro {α : Type} {n : Nat} {r : Reading α} {bss : List (List Byte)} {vs : List α} (many : vs.length = n) (each : Each r.derives bss vs) :
    (times n r).derives bss.flatten vs := ⟨bss, many, rfl, each⟩

/-- `v128.const`: the bytes of the number, the lowest first. -/
def vconst : Numbered 0xFD :=
  ⟨12, ((times 16 Bbyte).check (Spec.inv_ibytes_ 128) .unexpectedEnd).map (.VCONST .V128), by
    rintro _ _ _ g_0 ⟨_, ⟨_, ⟨_, many, rfl, same, each⟩, is⟩, rfl⟩
    exact .VCONST_V128 g_0 many same each is⟩

theorem vconst_complete {bs bs_1 : List Byte} {bs_2s : List (List Byte)} {i : iN 128} {rows : List (Numbered 0xFD)}
    (found : rows.find? (·.number == 12) = some vconst) (g_0 : Spec.Bu32 bs_1 (BitVec.ofNat 32 12)) (many : bs.length = 16)
    (same : bs.length = bs_2s.length) (each : ∀ b bs_2, (b, bs_2) ∈ List.zip bs bs_2s → Spec.Bbyte bs_2 b) (is : Spec.inv_ibytes_ 128 bs = some i) :
    ∃ (k : U32) (b_1 b_2 : List Byte) (row : Numbered 0xFD), bs_1 ++ bs_2s.flatten = b_1 ++ b_2 ∧ Spec.Bu32 b_1 k ∧
      rows.find? (·.number == k.toNat) = some row ∧ row.rest.derives b_2 (.VCONST .V128 i) :=
  Numbered.Complete.intro rfl g_0 found (Reading.map_intro (Reading.check_intro (times_intro many ⟨same, each⟩) is))

theorem mapM_lanes (cs : List (Wasm.uN 8)) : ((cs.map (BitVec.setWidth 32)).mapM fun l : U32 => uN.mk? 8 l.toNat) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.mapM_cons, ih, lane_is]; rfl

theorem lanes_with_themselves {cs : List (Wasm.uN 8)} {l : U32} {c : Wasm.uN 8} (h : (l, c) ∈ List.zip (cs.map (BitVec.setWidth 32)) cs) :
    uN.mk? 8 l.toNat = some c := by
  induction cs with
  | nil => cases h
  | cons d cs ih =>
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact lane_is c
    · exact ih h

/-- What the source gives for the indices is what stands in the bytes. -/
theorem lanes_are {ls : List LabelIdx} {cs us : List (Wasm.uN 8)} (same : ls.length = cs.length)
    (is : ∀ l c, (l, c) ∈ List.zip ls cs → uN.mk? 8 l.toNat = some c) (all : (ls.mapM fun l => uN.mk? 8 l.toNat) = some us) : us = cs := by
  induction ls generalizing cs us with
  | nil => cases cs with
    | nil => cases all; rfl
    | cons => cases same
  | cons l ls ih => cases cs with
    | nil => cases same
    | cons c cs =>
      rw [List.mapM_cons, is l c (by simp)] at all
      obtain ⟨us', rest, e⟩ : ∃ us', ls.mapM (fun l => uN.mk? 8 l.toNat) = some us' ∧ c :: us' = us := by
        cases e : ls.mapM fun l => uN.mk? 8 l.toNat with
        | none => rw [e] at all; cases all
        | some us' => rw [e] at all; cases all; exact ⟨us', rfl, rfl⟩
      cases e
      rw [ih (by simpa using same) (fun l c h => is l c (by simp [h])) rest]

/-- `i8x16.shuffle`: 16 indices of lanes. -/
def vshuffle : Numbered 0xFD :=
  ⟨13, (times 16 Blaneidx).check (fun cs =>
      if h : Instr.VSHUFFLE_ok (.mk (.X .I8 (.mk 16 (by decide)) (by decide +kernel)) (by decide)) cs then some (.VSHUFFLE _ cs h) else none) .unexpectedEnd, by
    rintro _ _ _ g_0 ⟨cs, ⟨bss, many, rfl, same, each⟩, is⟩
    dsimp only at is
    split at is
    · next h =>
      cases is
      refine .VSHUFFLE_X_I8_16 (ls := cs.map (BitVec.setWidth 32)) _ _ _ h g_0 (by simpa using many) (by simp) (by simpa using same) ?_ each (mapM_lanes cs)
      exact fun l c h => lanes_with_themselves h
    · cases is⟩

theorem vshuffle_complete {ls : List LabelIdx} {bs : List Byte} {cs us : List (Wasm.uN 8)} {bs_1s : List (List Byte)} {rows : List (Numbered 0xFD)}
    {h : Dim.mk_ok 16} {h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)} {h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)}
    {h_3 : Instr.VSHUFFLE_ok (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) us} (found : rows.find? (·.number == 13) = some vshuffle)
    (g_0 : Spec.Bu32 bs (BitVec.ofNat 32 13)) (many : ls.length = 16) (same : ls.length = cs.length) (as_many : ls.length = bs_1s.length)
    (is : ∀ l c, (l, c) ∈ List.zip ls cs → uN.mk? 8 l.toNat = some c) (each : ∀ c bs_1, (c, bs_1) ∈ List.zip cs bs_1s → Spec.Blaneidx bs_1 c)
    (all : (ls.mapM fun l_1 => uN.mk? 8 l_1.toNat) = some us) :
    ∃ (k : U32) (b_1 b_2 : List Byte) (row : Numbered 0xFD), bs ++ bs_1s.flatten = b_1 ++ b_2 ∧ Spec.Bu32 b_1 k ∧
      rows.find? (·.number == k.toNat) = some row ∧ row.rest.derives b_2 (.VSHUFFLE (.mk (.X .I8 (.mk 16 h) h_1) h_2) us h_3) := by
  obtain rfl := lanes_are same is all
  exact Numbered.Complete.intro rfl g_0 found (Reading.check_intro (times_intro (by omega) ⟨by omega, each⟩) (dite_eq_left h_3))

end Wasm.Binary
