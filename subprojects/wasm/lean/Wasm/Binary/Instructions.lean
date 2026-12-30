import Wasm.Gen.Opcodes

/-!
# Decoding instructions

All instructions but blocks are read by their rows (`Wasm.Gen.Opcodes`). A block has instructions in it, so its reader calls that of instructions again,
with fewer bytes: how many are left is what the recursion goes by. The instructions of a block are read in a loop, and only a block in a
block takes a frame of the stack (spec 016 FR2).
-/

namespace Wasm.Binary

variable {α β : Type}

/-! ## Values up to a byte that says what follows them -/

/-- Values up to one of the bytes `stop`, and then what that byte says. -/
@[inline] def manyThen (r : Reader α) (stop : Byte → Bool) (f : List α → Byte → Reader β) : Reader β := fun a i =>
  match many r stop (a.size - i) [] a i with
  | .ok vs j => Reader.first (f vs) a j
  | .fail why place => .fail why place

theorem reads_manyThen {n : Nat} {r : Reader α} {G : List Byte → α → Prop} {stop : Byte → Bool} {f : List α → Byte → Reader β}
    {H : List α → Byte → List Byte → β → Prop} (hr : Reads n r G) (goes_on : Begins G fun b => !stop b)
    (hf : ∀ vs b, stop b = true → Reads n (f vs b) (H vs b)) :
    Reads n (manyThen r stop f) fun bs w => ∃ vs bss b rest, bs = bss.flatten ++ b :: rest ∧ stop b = true ∧ Each G bss vs ∧ H vs b rest w := by
  intro a i hi low w j
  unfold manyThen
  constructor
  · intro h
    split at h
    · next vs m e =>
      obtain ⟨vs, bss, rfl, s, each, inside, stops⟩ := (many_ok hr goes_on _ [] a i m hi low (by omega) _).mp e
      unfold Reader.first at h
      rw [dite_eq_left inside] at h
      obtain ⟨rest, s', g⟩ := (hf _ _ stops a (m + 1) (by omega) (by have := s.le; omega) _ _).mp h
      exact ⟨_, Span.append.mpr ⟨m, s, Span.cons.mpr ⟨inside, rfl, s'⟩⟩, _, bss, _, rest, rfl, stops, each, g⟩
    · cases h
  · rintro ⟨_, all, vs, bss, b, rest, rfl, stops, each, g⟩
    obtain ⟨m, s, behind⟩ := Span.append.mp all
    obtain ⟨inside, rfl, s'⟩ := Span.cons.mp behind
    rw [(many_ok hr goes_on _ [] a i m hi low (by omega) vs).mpr ⟨vs, bss, by simp, s, each, inside, stops⟩]
    simp only [Reader.first]
    rw [dite_eq_left inside]
    exact (hf _ _ stops a (m + 1) (by omega) (by have := s.le; omega) _ _).mpr ⟨rest, s', g⟩

/-! ## Instructions -/

/-- The byte that ends instructions, and the one that ends the first ones of an `if`. -/
def isEnd (b : Byte) : Bool := b == 0x0B
def isElseOrEnd (b : Byte) : Bool := b == 0x05 || b == 0x0B

/-- No instruction begins with one of them. -/
theorem instr_begins : Begins Spec.Binstr fun b => !isElseOrEnd b := by
  intro bs v g
  cases g <;> exact ⟨_, _, rfl, rfl⟩

theorem instr_begins_no_end : Begins Spec.Binstr fun b => !isEnd b := fun bs v g => by
  obtain ⟨b, rest, e, h⟩ := instr_begins bs v g
  exact ⟨b, rest, e, by simp_all [isElseOrEnd, isEnd]⟩

/-- Instructions and the byte that ends them. -/
def body (r : Reader Instr) : Reader (List Instr) := manyThen r isEnd fun ins _ => .pure ins

/-- The bytes of a body. -/
def Body (bs : List Byte) (ins : List Instr) : Prop := ∃ bss, bs = bss.flatten ++ [0x0B] ∧ Each Spec.Binstr bss ins

theorem reads_body {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) : Reads n (body r) Body :=
  (reads_manyThen hr instr_begins_no_end fun _ _ _ => .pure _).congr fun bs ins => by
    constructor
    · rintro ⟨vs, bss, b, rest, rfl, stops, each, rfl, rfl⟩
      obtain rfl : b = 0x0B := by simpa [isEnd] using stops
      exact ⟨bss, rfl, each⟩
    · rintro ⟨bss, rfl, each⟩
      exact ⟨ins, bss, 0x0B, [], rfl, rfl, each, rfl, rfl⟩

/-- The two sides of an `if`, of which the second one can be missing. -/
def branches (r : Reader Instr) : Reader (List Instr × List Instr) :=
  manyThen r isElseOrEnd fun ins b => if b == 0x05 then .map (fun others => (ins, others)) (body r) else .pure (ins, [])

theorem reads_branches {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) :
    Reads n (branches r) fun bs p =>
      (∃ bss, bs = bss.flatten ++ [0x0B] ∧ Each Spec.Binstr bss p.1 ∧ p.2 = []) ∨
        ∃ bss rest, bs = bss.flatten ++ 0x05 :: rest ∧ Each Spec.Binstr bss p.1 ∧ Body rest p.2 := by
  refine (reads_manyThen (H := fun ins b rest p => if b == 0x05 then ∃ others, Body rest others ∧ p = (ins, others) else rest = [] ∧ p = (ins, [])) hr
    instr_begins fun ins b _ => ?_).congr fun bs p => ?_
  · by_cases h : (b == 0x05) = true
    · simp only [h, ite_true]; exact (reads_body hr).map _
    · simp only [h, Bool.false_eq_true, ite_false]; exact .pure _
  · obtain ⟨ins, others⟩ := p
    constructor
    · rintro ⟨vs, bss, b, rest, rfl, stops, each, g⟩
      by_cases h : (b == 0x05) = true
      · obtain rfl : b = 0x05 := by simpa using h
        obtain ⟨others, g, e⟩ := (by simpa only [ite_true, beq_self_eq_true] using g : ∃ others', Body rest others' ∧ (ins, others) = (vs, others'))
        cases e
        exact .inr ⟨bss, rest, rfl, each, g⟩
      · obtain rfl : b = 0x0B := by simp_all [isElseOrEnd]
        obtain ⟨rfl, e⟩ := (show rest = [] ∧ (ins, others) = (vs, []) from g)
        cases e
        exact .inl ⟨bss, rfl, each, rfl⟩
    · rintro (⟨bss, rfl, each, rfl⟩ | ⟨bss, rest, rfl, each, g⟩)
      · exact ⟨ins, bss, 0x0B, [], rfl, rfl, each, rfl, rfl⟩
      · exact ⟨ins, bss, 0x05, rest, rfl, rfl, each, others, g, rfl⟩

/-- What stands behind the first byte of a block, where `r` reads the instructions in it. -/
def block (r : Reader Instr) (b : Byte) : Reader Instr :=
  if b == 0x02 then .map2 .BLOCK Bblocktype.read (body r)
  else if b == 0x03 then .map2 .LOOP Bblocktype.read (body r)
  else if b == 0x04 then .map2 (fun bt p => .IF_ELSE bt p.1 p.2) Bblocktype.read (branches r)
  else .map3 .TRY_TABLE Bblocktype.read (Blist Bcatch).read (body r)

/-- What is wrong with a byte that begins no instruction. -/
def noOpcode (b : Byte) : Malformed := if isElseOrEnd b then .endExpected else .illegalOpcode b none

/-- What stands behind the first byte of another instruction. -/
def operands (b : Byte) : Reader Instr :=
  match opcodes.find? (·.first == b) with
  | some row => row.rest.read
  | none => fun _ i => .fail (noOpcode b) (i - 1)

/-- An instruction, where at most `n` bytes are left. -/
def instr : (n : Nat) → Reader Instr
  | 0 => .refuse .unexpectedEnd
  | n + 1 => .first fun b => if isBlock b then block (instr n) b else operands b

theorem reads_block {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) {b : Byte} (h : isBlock b = true) :
    Reads n (block r b) fun bs v => Spec.Binstr (b :: bs) v := by
  have : b = 0x02 ∨ b = 0x03 ∨ b = 0x04 ∨ b = 0x1F := by simpa [isBlock, or_assoc] using h
  rcases this with rfl | rfl | rfl | rfl
  · refine ((Bblocktype.reads n).map2 (reads_body hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, ins, bs_1, _, rfl, g, ⟨bss, rfl, same, each⟩, rfl⟩
      simpa using Spec.Binstr.BLOCK g same each
    · cases g with
      | BLOCK g same each => exact ⟨_, _, _, _, by simp, g, ⟨_, rfl, same, each⟩, rfl⟩
  · refine ((Bblocktype.reads n).map2 (reads_body hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, ins, bs_1, _, rfl, g, ⟨bss, rfl, same, each⟩, rfl⟩
      simpa using Spec.Binstr.LOOP g same each
    · cases g with
      | LOOP g same each => exact ⟨_, _, _, _, by simp, g, ⟨_, rfl, same, each⟩, rfl⟩
  · refine ((Bblocktype.reads n).map2 (reads_branches hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, ⟨ins, others⟩, bs_1, _, rfl, g, ⟨bss, rfl, ⟨same, each⟩, rfl⟩ | ⟨bss, _, rfl, ⟨same, each⟩, ⟨bss_2, rfl, same_2, each_2⟩⟩, rfl⟩
      · simpa using Spec.Binstr.IF_ELSE g same each
      · simpa using Spec.Binstr.IF_ELSE_2 g same each same_2 each_2
    · cases g with
      | IF_ELSE g same each => exact ⟨_, (_, []), _, _, by simp, g, .inl ⟨_, rfl, ⟨same, each⟩, rfl⟩, rfl⟩
      | IF_ELSE_2 g same each same_2 each_2 => exact ⟨_, (_, _), _, _, by simp, g, .inr ⟨_, _, rfl, ⟨same, each⟩, _, rfl, same_2, each_2⟩, rfl⟩
  · refine ((Bblocktype.reads n).map3 ((Blist Bcatch).reads n) (reads_body hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, cs, ins, bs_1, bs_2, _, rfl, g_1, g_2, ⟨bss, rfl, same, each⟩, rfl⟩
      simpa using Spec.Binstr.TRY_TABLE g_1 g_2 same each
    · cases g with
      | TRY_TABLE g_1 g_2 same each => exact ⟨_, _, _, _, _, _, by simp, g_1, g_2, ⟨_, rfl, same, each⟩, rfl⟩

theorem reads_operands (n : Nat) {b : Byte} (h : isBlock b = false) : Reads n (operands b) fun bs v => Spec.Binstr (b :: bs) v := by
  unfold operands
  split
  · next row found =>
    have e : row.first = b := by simpa using List.find?_some found
    refine (row.rest.reads n).congr fun bs v => ⟨fun g => e ▸ row.sound bs v g, fun g => ?_⟩
    obtain ⟨row', found', g⟩ := complete_opcodes g h
    cases found.symm.trans found'
    exact g
  · next none_ =>
    intro a i _ _ v j
    refine ⟨nofun, ?_⟩
    rintro ⟨bs, _, g⟩
    obtain ⟨row, found, _⟩ := complete_opcodes g h
    cases none_.symm.trans found

/-- spec 016 FR2: the reader of instructions accepts exactly what the grammar derives. -/
theorem reads_instr : ∀ n, Reads n (instr n) Spec.Binstr
  | 0 => by
    intro a i hi low v j
    refine ⟨nofun, ?_⟩
    rintro ⟨bs, s, g⟩
    obtain ⟨b, rest, rfl, _⟩ := instr_begins bs v g
    obtain ⟨inside, _⟩ := Span.cons.mp s
    omega
  | n + 1 => by
    refine (Reads.first (G := fun b bs v => Spec.Binstr (b :: bs) v) fun b => ?_).congr fun bs v => ⟨?_, fun g => ?_⟩
    · by_cases h : isBlock b = true
      · rw [ite_eq_left h]; exact reads_block (reads_instr n) h
      · rw [ite_eq_right h]; exact reads_operands n (by simpa using h)
    · rintro ⟨b, rest, rfl, g⟩; exact g
    · obtain ⟨b, rest, rfl, _⟩ := instr_begins bs v g
      exact ⟨b, rest, rfl, g⟩

/-- An expression: as many bytes as are left are enough for its blocks. -/
def expr : Reader Expr := fun a i => body (instr (a.size - i)) a i

/-- `Bexpr` -/
def Bexpr : Reading Expr :=
  ⟨expr, Spec.Bexpr, fun _ a i hi _ v j => (reads_body (reads_instr (a.size - i)) a i hi (by omega) v j).trans
    ⟨by rintro ⟨_, s, bss, rfl, same, each⟩; exact ⟨_, s, .mk same each⟩, by rintro ⟨_, s, ⟨same, each⟩⟩; exact ⟨_, s, _, rfl, same, each⟩⟩⟩

end Wasm.Binary
