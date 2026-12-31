import Wasm.Binary.Sections
import Wasm.Custom
import Wasm.Gen.TextInstructions

/-!
# Code metadata

A document beside the core specification (`document/metadata/code/`) "defines a generic mechanism for attaching arbitrary metadata to WebAssembly instructions", and one format of it, branch hints. Each
production is here with its line behind a bar, and a test holds these to the pages (spec 016 FR17).
-/

namespace Wasm

variable {α : Type}

/-! ## Items, functions and sections -/

/-- "An item is associated with a format, which defines the item's payload": a name, and a grammar that relates bytes to payloads. -/
structure MetadataFormat (α : Type) where
  name : String
  payload : List Byte → α → Prop

/-- "A Code Metadata item is a piece of information logically attached to an instruction": to the one at this offset of its function. -/
structure CodeMetadataItem (α : Type) where
  offset : U32
  data : α
deriving DecidableEq

/-- The items of one function. -/
structure CodeMetadataFunc (α : Type) where
  function : FuncIdx
  items : List (CodeMetadataItem α)
deriving DecidableEq

/-- "a custom section named *'metadata.code.T'*" for a format named *T*. -/
def MetadataFormat.sectionName (f : MetadataFormat α) : Name := ("metadata.code." ++ f.name).toList

/-- "All code metadata items of a format named *T* are grouped under a custom section" with that name: a module has one of them, or none. -/
def MetadataFormat.InOneSection (f : MetadataFormat α) (cs : List CustomSection) : Prop := (cs.filter fun c => c.name = f.sectionName).length ≤ 1

/-- "`Bcodemetadatafunc` entries must appear in order of increasing `x`, and duplicate id values are not allowed. `Bcodemetadata` entries must appear in order of increasing `off`, and duplicate offset values are not
allowed." The second sentence names the wrong production: the items are what has offsets (`wasm-words-beside-rules`). -/
def MetadataOrdered (fs : List (CodeMetadataFunc α)) : Prop :=
  (fs.Pairwise fun f g => f.function.toNat < g.function.toNat) ∧ ∀ f ∈ fs, f.items.Pairwise fun a b => a.offset.toNat < b.offset.toNat

/--
    | \production{code metadata item} & \Bcodemetadataitem(\B{T}) &::=&
    | \X{off}{:}\Bu32 ~~ \X{size}{:}\Bu32 & (\iff \X{size} = ||\B{T}||) \\ &&&
    | \X{data}{:}\B{T} \\
-/
inductive Spec.Bcodemetadataitem (f : MetadataFormat α) : List Byte → CodeMetadataItem α → Prop where
  | mk {bs bs_1 bs_2 : List Byte} {off size : U32} {data : α} : Spec.Bu32 bs off → Spec.Bu32 bs_1 size → f.payload bs_2 data → size.toNat = bs_2.length →
      Spec.Bcodemetadataitem f (bs ++ bs_1 ++ bs_2) ⟨off, data⟩

/--
    | \production{code metadata function} & \Bcodemetadatafunc(\B{T}) &::=&
    | x{:}\Bfuncidx~\Blist(\Bcodemetadataitem(\B{T})) \\
-/
inductive Spec.Bcodemetadatafunc (f : MetadataFormat α) : List Byte → CodeMetadataFunc α → Prop where
  | mk {bs bs_1 : List Byte} {x : FuncIdx} {items : List (CodeMetadataItem α)} : Spec.Bfuncidx bs x → Spec.Blist (Spec.Bcodemetadataitem f) bs_1 items → Spec.Bcodemetadatafunc f (bs ++ bs_1) ⟨x, items⟩

/--
    | \production{code metadata} & \Bcodemetadata(\B{T}) &::=&
    | n{:}\Bname & (\iff n = \text{metadata.code.T}) \\ &&&
    | \Blist(\Bcodemetadatafunc(\B{T})) \\
-/
inductive Spec.Bcodemetadata (f : MetadataFormat α) : List Byte → List (CodeMetadataFunc α) → Prop where
  | mk {bs bs_1 : List Byte} {fs : List (CodeMetadataFunc α)} : Spec.Bname bs f.sectionName → Spec.Blist (Spec.Bcodemetadatafunc f) bs_1 fs → MetadataOrdered fs → Spec.Bcodemetadata f (bs ++ bs_1) fs

/--
    | \production{code metadata section} & \Bcodemetadatasec(\B{T}) &::=&
    | \Bsection_0(\Bcodemetadata(\B{T})) \\
-/
def Spec.Bcodemetadatasec (f : MetadataFormat α) : List Byte → List (CodeMetadataFunc α) → Prop := Spec.Bsection_ (Spec.Bcodemetadata f) 0

/-- spec 016 FR17: a section of metadata is a custom one, which gives a module nothing: "Such metadata does not contribute to, or otherwise affect, the WebAssembly semantics, and may be ignored by an implementation." -/
theorem metadata_is_custom {f : MetadataFormat α} {bs : List Byte} {fs : List (CodeMetadataFunc α)} (h : Spec.Bcodemetadatasec f bs fs) : Spec.Bcustomsec bs := by
  rw [Binary.customsec_iff]
  cases h with
  | mk => exact .inl rfl
  | @X _ len c b bs_1 bs_2 is g g_1 g_2 long =>
    cases g
    have zero : c = 0x00 := UInt8.toNat_inj.mp (Byte.mk?_eq_some.mp is)
    cases g_2 with
    | mk n _ _ => exact .inr ⟨_, by rw [zero, List.append_assoc]; rfl, len, _, _, _, _, rfl, g_1, n, long⟩

/-! ## The instruction at an offset -/

/-- The bytes of some instructions, a part for each. -/
def Encodes (bss : List (List Byte)) (is : List Instr) : Prop := is.length = bss.length ∧ ∀ i bs, (i, bs) ∈ List.zip is bss → Spec.Binstr bs i

/-- One of them, `j` with the bytes `cs`, stands at the place `k` of the bytes of all. -/
def StandsAt (bss : List (List Byte)) (is : List Instr) (k : Nat) (cs : List Byte) (j : Instr) : Prop :=
  Encodes bss is ∧ ∃ n, bss[n]? = some cs ∧ is[n]? = some j ∧ k = (bss.take n).flatten.length

/-- What stands right in a block, with its place among the block's bytes: `InBlock bs i k cs j` says that `j` begins at the place `k` of `i`. -/
inductive InBlock : List Byte → Instr → Nat → List Byte → Instr → Prop where
  | block {bt : BlockType} {is : List Instr} {bs cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → StandsAt bss is k cs j →
      InBlock ([0x02] ++ bs ++ bss.flatten ++ [0x0B]) (.BLOCK bt is) (1 + bs.length + k) cs j
  | loop {bt : BlockType} {is : List Instr} {bs cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → StandsAt bss is k cs j →
      InBlock ([0x03] ++ bs ++ bss.flatten ++ [0x0B]) (.LOOP bt is) (1 + bs.length + k) cs j
  /-- In the first branch of an `if`, behind which `bs_1` has what is left: its end, or an `else` with another branch. -/
  | then_ {bt : BlockType} {is js : List Instr} {bs bs_1 cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → StandsAt bss is k cs j →
      InBlock ([0x04] ++ bs ++ bss.flatten ++ bs_1) (.IF_ELSE bt is js) (1 + bs.length + k) cs j
  | else_ {bt : BlockType} {is js : List Instr} {bs cs : List Byte} {bss bss_1 : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → Encodes bss is → StandsAt bss_1 js k cs j →
      InBlock ([0x04] ++ bs ++ bss.flatten ++ [0x05] ++ bss_1.flatten ++ [0x0B]) (.IF_ELSE bt is js) (1 + bs.length + bss.flatten.length + 1 + k) cs j
  | try_table {bt : BlockType} {catches : List Catch} {is : List Instr} {bs bs_1 cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → Spec.Blist Spec.Bcatch bs_1 catches →
      StandsAt bss is k cs j → InBlock ([0x1F] ++ bs ++ bs_1 ++ bss.flatten ++ [0x0B]) (.TRY_TABLE bt catches is) (1 + bs.length + bs_1.length + k) cs j
  /-- In the first instructions of a legacy `try`, behind which `bs_1` has what is left: its clauses. -/
  | try_ {bt : BlockType} {is : List Instr} {clauses : List Clause} {bs bs_1 cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → StandsAt bss is k cs j →
      InBlock ([0x06] ++ bs ++ bss.flatten ++ bs_1) (.TRY bt is clauses) (1 + bs.length + k) cs j
  | delegate {bt : BlockType} {is : List Instr} {l : LabelIdx} {bs bs_1 cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Bblocktype bs bt → StandsAt bss is k cs j →
      InBlock ([0x06] ++ bs ++ bss.flatten ++ bs_1) (.TRY_DELEGATE bt is l) (1 + bs.length + k) cs j
  /-- In one of the clauses: what stands in front of it would be a `try` with the clauses before, if it ended there. -/
  | catch_ {bt : BlockType} {is js : List Instr} {before after : List Clause} {x : TagIdx} {bs bs_1 bs_2 cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} :
      Spec.Binstr (bs ++ [0x0B]) (.TRY bt is before) → Spec.Btagidx bs_1 x → StandsAt bss js k cs j →
      InBlock (bs ++ [0x07] ++ bs_1 ++ bss.flatten ++ bs_2) (.TRY bt is (before ++ .CATCH x js :: after)) (bs.length + 1 + bs_1.length + k) cs j
  | catch_all {bt : BlockType} {is js : List Instr} {before : List Clause} {bs cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} :
      Spec.Binstr (bs ++ [0x0B]) (.TRY bt is before) → StandsAt bss js k cs j →
      InBlock (bs ++ [0x19] ++ bss.flatten ++ [0x0B]) (.TRY bt is (before ++ [.CATCH_ALL js])) (bs.length + 1 + k) cs j

/-- The instructions of an expression, however deep in its blocks, each with its place among the bytes of all. -/
inductive InstrAt (bss : List (List Byte)) (is : List Instr) : Nat → List Byte → Instr → Prop where
  | outer {k : Nat} {cs : List Byte} {j : Instr} : StandsAt bss is k cs j → InstrAt bss is k cs j
  | inner {k k' : Nat} {cs cs' : List Byte} {j j' : Instr} : InstrAt bss is k cs j → InBlock cs j k' cs' j' → InstrAt bss is (k + k') cs' j'

/-- "`off` is the byte offset of the attached instruction, relative to the beginning of the `Bfunc` declaration", which begins with the locals. -/
inductive CodeAt : List Byte → Code → Nat → Instr → Prop where
  | mk {locss : List (List Local)} {is : List Instr} {bs cs : List Byte} {bss : List (List Byte)} {k : Nat} {j : Instr} : Spec.Blist Spec.Blocals bs locss → InstrAt bss is k cs j →
      CodeAt (bs ++ (bss.flatten ++ [0x0B])) (Spec.concat_ locss, is) (bs.length + k) j

/-! ## Branch hints -/

/-- "Its payload indicates whether the branch is likely or unlikely to be taken." -/
inductive BranchHint where
  | unlikely
  | likely
deriving DecidableEq, Repr

/--
    | \production{unlikely} & \Bunlikely &::=&
    | \hex{00} \\
-/
inductive Spec.Bunlikely : List Byte → BranchHint → Prop where
  | mk : Spec.Bunlikely [0x00] .unlikely

/--
    | \production{likely} & \Blikely &::=&
    | \hex{01} \\
-/
inductive Spec.Blikely : List Byte → BranchHint → Prop where
  | mk : Spec.Blikely [0x01] .likely

/--
    | \production{branch hint} & \Bbranchhint &::=&
    | \Bunlikely \\ &&|&
    | \Blikely \\
-/
inductive Spec.Bbranchhint : List Byte → BranchHint → Prop where
  | unlikely {bs : List Byte} {h : BranchHint} : Spec.Bunlikely bs h → Spec.Bbranchhint bs h
  | likely {bs : List Byte} {h : BranchHint} : Spec.Blikely bs h → Spec.Bbranchhint bs h

/-- "A Branch Hint is a code metadata item with format *branch_hint*." -/
def branchHints : MetadataFormat BranchHint := ⟨"branch_hint", Spec.Bbranchhint⟩

/-- "All branch hints for a module are contained in a single code metadata section with name *'metadata.code.branch_hint'*."

    | \production{branch hint section} & \Bbranchhintsec &::=&
    | \Bcodemetadatasec(\Bbranchhint) \\
-/
def Spec.Bbranchhintsec : List Byte → List (CodeMetadataFunc BranchHint) → Prop := Spec.Bcodemetadatasec branchHints

/-- "It can only be attached to `br_if` and `if` instructions." -/
def BranchHint.MayStandAt : Instr → Prop
  | .BR_IF _ | .IF_ELSE _ _ _ => True
  | _ => False

/-- Whether the hints fit to the functions of a module, of which the first `imported` have no code here: each is at the offset of an instruction that can have one. -/
def BranchHintsOk (imported : Nat) (codes : List (List Byte × Code)) (fs : List (CodeMetadataFunc BranchHint)) : Prop :=
  ∀ f ∈ fs, imported ≤ f.function.toNat ∧ ∃ bs c, codes[f.function.toNat - imported]? = some (bs, c) ∧ ∀ i ∈ f.items, ∃ j, CodeAt bs c i.offset.toNat j ∧ BranchHint.MayStandAt j

/-- The hint for the branch at an offset of a function. "A value of `Blikely` means that the branch is likely to be taken, while a value of `Bunlikely` means the opposite. A branch with no hints is considered equally likely to be
taken or not." -/
def hintAt (fs : List (CodeMetadataFunc BranchHint)) (x : FuncIdx) (offset : U32) : Option BranchHint := do
  (← (← fs.find? (·.function = x)).items.find? (·.offset = offset)).data

/-! ## In the text format -/

/-- "Where `T` is the format name of the item, and `data` is a byte string containing the same payload as in the binary format": the formula has the payload itself there, and the words a string with its bytes.

    | \production{code metadata annotation} & \Tcodemetadataannot(\B{T}) &::=&
    | \text{(@metadata.code.T}~\X{data}{:}\B{T}~\text{)} \\
-/
inductive Spec.Tcodemetadataannot (f : MetadataFormat α) : List String → α → Prop where
  | mk {t : String} {bs : List Byte} {data : α} : Lexeme Spec.Tstring [t] bs → f.payload bs data → Spec.Tcodemetadataannot f ["(@metadata.code." ++ f.name, t, ")"] data

/-- Whether a token begins an instruction. -/
def BeginsInstr (t : String) : Prop := t ∈ ["block", "loop", "if", "try_table", "try"] ∨ ∃ (I : IdCtxt) (ts : List String) (i : Instr), Spec.Tplaininstr_ I (t :: ts) i

/-- "Code Metadata items appear in the text format as custom annotations, and are considered attached to the first instruction that follows them": among the tokens behind an annotation, the one at `n` begins its instruction. The first
one is that of the text, so in front of `(if (local.get 0) (then))` it is the `if`, as the core suite has it. -/
def AttachedAt (after : List String) (n : Nat) : Prop := (∃ t, after[n]? = some t ∧ BeginsInstr t) ∧ ∀ m t, m < n → after[m]? = some t → ¬BeginsInstr t

end Wasm
