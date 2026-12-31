import Wasm.Binary.Sections
import Wasm.Binary.DataIndices
import Wasm.Features

/-!
# Decoding a module

What the sections say together, and the reader of a module, with the theorem that it accepts exactly what `Bmodule` derives (spec 016 FR2).
-/

namespace Wasm.Binary

/-! ## What the sections say together -/

/-- The functions of a module: their types are in one section and their code in another. -/
def functionsOf (xs : List TypeIdx) (cs : List Code) : List Func := List.zipWith (fun x c => .FUNC x c.1 c.2) xs cs

theorem functionsOf_iff {es : List Expr} {lss : List (List Local)} {xs : List TypeIdx} {fs : List Func} (same : es.length = lss.length) :
    (es.length = fs.length ∧ es.length = xs.length ∧ ∀ e f ls x, (e, f, ls, x) ∈ List.zip es (List.zip fs (List.zip lss xs)) → f = Func.FUNC x ls e) ↔
      xs.length = es.length ∧ fs = functionsOf xs ((List.zip es lss).map fun (e, ls) => (ls, e)) := by
  induction es generalizing lss xs fs with
  | nil =>
    cases lss with
    | cons => cases same
    | nil =>
      constructor
      · rintro ⟨h_1, h_2, _⟩
        rw [List.length_eq_zero_iff.mp h_1.symm, List.length_eq_zero_iff.mp h_2.symm]; exact ⟨rfl, rfl⟩
      · rintro ⟨h, rfl⟩
        rw [List.length_eq_zero_iff.mp h]; exact ⟨rfl, rfl, nofun⟩
  | cons e es ih =>
    cases lss with
    | nil => cases same
    | cons ls lss =>
      have same : es.length = lss.length := by simpa using same
      constructor
      · rintro ⟨h_1, h_2, each⟩
        cases fs with
        | nil => cases h_1
        | cons f fs => cases xs with
          | nil => cases h_2
          | cons x xs =>
            obtain ⟨h, others⟩ := (ih (xs := xs) (fs := fs) same).mp ⟨by simpa using h_1, by simpa using h_2, fun e f ls x h => each e f ls x (by simp [h])⟩
            refine ⟨by simpa using h, ?_⟩
            rw [each e f ls x (by simp), others]; rfl
      · rintro ⟨h, rfl⟩
        cases xs with
        | nil => cases h
        | cons x xs =>
          obtain ⟨h_1, h_2, each⟩ := (ih (xs := xs) same).mpr ⟨by simpa using h, rfl⟩
          refine ⟨congrArg (· + 1) h_1, congrArg (· + 1) h_2, fun e' f' ls' x' h => ?_⟩
          rcases List.mem_cons.mp (show _ ∈ _ :: _ from h) with h | h
          · cases h; rfl
          · exact each _ _ _ _ h

/-- The module of some sections, if they fit together. -/
def Contents.module (c : Contents) : Except Malformed Module :=
  if c.typeidxs.length ≠ c.codes.length then .error .functionAndCode
  else if ∃ n ∈ c.count?, n.toNat ≠ c.datas.length then .error .dataCountAndData
  else if c.count? = none ∧ (c.codes.any fun w => anyUsesData w.2) = true then .error .dataCountRequired
  else .ok (.MODULE c.types c.imports c.tags c.globals c.mems c.tables (functionsOf c.typeidxs (c.codes.map Written.code)) c.datas c.elems c.start? c.exports)

theorem Contents.module_iff {c : Contents} {m : Module} :
    c.module = .ok m ↔ c.typeidxs.length = c.codes.length ∧ (∀ n ∈ c.count?, n.toNat = c.datas.length) ∧
      (c.count? ≠ none ∨ (c.codes.any fun w => anyUsesData w.2) = false) ∧
      m = .MODULE c.types c.imports c.tags c.globals c.mems c.tables (functionsOf c.typeidxs (c.codes.map Written.code)) c.datas c.elems c.start? c.exports := by
  unfold Contents.module
  constructor
  · intro h
    split at h
    · cases h
    · next h_1 =>
      split at h
      · cases h
      · next h_2 =>
        split at h
        · cases h
        · next h_3 =>
          refine ⟨by simpa using h_1, fun n hn => Classical.byContradiction fun no => h_2 ⟨n, hn, no⟩, ?_, (Except.ok.inj h).symm⟩
          rcases Classical.em (c.count? = none) with e | e
          · exact .inr (by simpa using fun yes => h_3 ⟨e, yes⟩)
          · exact .inl e
  · rintro ⟨h_1, h_2, h_3, rfl⟩
    rw [ite_eq_right (by simpa using h_1), ite_eq_right (by rintro ⟨n, hn, no⟩; exact no (h_2 n hn)), ite_eq_right (by
      rintro ⟨e, yes⟩
      rcases h_3 with h | h
      · exact h e
      · rw [h] at yes; cases yes)]

theorem of_zip {α β : Type} {P : α → Prop} {vs : List α} {ws : List β} (same : vs.length = ws.length) (h : ∀ v w, (v, w) ∈ List.zip vs ws → P v) :
    ∀ v ∈ vs, P v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h _ (ws[i]'(by omega)) (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩)

theorem codes_are_static {N : Nat} {bs : List Byte} {cs : List Code} (h : Spec.Bsection_ (Spec.Blist Spec.Bcode) N bs cs) : ∀ c ∈ cs, allAreStatic c.2 = true := by
  cases h with
  | mk => nofun
  | X _ _ _ g _ =>
    obtain ⟨_, _, same, each⟩ := g
    refine of_zip same fun c bs h => ?_
    obtain ⟨_, ⟨_, g, _⟩, _⟩ := each c bs h
    exact expr_is_static g

/-- The section of codes, with their locals in groups. -/
theorem section_codes {bs : List Byte} {cs : List Code} :
    Spec.Bsection_ (Spec.Blist Spec.Bcode) 10 bs cs ↔ ∃ ws, Spec.Bsection_ (Blist (sized written)).derives 10 bs ws ∧ cs = ws.map Written.code := by
  have all : ∀ bs cs, Spec.Blist Spec.Bcode bs cs ↔ ∃ ws, (Blist (sized written)).derives bs ws ∧ cs = ws.map Written.code := by
    intro bs cs
    have e : Spec.Bcode = fun bs c => ∃ w, (sized written).derives bs w ∧ c = Written.code w := funext fun _ => funext fun _ => propext code_is_written
    rw [e]; exact list_map
  constructor
  · intro h
    cases h with
    | mk => exact ⟨[], .mk, rfl⟩
    | X is g g_1 g_2 long =>
      obtain ⟨ws, g, rfl⟩ := (all _ _).mp g_2
      exact ⟨ws, .X is ‹_› g_1 g long, rfl⟩
  · rintro ⟨ws, h, rfl⟩
    cases h with
    | mk => exact .mk
    | X is g g_1 g_2 long => exact .X is g g_1 ((all _ _).mpr ⟨ws, g_2, rfl⟩) long

/-- A section with one value, or none. -/
theorem opt_start {N : Nat} {bs : List Byte} {vs : List Start} (h : Spec.Bsection_ Spec.Bstart N bs vs) : Spec.opt_ vs = some vs.head? := by
  cases h with
  | mk => rfl
  | X _ _ _ g _ => cases g; rfl
theorem opt_count {N : Nat} {bs : List Byte} {vs : List U32} (h : Spec.Bsection_ Spec.Bdatacnt N bs vs) : Spec.opt_ vs = some vs.head? := by
  cases h with
  | mk => rfl
  | X _ _ _ g _ => cases g; rfl

/-- The number of data segments is a number of 32 bits. -/
theorem count_iff {n? : Option Nat} {u? : Option U32} : (n?.mapM fun n => uN.mk? 32 n) = some u? ↔ n? = u?.map BitVec.toNat := by
  cases n? with
  | none =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases u? with
      | none => rfl
      | some => cases h
  | some n =>
    rw [Option.mapM_some]
    constructor
    · intro h
      cases e : uN.mk? 32 n with
      | none => rw [e] at h; cases h
      | some u => rw [e] at h; cases h; exact congrArg some (uN.mk?_eq_some.mp e).symm
    · intro h
      cases u? with
      | none => cases h
      | some u =>
        cases h
        rw [show uN.mk? 32 u.toNat = some u from uN.mk?_eq_some.mpr rfl]; rfl

/-- The functions of a module name a data segment where their code does. -/
theorem functions_use (xs : List TypeIdx) (ws : List Written) (same : xs.length = ws.length) :
    ((functionsOf xs (ws.map Written.code)).any fun f => anyUsesData f.expr) = ws.any fun w => anyUsesData w.2 := by
  induction ws generalizing xs with
  | nil => cases xs <;> rfl
  | cons w ws ih => cases xs with
    | nil => cases same
    | cons x xs =>
      have := ih xs (by simpa using same)
      simp only [functionsOf, List.map_cons, List.zipWith_cons_cons, List.any_cons] at this ⊢
      rw [this]; rfl

theorem functions_are_static {xs : List TypeIdx} {cs : List Code} (h : ∀ c ∈ cs, allAreStatic c.2 = true) : ∀ f ∈ functionsOf xs cs, allAreStatic f.expr = true := by
  induction cs generalizing xs with
  | nil => cases xs <;> nofun
  | cons c cs ih => cases xs with
    | nil => nofun
    | cons x xs =>
      intro f hf
      rcases List.mem_cons.mp (show f ∈ _ :: _ from hf) with rfl | hf
      · exact h c (by simp)
      · exact ih (fun c hc => h c (by simp [hc])) f hf

theorem zipped_back (cs : List Code) : ((List.zip (cs.map (·.2)) (cs.map (·.1))).map fun (e, ls) => (ls, e)) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-! ## The module -/

def magic : List Byte := [0x00, 0x61, 0x73, 0x6D]
def version : List Byte := [0x01, 0x00, 0x00, 0x00]

/-- What the sections of a module have, where the grammar derives it. -/
theorem sections_of_module {compact : Bool} {bs : List Byte} {m : Module} (g : Spec.Bmodule_ (Imports compact) bs m) :
    ∃ rest c, bs = magic ++ (version ++ rest) ∧ Sections (parts compact) rest c ∧ c.module = .ok m := by
  cases g with
  | @mk types imports tags globals mems tables funcs datas elems start? exports typeidxs n? es lss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u? _ _ _ _ _ _ ds
      first second c_1 g_1 c_2 g_2 c_3 g_3 c_4 g_4 c_5 g_5 c_6 g_6 c_7 g_7 c_8 g_8 c_9 g_9 c_10 g_10 c_11 is g_11 c_12 same g_12 c_13 g_13 c_14 count named needs many many' each =>
    cases first; cases second
    obtain ⟨g_1⟩ := g_1; obtain ⟨v_2, g_2, put_2⟩ := import_section.mp g_2; obtain ⟨g_3⟩ := g_3; obtain ⟨g_4⟩ := g_4; obtain ⟨g_5⟩ := g_5; obtain ⟨g_6⟩ := g_6
    obtain ⟨g_7⟩ := g_7; obtain ⟨g_8⟩ := g_8; obtain @⟨starts, _, _, g_9, start⟩ := g_9; obtain ⟨g_10⟩ := g_10; obtain @⟨counts, _, _, g_11, counted⟩ := g_11
    obtain ⟨g_12⟩ := g_12; obtain ⟨g_13⟩ := g_13
    have static := codes_are_static g_12
    obtain ⟨ws, g, codes⟩ := section_codes.mp g_12
    obtain ⟨long, rfl⟩ := (functionsOf_iff same).mp ⟨many, many', each⟩
    rw [codes] at named static
    obtain rfl := Option.some.inj ((opt_start g_9).symm.trans start)
    obtain rfl := Option.some.inj ((opt_count g_11).symm.trans counted)
    obtain rfl := count_iff.mp is
    have s := Sections.done.customs c_14
    have s := (s.part (p := ⟨11, Blist Bdata, fun v c => { c with datas := v }⟩) g_13).customs c_13
    have s := (s.part (p := ⟨10, Blist (sized written), fun v c => { c with codes := v }⟩) g).customs c_12
    have s := (s.part (p := ⟨12, Bdatacnt, fun v c => { c with count? := v.head? }⟩) g_11).customs c_11
    have s := (s.part (p := ⟨9, Blist Belem, fun v c => { c with elems := v }⟩) g_10).customs c_10
    have s := (s.part (p := ⟨8, Bstart, fun v c => { c with start? := v.head? }⟩) g_9).customs c_9
    have s := (s.part (p := ⟨7, Blist Bexport, fun v c => { c with exports := v }⟩) g_8).customs c_8
    have s := (s.part (p := ⟨6, Blist Bglobal, fun v c => { c with globals := v }⟩) g_7).customs c_7
    have s := (s.part (p := ⟨13, Blist Btag, fun v c => { c with tags := v }⟩) g_6).customs c_6
    have s := (s.part (p := ⟨5, Blist Bmem, fun v c => { c with mems := v }⟩) g_5).customs c_5
    have s := (s.part (p := ⟨4, Blist Btable, fun v c => { c with tables := v }⟩) g_4).customs c_4
    have s := (s.part (p := ⟨3, Blist Btypeidx, fun v c => { c with typeidxs := v }⟩) g_3).customs c_3
    have s := (s.part (p := importPart compact) g_2).customs c_2
    rw [put_2] at s
    have s := (s.part (p := ⟨1, Blist Btype, fun v c => { c with types := v }⟩) g_1).customs c_1
    refine ⟨_, _, ?_, s, ?_⟩
    · simp only [magic, version, List.append_assoc, List.append_nil]
    · have length : typeidxs.length = ws.length := by
        rw [long, ← List.length_map (as := ws) Written.code, ← codes, List.length_map, List.length_zip, ← same, Nat.min_self]
      obtain ⟨ds', there, uses⟩ := dataidx_funcs_iff _ (functions_are_static (xs := typeidxs) static)
      obtain rfl := Option.some.inj (there.symm.trans named)
      rw [functions_use _ _ length] at uses
      refine Contents.module_iff.mpr ⟨length, ?_, ?_, by rw [codes]⟩
      · intro n hn
        have hn : counts.head? = some n := hn
        exact count _ (by rw [hn]; rfl)
      · show counts.head? ≠ none ∨ (ws.any fun w => anyUsesData w.2) = false
        rcases needs with needs | needs
        · exact .inl fun e => needs (by rw [e]; rfl)
        · exact .inr (uses.mp needs)

/-- A module that the grammar derives, where the sections have one. -/
theorem module_of_sections {compact : Bool} {rest : List Byte} {c : Contents} {m : Module} (s : Sections (parts compact) rest c) (e : c.module = .ok m) :
    Spec.Bmodule_ (Imports compact) (magic ++ (version ++ rest)) m := by
  unfold parts at s
  obtain ⟨cs_1, bs_1, rest_1, types, m_1, c_1, e_1, g_1, s_1, h_1⟩ := s.cons_inv
  obtain ⟨cs_2, bs_2, rest_2, entries, m_2, c_2, e_2, g_2, s_2, h_2⟩ := s_1.cons_inv
  obtain ⟨imports, put_2⟩ : ∃ imports, ∀ c, (importPart compact).put entries c = { c with imports := imports } := by cases compact <;> exact ⟨_, fun _ => rfl⟩
  rw [put_2] at h_2
  obtain ⟨cs_3, bs_3, rest_3, typeidxs, m_3, c_3, e_3, g_3, s_3, h_3⟩ := s_2.cons_inv
  obtain ⟨cs_4, bs_4, rest_4, tables, m_4, c_4, e_4, g_4, s_4, h_4⟩ := s_3.cons_inv
  obtain ⟨cs_5, bs_5, rest_5, mems, m_5, c_5, e_5, g_5, s_5, h_5⟩ := s_4.cons_inv
  obtain ⟨cs_6, bs_6, rest_6, tags, m_6, c_6, e_6, g_6, s_6, h_6⟩ := s_5.cons_inv
  obtain ⟨cs_7, bs_7, rest_7, globals, m_7, c_7, e_7, g_7, s_7, h_7⟩ := s_6.cons_inv
  obtain ⟨cs_8, bs_8, rest_8, exports, m_8, c_8, e_8, g_8, s_8, h_8⟩ := s_7.cons_inv
  obtain ⟨cs_9, bs_9, rest_9, starts, m_9, c_9, e_9, g_9, s_9, h_9⟩ := s_8.cons_inv
  obtain ⟨cs_10, bs_10, rest_10, elems, m_10, c_10, e_10, g_10, s_10, h_10⟩ := s_9.cons_inv
  obtain ⟨cs_11, bs_11, rest_11, counts, m_11, c_11, e_11, g_11, s_11, h_11⟩ := s_10.cons_inv
  obtain ⟨cs_12, bs_12, rest_12, ws, m_12, c_12, e_12, g_12, s_12, h_12⟩ := s_11.cons_inv
  obtain ⟨cs_13, bs_13, rest_13, datas, m_13, c_13, e_13, g_13, s_13, h_13⟩ := s_12.cons_inv
  obtain ⟨cs_14, c_14, e_14, h_14⟩ := s_13.nil_inv
  subst e_1 h_1 e_2 h_2 e_3 h_3 e_4 h_4 e_5 h_5 e_6 h_6 e_7 h_7 e_8 h_8 e_9 h_9 e_10 h_10 e_11 h_11 e_12 h_12 e_13 h_13 e_14 h_14
  obtain ⟨length, count, needs, rfl⟩ := Contents.module_iff.mp e
  replace length : typeidxs.length = ws.length := length
  replace count : ∀ n ∈ counts.head?, n.toNat = datas.length := count
  replace needs : counts.head? ≠ none ∨ (ws.any fun w => anyUsesData w.2) = false := needs
  have g : Spec.Bsection_ (Spec.Blist Spec.Bcode) 10 bs_12 (ws.map Written.code) := section_codes.mpr ⟨ws, g_12, rfl⟩
  have static := codes_are_static g
  have same : ((ws.map Written.code).map (·.2)).length = ((ws.map Written.code).map (·.1)).length := by simp
  have as_many : typeidxs.length = ((ws.map Written.code).map (·.2)).length := by simpa using length
  obtain ⟨h_1, h_2, each⟩ := (functionsOf_iff (xs := typeidxs) same).mpr ⟨as_many, rfl⟩
  rw [zipped_back] at h_1 each
  obtain ⟨ds, there, uses⟩ := dataidx_funcs_iff _ (functions_are_static (xs := typeidxs) static)
  rw [functions_use _ _ length] at uses
  have g' : Spec.Bsection_ (Spec.Blist Spec.Bcode) 10 bs_12 ((List.zip ((ws.map Written.code).map (·.2)) ((ws.map Written.code).map (·.1))).map fun (e, ls) => (ls, e)) := by
    rw [zipped_back]; exact g
  have := Spec.Bmodule_.mk (BIM := Imports compact) .mk .mk c_1 (.mk g_1) c_2 (import_section.mpr ⟨_, g_2, put_2⟩) c_3 (.mk g_3) c_4 (.mk g_4) c_5 (.mk g_5) c_6 (.mk g_6) c_7 (.mk g_7) c_8 (.mk g_8) c_9
    (.mk g_9 (opt_start g_9)) c_10 (.mk g_10) c_11 (count_iff.mpr rfl) (.mk g_11 (opt_count g_11)) c_12 same (.mk g') c_13 (.mk g_13) c_14 (by
      intro n hn
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact count u hu) there (by
      rcases needs with needs | needs
      · exact .inl fun e => needs (by simpa using e)
      · exact .inr (uses.mpr needs)) h_1 h_2 each
  simpa only [magic, version, List.append_assoc] using this

/-! ## Reading a module -/

/-- The four bytes that a module begins with, or the four of its version. What is there and not one of them is wrong; else some are missing. -/
def fixed (bytes : List Byte) (why : Malformed) : Reader Unit := fun a i =>
  if (a.extract i (i + bytes.length)).data.toList = bytes then .ok () (i + bytes.length)
  else if i + bytes.length ≤ a.size then .fail why i else .fail .unexpectedEnd a.size

theorem reads_fixed (n : Nat) (bytes : List Byte) (why : Malformed) : Reads n (fixed bytes why) fun bs _ => bs = bytes := by
  intro a i hi low v j
  unfold fixed
  have size : (a.extract i (i + bytes.length)).data.toList.length = min (i + bytes.length) a.size - i := by
    show (a.extract i (i + bytes.length)).size = _; exact ByteArray.size_extract
  constructor
  · intro h
    split at h
    · next same =>
      obtain ⟨_, rfl⟩ := Read.ok.inj h
      have inside : i + bytes.length ≤ a.size := by rw [same] at size; omega
      exact ⟨_, Span.extract inside, same⟩
    · split at h <;> cases h
  · rintro ⟨_, s, rfl⟩
    have inside := s.le_size hi
    have place := s.2
    rw [place] at inside s
    rw [ite_eq_left ((Span.extract inside).unique s), place]

/-- What an implementation can limit, and `decode` has to know: nothing, unless it says so (spec 016 FR13). The locals of a function are written in groups, so a few bytes
can stand for billions of them. Everything else that is read is not much larger than its bytes. -/
structure Limits where
  /-- How many locals a function can have, without its parameters. -/
  locals : Option Nat := none

/-- Why there is no module. -/
inductive Error where
  /-- The bytes are none, and where that was seen. -/
  | malformed (why : Malformed) (place : Nat)
  /-- A function has more locals than the limit. -/
  | tooManyLocals
  /-- The module has something of a proposal that is off, which the format of release 3.0 does not have. -/
  | needs (p : Proposal)
  /-- The module has legacy instructions for exceptions and, beside them, something of a format after release 3.0. -/
  | legacyBeside
deriving Repr, DecidableEq

instance : ToString Error where
  toString
    | .malformed why place => s!"{why} (at byte {place})"
    | .tooManyLocals => "a function has more locals than the limit"
    | .needs p => s!"the module needs {p.text}"
    | .legacyBeside => "legacy instructions for exceptions stand beside something later than release 3.0"

/-- Whether the functions keep to a limit. Their locals are counted by groups. -/
def Contents.fits (c : Contents) (limits : Limits) : Bool := limits.locals.all fun most => c.codes.all fun w => total w.1 ≤ most

/-- The module that bytes are in the language with all proposals, or why they are none. `compact` says which import section there is. -/
def decodeAll (compact : Bool) (a : ByteArray) (limits : Limits := {}) : Except Error Module :=
  match fixed magic .magicHeader a 0 with
  | .fail why place => .error (.malformed why place)
  | .ok _ i => match fixed version .version a i with
    | .fail why place => .error (.malformed why place)
    | .ok _ j => match sections (a.size - j) (parts compact) a j with
      | .fail why place => .error (.malformed why place)
      | .ok c k => if c.fits limits then match c.module with
          | .ok m => .ok m
          | .error why => .error (.malformed why k)
        else .error .tooManyLocals

/-- Whether a module keeps to a limit. -/
def Limits.Allow (limits : Limits) (m : Module) : Prop := ∀ most ∈ limits.locals, ∀ f ∈ m.funcs, f.locals.length ≤ most

theorem functionsOf_locals {xs : List TypeIdx} {ws : List Written} (same : xs.length = ws.length) (most : Nat) :
    (∀ f ∈ functionsOf xs (ws.map Written.code), f.locals.length ≤ most) ↔ (ws.all fun w => total w.1 ≤ most) = true := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp [functionsOf]
  | cons w ws ih => cases xs with
    | nil => cases same
    | cons x xs =>
      have := ih (xs := xs) (by simpa using same)
      simp only [functionsOf, List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp, List.all_cons, Bool.and_eq_true] at this ⊢
      rw [this, total_eq]
      exact and_congr_left' (by simp [Written.code])

theorem Contents.fits_iff {c : Contents} {m : Module} (e : c.module = .ok m) (limits : Limits) : c.fits limits = true ↔ limits.Allow m := by
  obtain ⟨same, _, _, rfl⟩ := Contents.module_iff.mp e
  unfold Contents.fits Limits.Allow
  cases limits.locals with
  | none => exact iff_of_true rfl nofun
  | some most => simpa using (functionsOf_locals same most).symm

theorem distinct_parts (compact : Bool) : Distinct (parts compact) := by cases compact <;> (unfold Distinct; decide)

/-- spec 016 FR2, FR13: the reader of all proposals accepts exactly what the grammar derives, but for modules that a limit is about. -/
theorem decodeAll_iff {compact : Bool} {a : ByteArray} {limits : Limits} {m : Module} :
    decodeAll compact a limits = .ok m ↔ Spec.Bmodule_ (Imports compact) a.data.toList m ∧ limits.Allow m := by
  have all : Span a 0 a.data.toList a.size := by
    have size : a.data.toList.length = a.size := rfl
    exact ⟨by rw [← size, List.drop_length, List.append_nil, List.drop_zero], by rw [size]; omega⟩
  unfold decodeAll
  constructor
  · intro h
    split at h
    · cases h
    · next _ i e =>
      obtain ⟨_, s_1, rfl⟩ := (reads_fixed a.size magic _ a 0 (by omega) (by omega) _ _).mp e
      have in_1 := s_1.le_size (by omega)
      split at h
      · cases h
      · next _ j e =>
        obtain ⟨_, s_2, rfl⟩ := (reads_fixed a.size version _ a i in_1 (by omega) _ _).mp e
        have in_2 := s_2.le_size in_1
        split at h
        · cases h
        · next c k e =>
          obtain ⟨rfl, rest, s_3, g⟩ := (reads_sections _ (parts compact) (distinct_parts compact) a j in_2 (by omega) _ _).mp e
          split at h
          · next fits =>
            split at h
            · next m' e =>
              cases h
              rw [all.unique (Span.append.mpr ⟨i, s_1, Span.append.mpr ⟨j, s_2, s_3⟩⟩)]
              exact ⟨module_of_sections g e, (Contents.fits_iff e limits).mp fits⟩
            · cases h
          · cases h
  · rintro ⟨g, allowed⟩
    obtain ⟨rest, c, e, s, is⟩ := sections_of_module g
    rw [e] at all
    obtain ⟨i, s_1, behind⟩ := Span.append.mp all
    obtain ⟨j, s_2, s_3⟩ := Span.append.mp behind
    have in_1 := s_1.le_size (by omega)
    have in_2 := s_2.le_size in_1
    rw [(reads_fixed a.size magic .magicHeader a 0 (by omega) (by omega) () i).mpr ⟨_, s_1, rfl⟩]
    simp only [(reads_fixed a.size version .version a i in_1 (by omega) () j).mpr ⟨_, s_2, rfl⟩,
      (reads_sections (a.size - j) (parts compact) (distinct_parts compact) a j in_2 (by omega) c a.size).mpr ⟨rfl, rest, s_3, s⟩]
    rw [ite_eq_left ((Contents.fits_iff is limits).mpr allowed)]
    simp only [is]

/-! ## With some proposals on -/

/-- spec 016 FR4: what the binary format derives where these proposals are on: with the import section that goes with them, no module that needs another proposal, and one with legacy
instructions only if it is one of release 3.0 but for them. -/
def Derives (f : Features) (bs : List Byte) (m : Module) : Prop :=
  Spec.Bmodule_ (Imports f.compactImports) bs m ∧ f.Allow m ∧
    (m.uses .legacyExceptions = true → Spec.Bmodule_ (Imports false) bs m ∧ m.uses .threads = false ∧ m.uses .wideArithmetic = false)

/-- Whether bytes are a module with the import section of release 3.0. -/
def isShort (a : ByteArray) (limits : Limits) : Bool := match decodeAll false a limits with
  | .ok _ => true
  | .error _ => false

/-- What a module with legacy instructions has beside them that came after release 3.0. -/
def isBeside (f : Features) (a : ByteArray) (limits : Limits) (m : Module) : Bool :=
  m.uses .legacyExceptions && (m.uses .threads || m.uses .wideArithmetic || (f.compactImports && !isShort a limits))

/-- The module that bytes are, or why they are none. Without a proposal on that is release 3.0. -/
def decode (a : ByteArray) (limits : Limits := {}) (f : Features := {}) : Except Error Module :=
  match decodeAll f.compactImports a limits with
  | .error why => .error why
  | .ok m => match f.missing m with
    | some p => .error (.needs p)
    | none => if isBeside f a limits m = true then .error .legacyBeside else .ok m

/-- Both import sections give the same module where they give one. -/
theorem compact_has_all {bs : List Byte} {m : Module} (g : Spec.Bmodule_ (Imports false) bs m) : Spec.Bmodule_ (Imports true) bs m := by
  have entry : ∀ bs im, Spec.Bimport bs im → Spec.Bimports bs [im] := fun _ _ g => .import_ g
  have more : ∀ bs ims, Imports false bs ims → Imports true bs ims := by
    rintro bs ims ⟨g⟩
    have list : ∀ bs, Spec.Blist Spec.Bimport bs ims → Spec.Blist Spec.Bimports bs (ims.map ([·])) := by
      rintro _ ⟨g, many, same, each⟩
      refine .mk g (by simpa using many) (by simpa using same) fun v bs h => ?_
      rw [List.zip_map_left] at h
      obtain ⟨⟨im, bs'⟩, there, e⟩ := List.mem_map.mp h
      cases e
      exact entry _ _ (each im bs' there)
    have flat : ∀ l : List Import, Spec.concat_ (l.map ([·])) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.map_cons, Spec.concat_, ih]; rfl
    show Spec.Bcompactimportsec bs ims
    rw [← flat ims]
    cases g with
    | mk => exact .mk .mk
    | X is g g_1 g_2 long => exact .mk (.X is g g_1 (list _ g_2) long)
  cases g with
  | mk g_1 g_2 g_3 g_4 g_5 g_6 g_7 g_8 g_9 g_10 g_11 g_12 g_13 g_14 g_15 g_16 g_17 g_18 g_19 g_20 g_21 g_22 g_23 g_24 g_25 g_26 g_27 g_28 g_29 g_30 g_31 g_32 g_33 g_34 g_35 g_36 g_37 =>
    exact .mk g_1 g_2 g_3 g_4 g_5 (more _ _ g_6) g_7 g_8 g_9 g_10 g_11 g_12 g_13 g_14 g_15 g_16 g_17 g_18 g_19 g_20 g_21 g_22 g_23 g_24 g_25 g_26 g_27 g_28 g_29 g_30 g_31 g_32 g_33 g_34
      g_35 g_36 g_37

/-- What is a module with the import section of release 3.0 is the same one with the longer section. -/
theorem short_same {a : ByteArray} {limits : Limits} {m : Module} (h : isShort a limits = true) (g : Spec.Bmodule_ (Imports true) a.data.toList m) :
    Spec.Bmodule_ (Imports false) a.data.toList m := by
  unfold isShort at h
  split at h
  · next m_2 e =>
    have g_2 := (decodeAll_iff.mp e).1
    have same : decodeAll true a = .ok m := decodeAll_iff.mpr ⟨g, nofun⟩
    have same' : decodeAll true a = .ok m_2 := decodeAll_iff.mpr ⟨compact_has_all g_2, nofun⟩
    rw [same] at same'
    cases same'
    exact g_2
  · cases h

theorem isShort_of {a : ByteArray} {limits : Limits} {m : Module} (g : Spec.Bmodule_ (Imports false) a.data.toList m) (fits : limits.Allow m) : isShort a limits = true := by
  unfold isShort; rw [decodeAll_iff.mpr ⟨g, fits⟩]

/-- spec 016 FR2, FR4, FR13: "Decoding and parsing MUST accept exactly what the grammars of the source derive, with the module they give, and refuse the rest", for each choice of
proposals, but for modules that a limit is about. -/
theorem decode_within {a : ByteArray} {limits : Limits} {f : Features} {m : Module} : decode a limits f = .ok m ↔ Derives f a.data.toList m ∧ limits.Allow m := by
  unfold decode Derives
  constructor
  · intro h
    split at h
    · cases h
    · next m' e =>
      obtain ⟨g, allowed⟩ := decodeAll_iff.mp e
      split at h
      · cases h
      · next none_ =>
        split at h
        · cases h
        · next beside =>
          obtain rfl := Except.ok.inj h
          refine ⟨⟨g, Features.missing_iff.mp none_, fun legacy => ?_⟩, allowed⟩
          unfold isBeside at beside
          rw [legacy, Bool.true_and, Bool.or_eq_true, Bool.or_eq_true, not_or, not_or, Bool.not_eq_true, Bool.not_eq_true] at beside
          obtain ⟨⟨no_threads, no_wide⟩, short⟩ := beside
          refine ⟨?_, no_threads, no_wide⟩
          cases on : f.compactImports with
          | false => rw [on] at g; exact g
          | true => rw [on] at g short; exact short_same (by simpa using short) g
  · rintro ⟨⟨g, allowed, beside⟩, fits⟩
    rw [decodeAll_iff.mpr ⟨g, fits⟩]
    simp only [Features.missing_iff.mpr allowed]
    refine ite_eq_right fun yes => ?_
    unfold isBeside at yes
    obtain ⟨legacy, other⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨g_2, no_threads, no_wide⟩ := beside legacy
    rw [no_threads, no_wide, isShort_of g_2 fits] at other
    simp at other

/-- The grammar of release 3.0 is the one with its own import section. -/
theorem module_iff {bs : List Byte} {m : Module} : Spec.Bmodule bs m ↔ Spec.Bmodule_ (Imports false) bs m := ⟨fun ⟨g⟩ => g, .mk⟩

theorem derives_none {bs : List Byte} {m : Module} : Derives {} bs m ↔ Spec.Bmodule bs m ∧ m.IsRelease := by
  unfold Derives
  rw [Features.allow_none, module_iff]
  exact ⟨fun ⟨g, release, _⟩ => ⟨g, release⟩, fun ⟨g, release⟩ => ⟨g, release, fun legacy => by rw [release] at legacy; cases legacy⟩⟩

/-- spec 016 FR2, FR4, FR16: "Decoding and parsing MUST accept exactly what the grammars of the source derive, with the module they give, and refuse the rest": with no proposal on,
the modules that the grammar derives and that have nothing of a proposal, which are those of release 3.0. -/
theorem decode_iff {a : ByteArray} {m : Module} : decode a = .ok m ↔ Spec.Bmodule a.data.toList m ∧ m.IsRelease :=
  decode_within.trans ⟨fun h => derives_none.mp h.1, fun h => ⟨derives_none.mpr h, nofun⟩⟩

/-- The grammar of the proposal of compact imports is the one with its import section. -/
theorem compactmodule_iff {bs : List Byte} {m : Module} : Spec.Bcompactmodule bs m ↔ Spec.Bmodule_ (Imports true) bs m := ⟨fun ⟨g⟩ => g, .mk⟩

/-- spec 016 FR2, FR4: with the proposal of compact imports on and no other, the bytes that are read are those that its grammar derives, for the same modules of release 3.0. -/
theorem decode_compact_iff {a : ByteArray} {m : Module} : decode a {} { compactImports := true } = .ok m ↔ Spec.Bcompactmodule a.data.toList m ∧ m.IsRelease := by
  have allowed : Features.Allow { compactImports := true } m ↔ m.IsRelease := by
    constructor
    · intro h p
      cases e : m.uses p with
      | false => rfl
      | true => have := h p e; cases p <;> first | (cases this; done) | cases e
    · intro h p uses; rw [h p] at uses; cases uses
  rw [decode_within, compactmodule_iff]
  unfold Derives
  rw [allowed]
  exact ⟨fun ⟨⟨g, release, _⟩, _⟩ => ⟨g, release⟩, fun ⟨g, release⟩ => ⟨⟨g, release, fun legacy => by rw [release] at legacy; cases legacy⟩, nofun⟩⟩

end Wasm.Binary
