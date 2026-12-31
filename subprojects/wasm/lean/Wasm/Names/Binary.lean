import Wasm.Binary.Sections
import Wasm.Custom

/-!
# The extended name section

The proposal for an extended name section (`document/core/appendix/custom.rst` of its repository) gives the name section eight subsections more: every kind of thing that can have an
identifier in the text format can have a name in the binary one. Each production that it adds or changes is here with its line behind a bar, and a test holds these to its page; the others are
those of `Wasm.Custom`. `nameData` reads the contents of such a section, and accepts exactly what the grammar derives (spec 016 FR2, FR4, FR17).
-/

namespace Wasm.Extended

open Wasm.Binary (Bu32 Bname Blist sized)

/-- What a name section says. A subsection that is left out names nothing. -/
structure NameSection where
  module : Option Name := none
  functions : Option NameMap := none
  locals : Option IndirectNameMap := none
  labels : Option IndirectNameMap := none
  types : Option NameMap := none
  tables : Option NameMap := none
  memories : Option NameMap := none
  globals : Option NameMap := none
  elems : Option NameMap := none
  datas : Option NameMap := none
  fields : Option IndirectNameMap := none
  tags : Option NameMap := none
  parameters : Option IndirectNameMap := none
  tagParameters : Option IndirectNameMap := none
deriving DecidableEq, Repr

/-! ## The grammar -/

/-- "The *label name subsection* has the id 3. It consists of an indirect name map assigning label names to label indices grouped by function indices."

    | \production{label name subsection} & \Blabelnamesubsec &::=&
    | \Bnamesubsection_3(\Bindirectnamemap) \\
-/
def Blabelnamesubsec : List Byte → IndirectNameMap → Prop := Spec.Bnamesubsection 3 Spec.Bindirectnamemap

/-- "The *table name subsection* has the id 5."

    | \production{table name subsection} & \Btablenamesubsec &::=&
    | \Bnamesubsection_5(\Bnamemap) \\
-/
def Btablenamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 5 Spec.Bnamemap

/-- "The *memory name subsection* has the id 6."

    | \production{memory name subsection} & \Bmemorynamesubsec &::=&
    | \Bnamesubsection_6(\Bnamemap) \\
-/
def Bmemorynamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 6 Spec.Bnamemap

/-- "The *global name subsection* has the id 7."

    | \production{global name subsection} & \Bglobalnamesubsec &::=&
    | \Bnamesubsection_7(\Bnamemap) \\
-/
def Bglobalnamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 7 Spec.Bnamemap

/-- "The *element name subsection* has the id 8."

    | \production{element name subsection} & \Belemnamesubsec &::=&
    | \Bnamesubsection_8(\Bnamemap) \\
-/
def Belemnamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 8 Spec.Bnamemap

/-- "The *data name subsection* has the id 9."

    | \production{data name subsection} & \Bdatanamesubsec &::=&
    | \Bnamesubsection_9(\Bnamemap) \\
-/
def Bdatanamesubsec : List Byte → NameMap → Prop := Spec.Bnamesubsection 9 Spec.Bnamemap

/-- "The *parameter name subsection* has the id 12. It consists of an indirect name map assigning parameter names to parameter indices grouped by the type indices of their respective function types."

    | \production{parameter name subsection} & \Bparamnamesubsec &::=&
    | \Bnamesubsection_{12}(\Bindirectnamemap) \\
-/
def Bparamnamesubsec : List Byte → IndirectNameMap → Prop := Spec.Bnamesubsection 12 Spec.Bindirectnamemap

/-- "The *tag parameter name subsection* has the id 13. It consists of an indirect name map assigning parameter names to tag parameter indices grouped by their respective tag indices."

    | \production{tag parameter name subsection} & \Btagparamnamesubsec &::=&
    | \Bnamesubsection_{13}(\Bindirectnamemap) \\
-/
def Btagparamnamesubsec : List Byte → IndirectNameMap → Prop := Spec.Bnamesubsection 13 Spec.Bindirectnamemap

/-- "Each subsection may occur at most once, and in order of increasing id."

    | \production{name data} & \Bnamedata &::=&
    | n{:}\Bname & (\iff n = \text{name}) \\ &&&
    | \Bmodulenamesubsec^? \\ &&&
    | \Bfuncnamesubsec^? \\ &&&
    | \Blocalnamesubsec^? \\ &&&
    | \Blabelnamesubsec^? \\ &&&
    | \Btypenamesubsec^? \\ &&&
    | \Btablenamesubsec^? \\ &&&
    | \Bmemorynamesubsec^? \\ &&&
    | \Bglobalnamesubsec^? \\ &&&
    | \Belemnamesubsec^? \\ &&&
    | \Bdatanamesubsec^? \\ &&&
    | \Bfieldnamesubsec^? \\ &&&
    | \Btagnamesubsec^? \\ &&&
    | \Bparamnamesubsec^? \\ &&&
    | \Btagparamnamesubsec^? \\
-/
inductive Bnamedata : List Byte → NameSection → Prop where
  | mk {bs bs_0 bs_1 bs_2 bs_3 bs_4 bs_5 bs_6 bs_7 bs_8 bs_9 bs_10 bs_11 bs_12 bs_13 : List Byte} {n : NameSection} : Spec.Bname bs "name".toList →
      Spec.optional Spec.Bmodulenamesubsec bs_0 n.module → Spec.optional Spec.Bfuncnamesubsec bs_1 n.functions → Spec.optional Spec.Blocalnamesubsec bs_2 n.locals →
      Spec.optional Blabelnamesubsec bs_3 n.labels → Spec.optional Spec.Btypenamesubsec bs_4 n.types → Spec.optional Btablenamesubsec bs_5 n.tables →
      Spec.optional Bmemorynamesubsec bs_6 n.memories → Spec.optional Bglobalnamesubsec bs_7 n.globals → Spec.optional Belemnamesubsec bs_8 n.elems →
      Spec.optional Bdatanamesubsec bs_9 n.datas → Spec.optional Spec.Bfieldnamesubsec bs_10 n.fields → Spec.optional Spec.Btagnamesubsec bs_11 n.tags →
      Spec.optional Bparamnamesubsec bs_12 n.parameters → Spec.optional Btagparamnamesubsec bs_13 n.tagParameters →
      Bnamedata (bs ++ (bs_0 ++ (bs_1 ++ (bs_2 ++ (bs_3 ++ (bs_4 ++ (bs_5 ++ (bs_6 ++ (bs_7 ++ (bs_8 ++ (bs_9 ++ (bs_10 ++ (bs_11 ++ (bs_12 ++ (bs_13 ++ []))))))))))))))) n

/--
    | \production{name section} & \Bnamesec &::=&
    | \Bsection_0(\Bnamedata) \\
-/
inductive Bnamesec : List Byte → NameSection → Prop where
  | mk {bs bs_1 : List Byte} {size : U32} {n : NameSection} : Spec.Bu32 bs size → Bnamedata bs_1 n → size.toNat = bs_1.length → Bnamesec (0x00 :: (bs ++ bs_1)) n

/-! ## Reading name maps -/

/-- What is wrong with indices that do not increase: those of names, or with `maps` those of groups of names. -/
def disorder (maps : Bool) (xs : List Idx) : Malformed :=
  if xs.Nodup then if maps then .nameMapOrder else .nameOrder else if maps then .nameMapTwice else .nameTwice

instance (m : NameMap) : Decidable m.Ordered := inferInstanceAs (Decidable (m.Pairwise _))

/-- Name maps whose indices increase. -/
def ordered {α : Type} (maps : Bool) (r : Reading (List (Idx × α))) : Reading (List (Idx × α)) :=
  r.bind fun m => if m.Pairwise fun a b => a.1.toNat < b.1.toNat then .pure m else .refuse (disorder maps (m.map (·.1)))

theorem ordered_derives {α : Type} {maps : Bool} {r : Reading (List (Idx × α))} {bs : List Byte} {m : List (Idx × α)} :
    (ordered maps r).derives bs m ↔ r.derives bs m ∧ m.Pairwise fun a b => a.1.toNat < b.1.toNat := by
  constructor
  · rintro ⟨v, bs_1, bs_2, rfl, g, h⟩
    dsimp only at h
    by_cases o : v.Pairwise fun a b => a.1.toNat < b.1.toNat
    · rw [ite_eq_left o] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by rwa [List.append_nil], o⟩
    · rw [ite_eq_right o] at h
      exact h.elim
  · rintro ⟨g, o⟩
    exact ⟨m, bs, [], (List.append_nil bs).symm, g, by dsimp only; rw [ite_eq_left o]; exact Reading.pure_intro⟩

/-- `Bnameassoc` -/
def nameassoc : Reading (Idx × Name) := (Reading.map2 (·, ·) Bu32 Bname).of Spec.Bnameassoc fun _ _ =>
  ⟨by rintro ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- `Bnamemap` -/
def namemap : Reading NameMap := (ordered false (Blist nameassoc)).of Spec.Bnamemap fun _ _ =>
  ordered_derives.trans ⟨fun ⟨g, o⟩ => .mk g o, fun ⟨g, o⟩ => ⟨g, o⟩⟩

/-- `Bindirectnameassoc` -/
def indirectnameassoc : Reading (Idx × NameMap) := (Reading.map2 (·, ·) Bu32 namemap).of Spec.Bindirectnameassoc fun _ _ =>
  ⟨by rintro ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- The name maps in a list are in order, since each was read so. -/
theorem inner_ordered {bs : List Byte} {m : IndirectNameMap} (g : Spec.Blist Spec.Bindirectnameassoc bs m) : ∀ x ∈ m, x.2.Ordered := by
  have inner : ∀ {bs : List Byte} {x : Idx × NameMap}, Spec.Bindirectnameassoc bs x → x.2.Ordered := by
    intro _ _ h
    cases h with | mk _ own => cases own with | mk _ o => exact o
  cases g with
  | @mk _ _ _ bss _ _ same each =>
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < bss.length := same ▸ hk
    exact inner (each _ bss[k] (List.mem_iff_getElem.mpr ⟨k, by rw [List.length_zip]; omega, List.getElem_zip⟩))

/-- `Bindirectnamemap` -/
def indirectnamemap : Reading IndirectNameMap := (ordered true (Blist indirectnameassoc)).of Spec.Bindirectnamemap fun _ _ =>
  ordered_derives.trans ⟨fun ⟨g, o⟩ => .mk g ⟨o, inner_ordered g⟩, fun ⟨g, o⟩ => ⟨g, o.1⟩⟩

/-! ## Reading the subsections -/

/-- A subsection behind its number. That its contents go on beyond its end is told apart from bytes that are left in it. -/
def contents {α : Type} (r : Reading α) : Reader α := .bind Binary.u32 fun k a i =>
  if a.size < i + k.toNat then .fail .lengthOutOfBounds i
  else match r.read a i with
    | .ok v j => if j = i + k.toNat then .ok v j else .fail (if i + k.toNat < j then .sectionEnd else .sectionSize) i
    | .fail why place => .fail (if why = .unexpectedEnd ∨ why = .lengthOutOfBounds then .sectionEnd else why) place

theorem reads_contents {α : Type} (r : Reading α) (n : Nat) : Reads n (contents r) (sized r).derives := by
  intro a i hi low v j
  rw [← (sized r).reads n a i hi low v j]
  unfold contents sized Reader.bind Reader.sized
  dsimp only
  cases Binary.u32 a i with
  | fail => rfl
  | ok k l =>
    dsimp only
    split
    · simp
    · cases r.read a l with
      | fail => simp
      | ok w m => dsimp only; split <;> simp

/-- A subsection: its number, what it has, and where that goes. -/
structure Part where
  id : Byte
  {α : Type}
  body : Reading α
  put : Option α → NameSection → NameSection

/-- The subsections in the order of `Bnamedata`, which is that of their numbers. -/
def parts : List Part :=
  [⟨0, Bname, fun v n => { n with module := v }⟩, ⟨1, namemap, fun v n => { n with functions := v }⟩, ⟨2, indirectnamemap, fun v n => { n with locals := v }⟩,
    ⟨3, indirectnamemap, fun v n => { n with labels := v }⟩, ⟨4, namemap, fun v n => { n with types := v }⟩, ⟨5, namemap, fun v n => { n with tables := v }⟩,
    ⟨6, namemap, fun v n => { n with memories := v }⟩, ⟨7, namemap, fun v n => { n with globals := v }⟩, ⟨8, namemap, fun v n => { n with elems := v }⟩,
    ⟨9, namemap, fun v n => { n with datas := v }⟩, ⟨10, indirectnamemap, fun v n => { n with fields := v }⟩, ⟨11, namemap, fun v n => { n with tags := v }⟩,
    ⟨12, indirectnamemap, fun v n => { n with parameters := v }⟩, ⟨13, indirectnamemap, fun v n => { n with tagParameters := v }⟩]

/-- Some subsections one after the other, each of which can be missing. -/
inductive Subsections : List Part → List Byte → NameSection → Prop where
  | done : Subsections [] [] {}
  | missing {p : Part} {ps : List Part} {bs : List Byte} {n : NameSection} : Subsections ps bs n → Subsections (p :: ps) bs (p.put none n)
  | there {p : Part} {ps : List Part} {bs_1 bs : List Byte} {v : p.α} {n : NameSection} :
      (sized p.body).derives bs_1 v → Subsections ps bs n → Subsections (p :: ps) (p.id :: (bs_1 ++ bs)) (p.put (some v) n)

theorem subsection_iff {α : Type} {r : Reading α} {N : Byte} {bs : List Byte} {o : Option α} :
    Spec.optional (Spec.Bnamesubsection N.toNat r.derives) bs o ↔ (bs = [] ∧ o = none) ∨ ∃ v rest, o = some v ∧ bs = N :: rest ∧ (sized r).derives rest v := by
  cases o with
  | none => simp [Spec.optional]
  | some v =>
    simp only [Spec.optional, reduceCtorEq, and_false, false_or, Option.some.injEq]
    constructor
    · rintro ⟨is, g_1, g_2, long⟩
      exact ⟨v, _, rfl, by rw [UInt8.toNat_inj.mp (Byte.mk?_eq_some.mp is)], _, _, _, rfl, g_1, g_2, long.symm⟩
    · rintro ⟨_, _, rfl, rfl, _, _, _, rfl, g_1, g_2, long⟩
      exact .mk (Byte.mk?_eq_some.mpr rfl) g_1 g_2 long.symm

theorem Subsections.cons_iff {p : Part} {ps : List Part} {bs : List Byte} {n : NameSection} :
    Subsections (p :: ps) bs n ↔ ∃ o bs_1 bs_2 n', bs = bs_1 ++ bs_2 ∧ Spec.optional (Spec.Bnamesubsection p.id.toNat p.body.derives) bs_1 o ∧ Subsections ps bs_2 n' ∧ n = p.put o n' := by
  constructor
  · intro h
    cases h with
    | missing s => exact ⟨none, [], _, _, rfl, rfl, s, rfl⟩
    | there g s => exact ⟨some _, _ :: _, _, _, rfl, subsection_iff.mpr (.inr ⟨_, _, rfl, rfl, g⟩), s, rfl⟩
  · rintro ⟨o, bs_1, bs_2, n', rfl, g, s, rfl⟩
    rcases subsection_iff.mp g with ⟨rfl, rfl⟩ | ⟨v, rest, rfl, rfl, own⟩
    · exact .missing s
    · exact .there own s

theorem Subsections.nil_iff {bs : List Byte} {n : NameSection} : Subsections [] bs n ↔ bs = [] ∧ n = {} :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .done⟩

/-- The first byte is the number of one of them. -/
theorem Subsections.first {ps : List Part} {b : Byte} {bs : List Byte} {n : NameSection} (h : Subsections ps (b :: bs) n) : b ∈ ps.map (·.id) := by
  generalize e : b :: bs = all at h
  induction h with
  | done => cases e
  | missing _ ih => exact List.mem_cons_of_mem _ (ih e)
  | there => cases e; exact List.mem_cons_self

/-- The subsections up to the end of the bytes. -/
def subsections : List Part → Reader NameSection
  | [] => fun a i => if i < a.size then .fail .nameSubsection i else .ok {} i
  | p :: ps => fun a i =>
    if i < a.size ∧ a[i]? = some p.id then
      match contents p.body a (i + 1) with
      | .ok v j => match subsections ps a j with
        | .ok n k => .ok (p.put (some v) n) k
        | .fail why place => .fail why place
      | .fail why place => .fail why place
    else match subsections ps a i with
      | .ok n k => .ok (p.put none n) k
      | .fail why place => .fail why place

theorem reads_subsections : ∀ (ps : List Part) (_ : (ps.map (·.id)).Nodup) (a : ByteArray) (i : Nat) (_ : i ≤ a.size) (n : NameSection) (j : Nat),
    subsections ps a i = .ok n j ↔ j = a.size ∧ ∃ bs, Span a i bs a.size ∧ Subsections ps bs n := by
  intro ps
  induction ps with
  | nil =>
    intro _ a i hi n j
    unfold subsections
    constructor
    · intro h
      split at h
      · cases h
      · obtain ⟨rfl, rfl⟩ := Read.ok.inj h
        have e : i = a.size := by omega
        exact ⟨e, [], Span.nil.mpr e.symm, .done⟩
    · rintro ⟨rfl, bs, s, g⟩
      cases g
      rw [Span.nil.mp s, ite_eq_right (by omega)]
  | cons p ps ih =>
    intro d a i hi n j
    obtain ⟨alone, d⟩ := List.nodup_cons.mp (show (p.id :: ps.map (·.id)).Nodup from d)
    unfold subsections
    constructor
    · intro h
      split at h
      · next here =>
        obtain ⟨inside, is⟩ := here
        split at h
        · next v k e =>
          obtain ⟨bs_1, s, g⟩ := (reads_contents p.body a.size a (i + 1) (by omega) (by omega) _ _).mp e
          split at h
          · next n' l e =>
            obtain ⟨rfl, rfl⟩ := Read.ok.inj h
            obtain ⟨rfl, bs, s', g'⟩ := (ih d a k (s.le_size (by omega)) _ _).mp e
            exact ⟨rfl, _, Span.cons.mpr ⟨inside, by simpa [inside] using is, Span.append.mpr ⟨k, s, s'⟩⟩, .there g g'⟩
          · cases h
        · cases h
      · split at h
        · next n' l e =>
          obtain ⟨rfl, rfl⟩ := Read.ok.inj h
          obtain ⟨rfl, bs, s, g⟩ := (ih d a i hi _ _).mp e
          exact ⟨rfl, bs, s, .missing g⟩
        · cases h
    · rintro ⟨rfl, bs, s, g⟩
      cases g with
      | missing g =>
        have other : ¬(i < a.size ∧ a[i]? = some p.id) := by
          rintro ⟨inside, is⟩
          cases bs with
          | nil => have := Span.nil.mp s; omega
          | cons b bs =>
            obtain ⟨_, rfl, _⟩ := Span.cons.mp s
            exact alone ((show a[i] = p.id by simpa [inside] using is) ▸ g.first)
        rw [ite_eq_right other]
        simp only [(ih d a i hi _ _).mpr ⟨rfl, bs, s, g⟩]
      | there g g' =>
        obtain ⟨inside, is, s⟩ := Span.cons.mp s
        obtain ⟨k, s, s'⟩ := Span.append.mp s
        rw [ite_eq_left ⟨inside, by simpa [inside] using is⟩]
        simp only [(reads_contents p.body a.size a (i + 1) (by omega) (by omega) _ _).mpr ⟨_, s, g⟩, (ih d a k (s.le_size (by omega)) _ _).mpr ⟨rfl, _, s', g'⟩]

/-- What is behind the name of a name section is the subsections, whatever they have. -/
theorem namedata_iff {bs : List Byte} {n : NameSection} : Bnamedata bs n ↔ ∃ bs_1 bs_2, bs = bs_1 ++ bs_2 ∧ Spec.Bname bs_1 "name".toList ∧ Subsections parts bs_2 n := by
  constructor
  · rintro ⟨g, g_0, g_1, g_2, g_3, g_4, g_5, g_6, g_7, g_8, g_9, g_10, g_11, g_12, g_13⟩
    refine ⟨_, _, rfl, g, ?_⟩
    exact Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_0, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_1, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_2,
      Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_3, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_4, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_5,
      Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_6, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_7, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_8,
      Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_9, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_10, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_11,
      Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_12, Subsections.cons_iff.mpr ⟨_, _, _, _, rfl, g_13, .done, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨bs, _, rfl, g, h⟩
    obtain ⟨_, _, _, _, rfl, g_0, h_0, rfl⟩ := Subsections.cons_iff.mp h
    obtain ⟨_, _, _, _, rfl, g_1, h_1, rfl⟩ := Subsections.cons_iff.mp h_0
    obtain ⟨_, _, _, _, rfl, g_2, h_2, rfl⟩ := Subsections.cons_iff.mp h_1
    obtain ⟨_, _, _, _, rfl, g_3, h_3, rfl⟩ := Subsections.cons_iff.mp h_2
    obtain ⟨_, _, _, _, rfl, g_4, h_4, rfl⟩ := Subsections.cons_iff.mp h_3
    obtain ⟨_, _, _, _, rfl, g_5, h_5, rfl⟩ := Subsections.cons_iff.mp h_4
    obtain ⟨_, _, _, _, rfl, g_6, h_6, rfl⟩ := Subsections.cons_iff.mp h_5
    obtain ⟨_, _, _, _, rfl, g_7, h_7, rfl⟩ := Subsections.cons_iff.mp h_6
    obtain ⟨_, _, _, _, rfl, g_8, h_8, rfl⟩ := Subsections.cons_iff.mp h_7
    obtain ⟨_, _, _, _, rfl, g_9, h_9, rfl⟩ := Subsections.cons_iff.mp h_8
    obtain ⟨_, _, _, _, rfl, g_10, h_10, rfl⟩ := Subsections.cons_iff.mp h_9
    obtain ⟨_, _, _, _, rfl, g_11, h_11, rfl⟩ := Subsections.cons_iff.mp h_10
    obtain ⟨_, _, _, _, rfl, g_12, h_12, rfl⟩ := Subsections.cons_iff.mp h_11
    obtain ⟨_, _, _, _, rfl, g_13, h_13, rfl⟩ := Subsections.cons_iff.mp h_12
    obtain ⟨rfl, rfl⟩ := Subsections.nil_iff.mp h_13
    exact .mk g g_0 g_1 g_2 g_3 g_4 g_5 g_6 g_7 g_8 g_9 g_10 g_11 g_12 g_13

/-- spec 016 FR17: a name section is a custom section, which gives a module nothing: "Such sections or annotations do not contribute to, or otherwise affect, the WebAssembly semantics, and may be ignored by an
implementation." -/
theorem names_are_custom {bs : List Byte} {n : NameSection} (h : Bnamesec bs n) : Spec.Bcustomsec bs := by
  rw [Binary.customsec_iff]
  obtain ⟨g, d, long⟩ := h
  obtain ⟨bs_1, bs_2, rfl, name, _⟩ := namedata_iff.mp d
  exact .inr ⟨_, rfl, _, _, _, _, _, rfl, g, name, long⟩

/-- The contents of a custom section whose name is "name": that name, and the subsections. -/
def nameData : Reader NameSection := .bind Binary.name fun nm => if nm = "name".toList then subsections parts else .refuse .nameSubsection

/-- spec 016 FR2, FR17: a name section is read exactly where the grammar derives its contents, with what it says. -/
theorem nameData_iff {a : ByteArray} {n : NameSection} : nameData a 0 = .ok n a.size ↔ Bnamedata a.data.toList n := by
  have all : Span a 0 a.data.toList a.size := by
    have size : a.data.toList.length = a.size := rfl
    exact ⟨by rw [← size, List.drop_length, List.append_nil, List.drop_zero], by rw [size]; omega⟩
  rw [namedata_iff]
  unfold nameData Reader.bind
  constructor
  · intro h
    split at h
    · next nm k e =>
      obtain ⟨bs_1, s, g⟩ := (Binary.reads_name a.size a 0 (Nat.zero_le _) (by omega) _ _).mp e
      dsimp only at h
      split at h
      · next is =>
        obtain ⟨_, bs, s', g'⟩ := (reads_subsections parts (by decide) a k (s.le_size (Nat.zero_le _)) _ _).mp h
        exact ⟨bs_1, bs, all.unique (Span.append.mpr ⟨k, s, s'⟩), is ▸ g, g'⟩
      · cases h
    · cases h
  · rintro ⟨bs_1, bs_2, e, g, g'⟩
    rw [e] at all
    obtain ⟨k, s, s'⟩ := Span.append.mp all
    simp only [(Binary.reads_name a.size a 0 (Nat.zero_le _) (by omega) _ _).mpr ⟨_, s, g⟩, ite_true]
    exact (reads_subsections parts (by decide) a k (s.le_size (Nat.zero_le _)) _ _).mpr ⟨rfl, _, s', g'⟩

/-- spec 016 FR17: what `ofBytes` does with the bytes behind a section's size is to read what the grammar of the name section derives. -/
theorem namesec_iff {bs : List Byte} {n : NameSection} :
    Bnamesec bs n ↔ ∃ (size : U32) (bs_1 : List Byte) (a : ByteArray), bs = 0x00 :: (bs_1 ++ a.data.toList) ∧ Spec.Bu32 bs_1 size ∧ size.toNat = a.size ∧ nameData a 0 = .ok n a.size := by
  constructor
  · rintro @⟨bs_1, bs_2, size, _, g, d, long⟩
    exact ⟨size, bs_1, ⟨bs_2.toArray⟩, by simp, g, by simpa [ByteArray.size] using long, nameData_iff.mpr (by simpa using d)⟩
  · rintro ⟨size, bs_1, a, rfl, g, long, e⟩
    exact .mk g (nameData_iff.mp e) long

/-- Nothing is left behind the subsections. -/
theorem nameData_end {a : ByteArray} {n : NameSection} {j : Nat} (h : nameData a 0 = .ok n j) : j = a.size := by
  unfold nameData Reader.bind at h
  split at h
  · next nm k e =>
    dsimp only at h
    split at h
    · obtain ⟨_, s, _⟩ := (Binary.reads_name a.size a 0 (Nat.zero_le _) (by omega) _ _).mp e
      exact ((reads_subsections parts (by decide) a k (s.le_size (Nat.zero_le _)) _ _).mp h).1
    · cases h
  · cases h

end Wasm.Extended
