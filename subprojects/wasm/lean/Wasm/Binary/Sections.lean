import Wasm.Binary.Segments

/-!
# The sections of a module

Every section but the custom ones can be there once, in a certain order, and custom ones stand anywhere between them. The grammar gives a string that
has custom sections beside a missing section in more than one way. `Sections` says the same with one choice for each byte that a section begins with, and
the reader goes by that (spec 016 FR2).
-/

namespace Wasm.Binary

/-- What the sections of a module have. A section that is missing has nothing. -/
structure Contents where
  types : List TypeDef := []
  imports : List Import := []
  typeidxs : List TypeIdx := []
  tables : List Table := []
  mems : List Mem := []
  tags : List Tag := []
  globals : List Global := []
  exports : List Export := []
  start? : Option Start := none
  elems : List Elem := []
  count? : Option U32 := none
  codes : List Written := []
  datas : List Data := []

/-- A section: its number, what it has, and where that goes. -/
structure Part where
  id : Byte
  {α : Type}
  body : Reading (List α)
  put : List α → Contents → Contents

/-- The import section: of release 3.0, or the one in which one entry can have several imports. -/
def importPart (compact : Bool) : Part :=
  if compact then ⟨2, Blist Bimports, fun v c => { c with imports := Spec.concat_ v }⟩ else ⟨2, Blist Bimport, fun v c => { c with imports := v }⟩

/-- The sections in the order of `Bmodule`. -/
def parts (compact : Bool := false) : List Part :=
  [⟨1, Blist Btype, fun v c => { c with types := v }⟩,
    importPart compact,
    ⟨3, Blist Btypeidx, fun v c => { c with typeidxs := v }⟩,
    ⟨4, Blist Btable, fun v c => { c with tables := v }⟩,
    ⟨5, Blist Bmem, fun v c => { c with mems := v }⟩,
    ⟨13, Blist Btag, fun v c => { c with tags := v }⟩,
    ⟨6, Blist Bglobal, fun v c => { c with globals := v }⟩,
    ⟨7, Blist Bexport, fun v c => { c with exports := v }⟩,
    ⟨8, Bstart, fun v c => { c with start? := v.head? }⟩,
    ⟨9, Blist Belem, fun v c => { c with elems := v }⟩,
    ⟨12, Bdatacnt, fun v c => { c with count? := v.head? }⟩,
    ⟨10, Blist (sized written), fun v c => { c with codes := v }⟩,
    ⟨11, Blist Bdata, fun v c => { c with datas := v }⟩]

/-! ## One section -/

/-- A section is missing, or it is its number, its size and what it has. -/
theorem section_iff {α : Type} {r : Reading (List α)} {N : Byte} {bs : List Byte} {v : List α} :
    Spec.Bsection_ r.derives N.toNat bs v ↔ (bs = [] ∧ v = []) ∨ ∃ rest, bs = N :: rest ∧ (sized r).derives rest v := by
  constructor
  · rintro (⟨is, ⟨b⟩, g_1, g_2, long⟩ | _)
    · have := Byte.mk?_eq_some.mp is
      exact .inr ⟨_, by rw [UInt8.toNat_inj.mp this, List.append_assoc]; rfl, _, _, _, rfl, g_1, g_2, long.symm⟩
    · exact .inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨_, rfl, _, _, _, rfl, g_1, g_2, long⟩)
    · exact .mk
    · exact .X (Byte.mk?_eq_some.mpr rfl) .mk g_1 g_2 long.symm

/-- A custom section behind its number: its size, a name, and any bytes. -/
def CustomBody (bs : List Byte) : Prop :=
  ∃ (len : U32) (bs_1 bs_2 bs_3 : List Byte) (nm : Name), bs = bs_1 ++ (bs_2 ++ bs_3) ∧ Spec.Bu32 bs_1 len ∧ Spec.Bname bs_2 nm ∧ len.toNat = (bs_2 ++ bs_3).length

theorem customsec_iff {bs : List Byte} : Spec.Bcustomsec bs ↔ bs = [] ∨ ∃ rest, bs = 0x00 :: rest ∧ CustomBody rest := by
  constructor
  · intro h
    obtain ⟨vs, h⟩ : ∃ vs : List Unit, Spec.Bsection_ Spec.Bcustom 0 bs vs := by cases h with | mk h => exact ⟨_, h⟩
    cases h with
    | mk => exact .inl rfl
    | @X _ len c b bs_1 bs_2 is g g_1 g_2 long =>
      cases g
      have zero : c = 0x00 := UInt8.toNat_inj.mp (Byte.mk?_eq_some.mp is)
      obtain ⟨g_2, same, each⟩ := g_2
      exact .inr ⟨_, by rw [zero, List.append_assoc]; rfl, len, _, _, _, _, rfl, g_1, g_2, long⟩
  · rintro (rfl | ⟨_, rfl, len, bs_1, bs_2, bs_3, nm, rfl, g_1, g_2, long⟩)
    · exact .mk .mk
    · have g := Spec.Bcustom.mk (bytes := bs_3) (bs_1s := bs_3.map fun b => [b]) g_2 (by simp) fun x y h => by
        have : ∀ bs : List Byte, (x, y) ∈ List.zip (bs.map fun b => [b]) bs → x = [y] := by
          intro bs
          induction bs with
          | nil => nofun
          | cons b bs ih =>
            rw [List.map_cons, List.zip_cons_cons, List.mem_cons]
            rintro (h | h)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
            · exact ih h
        rw [this _ h]; exact .mk
      rw [flatten_bytes] at g
      exact .mk (.X (c := 0x00) (Byte.mk?_eq_some.mpr rfl) .mk g_1 g long)

/-- The reader of what `CustomBody` says. The bytes behind the name are passed over. -/
def customBody : Reader Unit := fun a i =>
  match u32 a i with
  | .ok k j =>
    if a.size < j + k.toNat then .fail .lengthOutOfBounds j
    else match name a j with
      | .ok _ l => if l ≤ j + k.toNat then .ok () (j + k.toNat) else .fail .sectionEnd (j + k.toNat)
      | .fail why place => .fail (if why = .unexpectedEnd then .sectionEnd else why) place
  | .fail why place => .fail why place

theorem reads_customBody (n : Nat) : Reads n customBody fun bs _ => CustomBody bs := by
  intro a i hi low v j
  unfold customBody
  constructor
  · intro h
    split at h
    · next k m e =>
      obtain ⟨bs_1, s_1, g_1⟩ := (reads_u32 n a i hi low _ _).mp e
      split at h
      · cases h
      · next inside =>
        have := s_1.le
        split at h
        · next nm l e =>
          obtain ⟨bs_2, s_2, g_2⟩ := (reads_name n a m (s_1.le_size hi) (by omega) _ _).mp e
          split at h
          · next small =>
            obtain ⟨_, rfl⟩ := Read.ok.inj h
            have s_3 := Span.extract (a := a) (i := l) (n := m + k.toNat - l) (by omega)
            rw [show l + (m + k.toNat - l) = m + k.toNat by omega] at s_3
            exact ⟨_, Span.append.mpr ⟨m, s_1, Span.append.mpr ⟨l, s_2, s_3⟩⟩, k, _, _, _, nm, rfl, g_1, g_2,
              by have := s_2.2; have := s_3.2; rw [List.length_append]; omega⟩
          · cases h
        · cases h
    · cases h
  · rintro ⟨_, s, k, bs_1, bs_2, bs_3, nm, rfl, g_1, g_2, long⟩
    obtain ⟨m, s_1, s⟩ := Span.append.mp s
    have size := s.le_size (s_1.le_size hi)
    have place := s.2
    rw [← long] at place
    obtain ⟨l, s_2, s_3⟩ := Span.append.mp s
    have := s_1.le
    have := s_3.le
    simp only [(reads_u32 n a i hi low _ _).mpr ⟨_, s_1, g_1⟩]
    rw [ite_eq_right (by omega)]
    simp only [(reads_name n a m (s_1.le_size hi) (by omega) _ _).mpr ⟨_, s_2, g_2⟩]
    rw [ite_eq_left (by omega), place]

/-! ## All of them -/

/-- The sections of a module, from one part on. -/
inductive Sections : List Part → List Byte → Contents → Prop where
  | done : Sections [] [] {}
  | custom {ps : List Part} {c bs : List Byte} {m : Contents} : CustomBody c → Sections ps bs m → Sections ps (0x00 :: (c ++ bs)) m
  | missing {p : Part} {ps : List Part} {bs : List Byte} {m : Contents} : Sections ps bs m → Sections (p :: ps) bs (p.put [] m)
  | there {p : Part} {ps : List Part} {bs_1 bs : List Byte} {v : List p.α} {m : Contents} :
      (sized p.body).derives bs_1 v → Sections ps bs m → Sections (p :: ps) (p.id :: (bs_1 ++ bs)) (p.put v m)

theorem Sections.customs {ps : List Part} {cs : List (List Byte)} {bs : List Byte} {m : Contents} (h : ∀ c ∈ cs, Spec.Bcustomsec c)
    (s : Sections ps bs m) : Sections ps (cs.flatten ++ bs) m := by
  induction cs with
  | nil => exact s
  | cons c cs ih =>
    rw [List.flatten_cons, List.append_assoc]
    rcases customsec_iff.mp (h c (by simp)) with rfl | ⟨rest, rfl, g⟩
    · exact ih fun c hc => h c (by simp [hc])
    · exact .custom g (ih fun c hc => h c (by simp [hc]))

theorem Sections.part {p : Part} {ps : List Part} {bs_1 bs : List Byte} {v : List p.α} {m : Contents}
    (h : Spec.Bsection_ p.body.derives p.id.toNat bs_1 v) (s : Sections ps bs m) : Sections (p :: ps) (bs_1 ++ bs) (p.put v m) := by
  rcases section_iff.mp h with ⟨rfl, rfl⟩ | ⟨rest, rfl, g⟩
  · exact .missing s
  · exact .there g s

/-- What the grammar has for a part: custom sections, and then the section or nothing. -/
theorem Sections.cons_inv {p : Part} {ps : List Part} {bs : List Byte} {m : Contents} (h : Sections (p :: ps) bs m) :
    ∃ (cs : List (List Byte)) (bs_1 bs_2 : List Byte) (v : List p.α) (m' : Contents), (∀ c ∈ cs, Spec.Bcustomsec c) ∧ bs = cs.flatten ++ (bs_1 ++ bs_2) ∧
      Spec.Bsection_ p.body.derives p.id.toNat bs_1 v ∧ Sections ps bs_2 m' ∧ m = p.put v m' := by
  generalize e : p :: ps = qs at h
  induction h with
  | done => cases e
  | custom g _ ih =>
    obtain ⟨cs, bs_1, bs_2, v, m', h, rfl, s, rest, rfl⟩ := ih e
    refine ⟨(0x00 :: _) :: cs, bs_1, bs_2, v, m', ?_, by rw [List.flatten_cons, List.append_assoc]; rfl, s, rest, rfl⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact customsec_iff.mpr (.inr ⟨_, rfl, g⟩)
    · exact h c hc
  | missing s => cases e; exact ⟨[], [], _, [], _, nofun, rfl, .mk, s, rfl⟩
  | there g s => cases e; exact ⟨[], _, _, _, _, nofun, rfl, section_iff.mpr (.inr ⟨_, rfl, g⟩), s, rfl⟩

theorem Sections.nil_inv {bs : List Byte} {m : Contents} (h : Sections [] bs m) : ∃ cs : List (List Byte), (∀ c ∈ cs, Spec.Bcustomsec c) ∧ bs = cs.flatten ∧ m = {} := by
  generalize e : [] = qs at h
  induction h with
  | done => exact ⟨[], nofun, rfl, rfl⟩
  | custom g _ ih =>
    obtain ⟨cs, h, rfl, rfl⟩ := ih e
    refine ⟨(0x00 :: _) :: cs, ?_, by rw [List.flatten_cons]; rfl, rfl⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact customsec_iff.mpr (.inr ⟨_, rfl, g⟩)
    · exact h c hc
  | missing => cases e
  | there => cases e

/-! ## Reading them -/

/-- Nothing for all parts that are left. -/
def noMore (ps : List Part) : Contents := ps.foldr (fun p c => p.put [] c) {}

/-- The part with this number, with what is put for the missing ones before it, and the parts behind it. -/
def next (b : Byte) : List Part → Option ((Contents → Contents) × Part × List Part)
  | [] => none
  | p :: ps => if p.id == b then some (id, p, ps) else (next b ps).map fun (f, q, qs) => (fun c => p.put [] (f c), q, qs)

/-- What is wrong with the number of a section that cannot stand there. -/
def noSection (b : Byte) : Malformed := if parts.any (·.id == b) then .contentAfterLastSection else .sectionId

/-- The grammar of the import section. -/
def Imports (compact : Bool) : List Byte → List Import → Prop := if compact then Spec.Bcompactimportsec else Spec.Bimportsec

theorem importPart_id (compact : Bool) : (importPart compact).id = 2 := by cases compact <;> rfl

theorem import_section {compact : Bool} {bs : List Byte} {ims : List Import} :
    Imports compact bs ims ↔
      ∃ v, Spec.Bsection_ (importPart compact).body.derives (importPart compact).id.toNat bs v ∧ ∀ c, (importPart compact).put v c = { c with imports := ims } := by
  cases compact with
  | false =>
    constructor
    · rintro ⟨g⟩; exact ⟨_, g, fun _ => rfl⟩
    · rintro ⟨v, g, e⟩
      obtain rfl : v = ims := congrArg Contents.imports (e {})
      exact .mk g
  | true =>
    constructor
    · rintro ⟨g⟩; exact ⟨_, g, fun _ => rfl⟩
    · rintro ⟨v, g, e⟩
      obtain rfl : Spec.concat_ v = ims := congrArg Contents.imports (e {})
      exact .mk g

/-- The sections up to the end of the bytes, of which at most `n` are left. Custom ones take no frame of the stack. -/
def sections : (n : Nat) → List Part → Reader Contents
  | 0, ps => fun _ i => .ok (noMore ps) i
  | n + 1, ps => fun a i =>
    if h : i < a.size then
      if a[i] == 0x00 then
        match customBody a (i + 1) with
        | .ok _ j => sections n ps a j
        | .fail why place => .fail why place
      else match next a[i] ps with
        | some (f, p, qs) => match (sized p.body).read a (i + 1) with
          | .ok v j => match sections n qs a j with
            | .ok c k => .ok (f (p.put v c)) k
            | .fail why place => .fail why place
          | .fail why place => .fail why place
        | none => .fail (noSection a[i]) i
    else .ok (noMore ps) i

/-- No two parts have the same number, and none has that of custom sections. -/
def Distinct (ps : List Part) : Prop := (∀ p ∈ ps, p.id ≠ 0x00) ∧ (ps.map (·.id)).Nodup

theorem next_there {b : Byte} {ps qs : List Part} {f : Contents → Contents} {p : Part} (h : next b ps = some (f, p, qs)) :
    p.id = b ∧ p ∈ ps ∧ (∀ q ∈ qs, q ∈ ps) ∧ (qs.map (·.id)).Sublist (ps.map (·.id)) ∧
      ∀ {bs_1 bs : List Byte} {v : List p.α} {m : Contents}, (sized p.body).derives bs_1 v → Sections qs bs m → Sections ps (b :: (bs_1 ++ bs)) (f (p.put v m)) := by
  induction ps generalizing f with
  | nil => cases h
  | cons q ps ih =>
    unfold next at h
    split at h
    · next e =>
      have e : q.id = b := by simpa using e
      cases h
      exact ⟨e, by simp, fun q hq => by simp [hq], by simp, fun g s => e ▸ .there g s⟩
    · obtain ⟨⟨f', p', qs'⟩, h, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨is, there, all, sub, sound⟩ := ih h
      exact ⟨is, by simp [there], fun q hq => by simp [all q hq], by simpa using sub.cons _, fun g s => .missing (sound g s)⟩

theorem Sections.empty_iff {ps : List Part} {m : Contents} : Sections ps [] m ↔ m = noMore ps := by
  constructor
  · intro h
    generalize e : ([] : List Byte) = bs at h
    induction h with
    | done => rfl
    | custom | there => cases e
    | missing _ ih => rw [ih e]; rfl
  · rintro rfl
    induction ps with
    | nil => exact .done
    | cons p ps ih => exact .missing ih

/-- The first byte says what stands there. -/
theorem Sections.first {ps : List Part} {b : Byte} {bs : List Byte} {m : Contents} (h : Sections ps (b :: bs) m) (d : Distinct ps) :
    (b = 0x00 ∧ ∃ c bs', bs = c ++ bs' ∧ CustomBody c ∧ Sections ps bs' m) ∨
      b ≠ 0x00 ∧ ∃ f p qs bs_1 bs' v m', next b ps = some (f, p, qs) ∧ bs = bs_1 ++ bs' ∧ (sized p.body).derives bs_1 v ∧ Sections qs bs' m' ∧ m = f (p.put v m') := by
  generalize e : b :: bs = all at h
  induction h with
  | done => cases e
  | custom g s => cases e; exact .inl ⟨rfl, _, _, rfl, g, s⟩
  | @missing p ps _ _ others ih =>
    rcases ih ⟨fun q hq => d.1 q (by simp [hq]), (List.nodup_cons.mp (by simpa using d.2)).2⟩ e with ⟨rfl, c, bs', rfl, g, s⟩ | ⟨no, f, q, qs, bs_1, bs', v, m', h, rfl, g, s, rfl⟩
    · exact .inl ⟨rfl, c, bs', rfl, g, .missing s⟩
    · refine .inr ⟨no, fun c => p.put [] (f c), q, qs, bs_1, bs', v, m', ?_, rfl, g, s, rfl⟩
      obtain ⟨is, there, _⟩ := next_there h
      have other : p.id ≠ b := by
        intro e
        have alone : p.id ∉ ps.map (·.id) := (List.nodup_cons.mp (show (p.id :: ps.map (·.id)).Nodup from d.2)).1
        exact alone (List.mem_map.mpr ⟨q, there, is.trans e.symm⟩)
      unfold next
      rw [ite_eq_right (by simpa using other), h]
      rfl
  | @there p _ _ _ _ _ g s =>
    cases e
    exact .inr ⟨d.1 p (by simp), id, p, _, _, _, _, _, by unfold next; rw [ite_eq_left (by simp)], rfl, g, s, rfl⟩

/-- spec 016 FR2: "the order of the sections, each at most once, their sizes; the custom sections between them". -/
theorem reads_sections : ∀ (n : Nat) (ps : List Part) (_ : Distinct ps) (a : ByteArray) (i : Nat) (_ : i ≤ a.size) (_ : a.size ≤ i + n) (m : Contents) (j : Nat),
    sections n ps a i = .ok m j ↔ j = a.size ∧ ∃ bs, Span a i bs a.size ∧ Sections ps bs m := by
  intro n
  -- At the end there are no more bytes.
  have at_end : ∀ (ps : List Part) (a : ByteArray) (i : Nat) (_ : i = a.size) (m : Contents) (j : Nat),
      (Read.ok (noMore ps) i = .ok m j ↔ j = a.size ∧ ∃ bs, Span a i bs a.size ∧ Sections ps bs m) := by
    intro ps a i e m j
    subst e
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := Read.ok.inj h
      exact ⟨rfl, [], Span.nil.mpr rfl, Sections.empty_iff.mpr rfl⟩
    · rintro ⟨rfl, bs, s, g⟩
      have : bs = [] := by have := s.2; exact List.length_eq_zero_iff.mp (by omega)
      subst this
      rw [Sections.empty_iff.mp g]
  induction n with
  | zero => intro ps _ a i hi low m j; exact at_end ps a i (by omega) m j
  | succ n ih =>
    intro ps d a i hi low m j
    unfold sections
    split
    · next inside =>
      constructor
      · intro h
        split at h
        · next zero =>
          split at h
          · next u k e =>
            obtain ⟨c, s, g⟩ := (reads_customBody n a (i + 1) (by omega) (by omega) _ _).mp e
            have := s.le
            obtain ⟨rfl, bs, s', g'⟩ := (ih ps d a k (s.le_size (by omega)) (by omega) m j).mp h
            refine ⟨rfl, _, Span.cons.mpr ⟨inside, rfl, Span.append.mpr ⟨k, s, s'⟩⟩, ?_⟩
            rw [show a[i] = 0x00 by simpa using zero]
            exact .custom g g'
          · cases h
        · split at h
          · next f p qs found =>
            obtain ⟨_, there, all, sub, sound⟩ := next_there found
            split at h
            · next v k e =>
              obtain ⟨bs_1, s, g⟩ := ((sized p.body).reads n a (i + 1) (by omega) (by omega) _ _).mp e
              have := s.le
              split at h
              · next c l e =>
                obtain ⟨rfl, rfl⟩ := Read.ok.inj h
                obtain ⟨rfl, bs, s', g'⟩ := (ih qs ⟨fun q hq => d.1 q (all q hq), d.2.sublist sub⟩ a k (s.le_size (by omega)) (by omega) c l).mp e
                exact ⟨rfl, _, Span.cons.mpr ⟨inside, rfl, Span.append.mpr ⟨k, s, s'⟩⟩, sound g g'⟩
              · cases h
            · cases h
          · cases h
      · rintro ⟨rfl, bs, s, g⟩
        cases bs with
        | nil => have := Span.nil.mp s; omega
        | cons b bs =>
          obtain ⟨_, rfl, behind⟩ := Span.cons.mp s
          rcases g.first d with ⟨zero, c, bs', rfl, own, g'⟩ | ⟨no, f, p, qs, bs_1, bs', v, m', found, rfl, own, g', rfl⟩
          · obtain ⟨k, s, s'⟩ := Span.append.mp behind
            have := s.le
            rw [ite_eq_left (by simpa using zero)]
            simp only [(reads_customBody n a (i + 1) (by omega) (by omega) () k).mpr ⟨c, s, own⟩]
            exact (ih ps d a k (s.le_size (by omega)) (by omega) m _).mpr ⟨rfl, bs', s', g'⟩
          · obtain ⟨k, s, s'⟩ := Span.append.mp behind
            have := s.le
            obtain ⟨_, _, all, sub, _⟩ := next_there found
            rw [ite_eq_right (by simpa using no)]
            simp only [found, ((sized p.body).reads n a (i + 1) (by omega) (by omega) v k).mpr ⟨bs_1, s, own⟩,
              (ih qs ⟨fun q hq => d.1 q (all q hq), d.2.sublist sub⟩ a k (s.le_size (by omega)) (by omega) m' _).mpr ⟨rfl, bs', s', g'⟩]
    · exact at_end ps a i (by omega) m j

end Wasm.Binary
