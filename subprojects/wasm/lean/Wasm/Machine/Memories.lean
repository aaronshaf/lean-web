import Wasm.Machine.Numeric

/-!
# The instructions on memories and tables

Each says what comes next, and none if the values on the stack are not those that validation promises. A memory is only looked at for its size before it is changed, so the array that is changed is nobody else's
and stays where it is (spec 016 FR11, FR14).
-/

namespace Wasm.Machine

namespace Config

/-- With these values on the stack, the last one first. -/
def put (c : Config) (vs : List Val) : Config := { c with frame := { c.frame with vals := vs } }

/-- The store taken apart before a part of it is changed: so nobody else holds the part, and it is changed in its place. -/
@[inline] def mapMems (c : Config) (g : Array Memory → Array Memory) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, g mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapTables (c : Config) (g : Array Table → Array Table) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, mems, g tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapStructs (c : Config) (g : Array Struct → Array Struct) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, mems, tables, funcs, datas, elems, g structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapArrays (c : Config) (g : Array Arr → Array Arr) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, g arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapGlobals (c : Config) (g : Array GlobalInst → Array GlobalInst) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, g globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def withMem (c : Config) (a : Nat) (f : ByteArray → ByteArray) : Config := c.mapMems (·.modify a fun ⟨type, bytes⟩ => ⟨type, f bytes⟩)

@[inline] def withTable (c : Config) (a : Nat) (f : Array Ref → Array Ref) : Config := c.mapTables (·.modify a fun ⟨type, refs⟩ => ⟨type, f refs⟩)

/-- The address of a memory, and how many bytes it has. -/
def mem? (c : Config) (x : Idx) : Option (Nat × Nat) := do
  let a ← c.frame.home.mems[x.toNat]?
  some (a, (← c.store.mems[a]?).bytes.size)

/-- The address of a table, and how many entries it has. -/
def table? (c : Config) (x : Idx) : Option (Nat × Nat) := do
  let a ← c.frame.home.tables[x.toNat]?
  some (a, (← c.store.tables[a]?).refs.size)

def trap (c : Config) (why : Trap) : Option Next := some (.done c.store (.trap why))

end Config

/-- How many bits a load reads, and how they are extended. -/
def loadBits : (nt : NumType) → Option (LoadOp nt) → Nat × Sx
  | nt, none => (Spec.size nt, .U)
  | .I32, some (op : LoadOp.Inn .I32) => (op.sz.i, op.sx)
  | .I64, some (op : LoadOp.Inn .I64) => (op.sz.i, op.sx)
  | .F32, some op => nomatch op
  | .F64, some op => nomatch op

/-- How many bits a store writes. -/
def storeBits : (nt : NumType) → Option (StoreOp nt) → Nat
  | nt, none => Spec.size nt
  | .I32, some (op : StoreOp.Inn .I32) => op.sz.i
  | .I64, some (op : StoreOp.Inn .I64) => op.sz.i
  | .F32, some op => nomatch op
  | .F64, some op => nomatch op

/-- The number that a load gives, from `n` bytes that are there. -/
def loaded (bytes : ByteArray) (i : Nat) (nt : NumType) (op : Option (LoadOp nt)) : Option (Num_ nt) :=
  let (bits, sx) := loadBits nt op
  match nt with
  | .I32 => some (BitVec.ofNat 32 (extendNat bits 32 sx (natAt bytes i (bits / 8))))
  | .I64 => some (BitVec.ofNat 64 (extendNat bits 64 sx (natAt bytes i (bits / 8))))
  | .F32 => numAt bytes i .F32
  | .F64 => numAt bytes i .F64

/-- How many bytes a load of a vector reads. -/
def vloadBytes {vt : VecType} : Option (VLoadOp vt) → Nat
  | none => 16
  | some (.SHAPE_X sz M _ _) => sz.i * M.i / 8
  | some (.SPLAT sz) | some (.ZERO sz _) => sz.i / 8

/-- Numbers of `bits` bits side by side, the first one lowest. -/
def sideBySide (bits : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => n + 2 ^ bits * sideBySide bits ns

def vloaded {vt : VecType} (bytes : ByteArray) (i : Nat) : Option (VLoadOp vt) → V128
  | none => BitVec.ofNat 128 (natAt bytes i 16)
  | some (.SHAPE_X sz M sx _) => BitVec.ofNat 128 (sideBySide (2 * sz.i) ((List.range M.i).map fun k => extendNat sz.i (2 * sz.i) sx (natAt bytes (i + k * (sz.i / 8)) (sz.i / 8))))
  | some (.SPLAT sz) => BitVec.ofNat 128 (sideBySide sz.i (List.replicate (128 / sz.i) (natAt bytes i (sz.i / 8))))
  | some (.ZERO sz _) => BitVec.ofNat 128 (natAt bytes i (sz.i / 8))

/-- The lane `k` of `bits` bits. -/
def laneOf (bits : Nat) (c : V128) (k : Nat) : Nat := c.toNat / 2 ^ (k * bits) % 2 ^ bits

/-- A growth, which the specification lets fail, too: "growing may fail" (`exec/instructions.rst`). -/
def growth (at_ : AddrType) (old : Nat) (fits : Bool) (failed : Config) (vs : List Val) (grown : Config → Config) : Option Next :=
  let no := failed.put (address at_ (2 ^ Spec.size at_.toNumType - 1) :: vs)
  if fits then some (.ask [(grown failed).put (address at_ old :: vs), no]) else some (.step no)

/-- The instructions on memories. -/
def memory (P : Profile) (i : Instr) (c : Config) : Option Next := do
  match i, c.frame.vals with
  | .LOAD nt op x ao, v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + (loadBits nt op).1 / 8 > size then c.trap .memoryBounds
    else do let n ← loaded (← c.store.mems[a]?).bytes i nt op; some (.step (c.put (.CONST nt n :: vs)))
  | .STORE nt op x ao, w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    let n := storeBits nt op / 8
    if i + n > size then c.trap .memoryBounds
    else do let bits ← bitsOf nt (← num? nt w); some (.step ((c.put vs).withMem a fun bytes => putNat bytes i n bits))
  | .VLOAD _ op x ao, v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + vloadBytes op > size then c.trap .memoryBounds
    else do let w := vloaded (← c.store.mems[a]?).bytes i op; some (.step (c.put (.VCONST .V128 w :: vs)))
  | .VLOAD_LANE _ sz x ao j, .VCONST _ w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + sz.i / 8 > size then c.trap .memoryBounds
    else do
      let n := natAt (← c.store.mems[a]?).bytes i (sz.i / 8)
      let k := j.toNat
      let w := w.toNat - laneOf sz.i w k * 2 ^ (k * sz.i) + n * 2 ^ (k * sz.i)
      some (.step (c.put (.VCONST .V128 (BitVec.ofNat 128 w) :: vs)))
  | .VSTORE _ x ao, .VCONST _ w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + 16 > size then c.trap .memoryBounds else some (.step ((c.put vs).withMem a fun bytes => putNat bytes i 16 w.toNat))
  | .VSTORE_LANE _ sz x ao j, .VCONST _ w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + sz.i / 8 > size then c.trap .memoryBounds else some (.step ((c.put vs).withMem a fun bytes => putNat bytes i (sz.i / 8) (laneOf sz.i w j.toNat)))
  | .MEMORY_SIZE x, vs => do
    let (a, size) ← c.mem? x
    let at_ := (← c.store.mems[a]?).type.addrtype
    some (.step (c.put (address at_ (size / 65536) :: vs)))
  | .MEMORY_GROW x, v :: vs => do
    let (a, size) ← c.mem? x
    let ⟨at_, lim⟩ := (← c.store.mems[a]?).type
    let new := size / 65536 + (← nat? v)
    let fits := new ≤ 2 ^ (Spec.size at_.toNumType - 16) ∧ ¬exceeds new (lim.u64?.map (·.toNat)) ∧ ¬exceeds new P.pages
    growth at_ (size / 65536) fits c vs fun c => c.mapMems (·.modify a fun m => ⟨.PAGE at_ ⟨BitVec.ofNat 64 new, lim.u64?⟩, m.bytes ++ zeros (new * 65536 - size)⟩)
  | .MEMORY_FILL x, n :: w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i ← nat? v
    let n ← nat? n
    let b := UInt8.ofNat (← nat? w)
    if i + n > size then c.trap .memoryBounds else some (.step ((c.put vs).withMem a fun bytes => n.fold (init := bytes) fun k _ bytes => putByte bytes (i + k) b))
  | .MEMORY_COPY x_1 x_2, n :: v_2 :: v_1 :: vs => do
    let (a_1, size_1) ← c.mem? x_1
    let (a_2, size_2) ← c.mem? x_2
    let i_1 ← nat? v_1
    let i_2 ← nat? v_2
    let n ← nat? n
    if i_1 + n > size_1 ∨ i_2 + n > size_2 then c.trap .memoryBounds
    else do let part := (← c.store.mems[a_2]?).bytes.extract i_2 (i_2 + n); some (.step ((c.put vs).withMem a_1 fun bytes => part.copySlice 0 bytes i_1 n))
  | .MEMORY_INIT x y, n :: v_2 :: v_1 :: vs => do
    let (a, size) ← c.mem? x
    let data ← c.store.datas[← c.frame.home.datas[y.toNat]?]?
    let i ← nat? v_1
    let j ← nat? v_2
    let n ← nat? n
    if i + n > size then c.trap .memoryBounds else if j + n > data.size then c.trap .dataBounds else some (.step ((c.put vs).withMem a fun bytes => data.copySlice j bytes i n))
  | .DATA_DROP y, _ => do
    let a ← c.frame.home.datas[y.toNat]?
    some (.step { c with store := { c.store with datas := c.store.datas.set! a ByteArray.empty } })
  | _, _ => none

/-- The instructions on tables. -/
def tables (P : Profile) (i : Instr) (c : Config) : Option Next := do
  match i, c.frame.vals with
  | .TABLE_GET x, v :: vs => do
    let (a, _) ← c.table? x
    match (← c.store.tables[a]?).refs[← nat? v]? with
    | some r => some (.step (c.put (r.toVal :: vs)))
    | none => c.trap .tableBounds
  | .TABLE_SET x, w :: v :: vs => do
    let (a, size) ← c.table? x
    let i ← nat? v
    let r ← ref? w
    if i < size then some (.step ((c.put vs).withTable a (·.set! i r))) else c.trap .tableBounds
  | .TABLE_SIZE x, vs => do
    let (a, size) ← c.table? x
    let at_ := (← c.store.tables[a]?).type.addrtype
    some (.step (c.put (address at_ size :: vs)))
  | .TABLE_GROW x, n :: w :: vs => do
    let (a, size) ← c.table? x
    let ⟨at_, lim, rt⟩ := (← c.store.tables[a]?).type
    let r ← ref? w
    let new := size + (← nat? n)
    let fits := new < 2 ^ Spec.size at_.toNumType ∧ ¬exceeds new (lim.u64?.map (·.toNat)) ∧ ¬exceeds new P.entries
    growth at_ size fits c vs fun c => c.mapTables (·.modify a fun t => ⟨.mk at_ ⟨BitVec.ofNat 64 new, lim.u64?⟩ rt, t.refs ++ Array.replicate (new - size) r⟩)
  | .TABLE_FILL x, n :: w :: v :: vs => do
    let (a, size) ← c.table? x
    let i ← nat? v
    let r ← ref? w
    let n ← nat? n
    if i + n > size then c.trap .tableBounds else some (.step ((c.put vs).withTable a fun refs => n.fold (init := refs) fun k _ refs => refs.set! (i + k) r))
  | .TABLE_COPY x_1 x_2, n :: v_2 :: v_1 :: vs => do
    let (a_1, size_1) ← c.table? x_1
    let (a_2, size_2) ← c.table? x_2
    let i_1 ← nat? v_1
    let i_2 ← nat? v_2
    let n ← nat? n
    if i_1 + n > size_1 ∨ i_2 + n > size_2 then c.trap .tableBounds
    else do let part := (← c.store.tables[a_2]?).refs.extract i_2 (i_2 + n); some (.step ((c.put vs).withTable a_1 (write part i_1)))
  | .TABLE_INIT x y, n :: v_2 :: v_1 :: vs => do
    let (a, size) ← c.table? x
    let elem ← c.store.elems[← c.frame.home.elems[y.toNat]?]?
    let i ← nat? v_1
    let j ← nat? v_2
    let n ← nat? n
    if i + n > size then c.trap .tableBounds else if j + n > elem.size then c.trap .elemBounds else some (.step ((c.put vs).withTable a (write (elem.extract j (j + n)) i)))
  | .ELEM_DROP y, _ => do
    let a ← c.frame.home.elems[y.toNat]?
    some (.step { c with store := { c.store with elems := c.store.elems.set! a #[] } })
  | _, _ => none
where
  /-- The entries of `part`, from the place `i` on. -/
  write (part : Array Ref) (i : Nat) (refs : Array Ref) : Array Ref := (part.foldl (init := (refs, i)) fun (refs, i) r => (refs.set! i r, i + 1)).1

end Wasm.Machine
