import Wasm.Gen.NumericsRelaxed

/-!
Generated from `specification/wasm-latest/3.1-numerics.scalar.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.s33_to_u32 (i : S33) : Option U32 := do
  let n ← Int.toNat? i.toInt
  uN.mk? 32 n

def Spec.bit : Bool → Bit
  | false => BitVec.ofNat 1 0
  | true => BitVec.ofNat 1 1

def Spec.lowbits (N : Nat) (i : Nat) : List Bit :=
  (List.range N).map fun j => Spec.bit (decide (i % 2 ^ (j + 1) ≥ 2 ^ j))

def Spec.reversed : List Bit → List Bit
  | [] => []
  | bit :: bit's => Spec.reversed bit's ++ [bit]
termination_by structural x => x

def Spec.highbits (N : Nat) (i : Nat) : List Bit :=
  Spec.reversed (Spec.lowbits N i)

def Spec.ibits_ (N : Nat) (i : iN N) : List Bit :=
  Spec.highbits N i.toNat

def Spec.fbias (N : Nat) : Option Nat := do
  let n ← Spec.E N
  if 1 ≤ n ∧ 1 ≤ 2 ^ (n - 1) then some (2 ^ (n - 1) - 1)
  else none

def Spec.fmagbits_ : (N : Nat) → FNMag N → Option (List Bit)
  | N, FNMag.NORM m exp h => do
    let n ← Spec.E N
    let n_1 ← Spec.fbias N
    let n_2 ← Int.toNat? (exp + (n_1 : Int))
    let n_3 ← Spec.M N
    some (Spec.highbits n n_2 ++ Spec.highbits n_3 m)
  | N, FNMag.SUBNORM m h => do
    let n ← Spec.E N
    let n_1 ← Spec.M N
    some (List.replicate n (BitVec.ofNat 1 0) ++ Spec.highbits n_1 m)
  | N, FNMag.INF => do
    let n ← Spec.E N
    let n_1 ← Spec.M N
    some (List.replicate n (BitVec.ofNat 1 1) ++ List.replicate n_1 (BitVec.ofNat 1 0))
  | N, FNMag.NAN n h => do
    let n_1 ← Spec.E N
    let n_2 ← Spec.M N
    some (List.replicate n_1 (BitVec.ofNat 1 1) ++ Spec.highbits n_2 n)

def Spec.fbits_ : (N : Nat) → fN N → Option (List Bit)
  | N, fN.POS p => do
    let bits ← Spec.fmagbits_ N p
    some ([BitVec.ofNat 1 0] ++ bits)
  | N, fN.NEG p => do
    let bits ← Spec.fmagbits_ N p
    some ([BitVec.ofNat 1 1] ++ bits)

def Spec.number : List Bit → Nat
  | [] => 0
  | bit :: bit's => bit.toNat * 2 ^ bit's.length + Spec.number bit's
termination_by structural x => x

def Spec.littleendian : List Bit → Option (List Byte)
  | [] => some []
  | bit_1 :: bit_2 :: bit_3 :: bit_4 :: bit_5 :: bit_6 :: bit_7 :: bit_8 :: bit's => do
    let bytes ← Spec.littleendian bit's
    let c ← Byte.mk? (Spec.number [bit_1, bit_2, bit_3, bit_4, bit_5, bit_6, bit_7, bit_8])
    some (bytes ++ [c])
  | _ => none
termination_by structural x => x

def Spec.ibytes_ (N : Nat) (i : iN N) : Option (List Byte) :=
  Spec.littleendian (Spec.ibits_ N i)

def Spec.fbytes_ (N : Nat) (f : fN N) : Option (List Byte) := do
  let bits ← Spec.fbits_ N f
  Spec.littleendian bits

def Spec.nbytes_ : (numtype : NumType) → Num_ numtype → Option (List Byte)
  | NumType.I32, c => Spec.ibytes_ (Spec.size NumType.I32) c
  | NumType.I64, c => Spec.ibytes_ (Spec.size NumType.I64) c
  | NumType.F32, c => Spec.fbytes_ (Spec.size NumType.F32) c
  | NumType.F64, c => Spec.fbytes_ (Spec.size NumType.F64) c

def Spec.vbytes_ (vnn : VecType) (c : Vec_ vnn) : Option (List Byte) :=
  Spec.ibytes_ (Spec.vsize vnn) c

def Spec.zbytes_ : (storagetype : StorageType) → Lit_ storagetype → Option (List Byte)
  | StorageType.I32, c => Spec.ibytes_ (Spec.size NumType.I32) c
  | StorageType.I64, c => Spec.ibytes_ (Spec.size NumType.I64) c
  | StorageType.F32, c => Spec.fbytes_ (Spec.size NumType.F32) c
  | StorageType.F64, c => Spec.fbytes_ (Spec.size NumType.F64) c
  | StorageType.V128, c => Spec.ibytes_ (Spec.vsize VecType.V128) c
  | StorageType.I8, c => Spec.ibytes_ (Spec.psize PackType.I8) c
  | StorageType.I16, c => Spec.ibytes_ (Spec.psize PackType.I16) c
  | _, _ => none

def Spec.cbytes_ : (cnn : Cnn) → Lit_ cnn.toStorageType → Option (List Byte)
  | ConstType.I32, c => Spec.ibytes_ (Spec.size NumType.I32) c
  | ConstType.I64, c => Spec.ibytes_ (Spec.size NumType.I64) c
  | ConstType.F32, c => Spec.fbytes_ (Spec.size NumType.F32) c
  | ConstType.F64, c => Spec.fbytes_ (Spec.size NumType.F64) c
  | ConstType.V128, c => Spec.ibytes_ (Spec.vsize VecType.V128) c

def Spec.inv_ibits_ (N : Nat) (bits : List Bit) : Option (iN N) :=
  if bits.length = N then uN.mk? N (Spec.number bits)
  else none

def Spec.inv_fmagbits_ (N : Nat) (n : Nat) (m : Nat) : Option (FNMag N) := do
  if n = 0 then
    if h : FNMag.SUBNORM_ok N m then some (FNMag.SUBNORM m h)
    else none
  else if ∃ n_1 ∈ Spec.E N, (n : Int) = ((2 ^ n_1 : Nat) : Int) - (1 : Int) ∧ m = 0 then some FNMag.INF
  else if ∃ n_1 ∈ Spec.E N, (n : Int) = ((2 ^ n_1 : Nat) : Int) - (1 : Int) then
    if h : FNMag.NAN_ok N m then some (FNMag.NAN m h)
    else none
  else
    let n_1 ← Spec.fbias N
    if h : FNMag.NORM_ok N m ((n : Int) - (n_1 : Int)) then some (FNMag.NORM m ((n : Int) - (n_1 : Int)) h)
    else none

def Spec.signed_float_ (N : Nat) (bit : Bit) (p : FNMag N) : fN N :=
  if bit.toNat = 0 then fN.POS p
  else fN.NEG p

def Spec.inv_fbits_ : (N : Nat) → List Bit → Option (fN N)
  | N, bit :: bit's => do
    if bit's.length + 1 = N then
      let n ← Spec.E N
      if 0 + n ≤ bit's.length then
        let n_1 ← Spec.M N
        if n + n_1 ≤ bit's.length then
          let fNmag ← Spec.inv_fmagbits_ N (Spec.number ((bit's.drop 0).take n)) (Spec.number ((bit's.drop n).take n_1))
          some (Spec.signed_float_ N bit fNmag)
        else none
      else none
    else none
  | _, _ => none

def Spec.inv_littleendian : List Byte → List Bit
  | [] => []
  | b :: b's => Spec.inv_littleendian b's ++ Spec.highbits 8 b.toNat
termination_by structural x => x

def Spec.inv_ibytes_ (N : Nat) (bs : List Byte) : Option (iN N) :=
  Spec.inv_ibits_ N (Spec.inv_littleendian bs)

def Spec.inv_fbytes_ (N : Nat) (bs : List Byte) : Option (fN N) :=
  Spec.inv_fbits_ N (Spec.inv_littleendian bs)

def Spec.inv_nbytes_ : (numtype : NumType) → List Byte → Option (Num_ numtype)
  | NumType.I32, bs => Spec.inv_ibytes_ (Spec.size NumType.I32) bs
  | NumType.I64, bs => Spec.inv_ibytes_ (Spec.size NumType.I64) bs
  | NumType.F32, bs => Spec.inv_fbytes_ (Spec.size NumType.F32) bs
  | NumType.F64, bs => Spec.inv_fbytes_ (Spec.size NumType.F64) bs

def Spec.inv_vbytes_ (vnn : VecType) (bs : List Byte) : Option (Vec_ vnn) :=
  Spec.inv_ibytes_ (Spec.vsize vnn) bs

def Spec.inv_zbytes_ : (storagetype : StorageType) → List Byte → Option (Lit_ storagetype)
  | StorageType.I32, bs => Spec.inv_ibytes_ (Spec.size NumType.I32) bs
  | StorageType.I64, bs => Spec.inv_ibytes_ (Spec.size NumType.I64) bs
  | StorageType.F32, bs => Spec.inv_fbytes_ (Spec.size NumType.F32) bs
  | StorageType.F64, bs => Spec.inv_fbytes_ (Spec.size NumType.F64) bs
  | StorageType.V128, bs => Spec.inv_ibytes_ (Spec.vsize VecType.V128) bs
  | StorageType.I8, bs => Spec.inv_ibytes_ (Spec.psize PackType.I8) bs
  | StorageType.I16, bs => Spec.inv_ibytes_ (Spec.psize PackType.I16) bs
  | _, _ => none

def Spec.inv_cbytes_ : (cnn : Cnn) → List Byte → Option (Lit_ cnn.toStorageType)
  | ConstType.I32, bs => Spec.inv_ibytes_ (Spec.size NumType.I32) bs
  | ConstType.I64, bs => Spec.inv_ibytes_ (Spec.size NumType.I64) bs
  | ConstType.F32, bs => Spec.inv_fbytes_ (Spec.size NumType.F32) bs
  | ConstType.F64, bs => Spec.inv_fbytes_ (Spec.size NumType.F64) bs
  | ConstType.V128, bs => Spec.inv_ibytes_ (Spec.vsize VecType.V128) bs

example : Rat → Int := Spec.floorz

example : Rat → Option Int := Spec.log2z

example : Rat → Option Nat := Spec.sqrtz

def Spec.pow2 (i : Int) : Option Rat := do
  if i ≥ (0 : Int) then
    let n ← Int.toNat? i
    some ((2 ^ n : Nat) : Rat)
  else
    let n ← Int.toNat? (-i)
    if 2 ^ n ≠ 0 then some ((1 : Rat) / ((2 ^ n : Nat) : Rat))
    else none

def Spec.nearz (q : Rat) : Int :=
  if q - (Spec.floorz q : Rat) < (1 : Rat) / (2 : Rat) then Spec.floorz q
  else if q - (Spec.floorz q : Rat) > (1 : Rat) / (2 : Rat) then Spec.floorz q + (1 : Int)
  else Spec.floorz ((Spec.floorz q : Rat) / (2 : Rat) + (1 : Rat) / (2 : Rat)) * (2 : Int)

def Spec.bitand (bit : Bit) (bit' : Bit) : Bit :=
  if bit.toNat = 1 ∧ bit'.toNat = 1 then BitVec.ofNat 1 1
  else BitVec.ofNat 1 0

def Spec.bitor (bit : Bit) (bit' : Bit) : Bit :=
  if bit.toNat = 0 ∧ bit'.toNat = 0 then BitVec.ofNat 1 0
  else BitVec.ofNat 1 1

def Spec.bitxor (bit : Bit) (bit' : Bit) : Bit :=
  if bit = bit' then BitVec.ofNat 1 0
  else BitVec.ofNat 1 1

def Spec.zeroes : List Bit → Nat
  | [] => 0
  | bit :: bit's =>
    if bit.toNat = 0 then 1 + Spec.zeroes bit's
    else 0
termination_by structural x => x

def Spec.rational : (N : Nat) → FNMag N → Bool
  | N, FNMag.INF => false
  | N, FNMag.NAN n h => false
  | N, p => true

def Spec.fmag_ : (N : Nat) → FNMag N → Option Rat
  | N, FNMag.NORM m exp h => do
    let n ← Spec.M N
    if 2 ^ n ≠ 0 then
      let n_1 ← Spec.pow2 exp
      some (((m : Rat) / ((2 ^ n : Nat) : Rat) + (1 : Rat)) * n_1)
    else none
  | N, FNMag.SUBNORM m h => do
    let n ← Spec.M N
    if 2 ^ n ≠ 0 then
      let n_1 ← Spec.fbias N
      let n_2 ← Spec.pow2 ((1 : Int) - (n_1 : Int))
      some (((m : Rat) / ((2 ^ n : Nat) : Rat)) * n_2)
    else none
  | _, _ => none

def Spec.fval_ : (N : Nat) → fN N → Option Rat
  | N, fN.POS p => Spec.fmag_ N p
  | N, fN.NEG p => do
    let n ← Spec.fmag_ N p
    some (-n)

def Spec.fminus_ : (N : Nat) → fN N → fN N
  | N, fN.POS p => fN.NEG p
  | N, fN.NEG p => fN.POS p

def Spec.fexp_ (N : Nat) (q : Rat) : Option Int := do
  if q > (0 : Rat) ∧ (∃ n ∈ Spec.log2z q, ∃ n_1 ∈ Spec.fbias N, n ≥ (1 : Int) - (n_1 : Int)) then Spec.log2z q
  else
    let n ← Spec.fbias N
    some ((1 : Int) - (n : Int))

def Spec.fround_ (N : Nat) (n : Nat) (exp : Int) : Option (FNMag N) := do
  if ∃ n_1 ∈ Spec.M N, n < 2 ^ n_1 then
    if h : FNMag.SUBNORM_ok N n then some (FNMag.SUBNORM n h)
    else none
  else if ∃ n_1 ∈ Spec.M N, n < 2 ^ (n_1 + 1) ∧ (∃ n_2 ∈ Spec.fbias N, exp ≤ (n_2 : Int)) then
    let n_1 ← Spec.M N
    if 2 ^ n_1 ≤ n then
      if h : FNMag.NORM_ok N (n - 2 ^ n_1) exp then some (FNMag.NORM (n - 2 ^ n_1) exp h)
      else none
    else none
  else if ∃ n_1 ∈ Spec.fbias N, exp < (n_1 : Int) then
    if h : FNMag.NORM_ok N 0 (exp + (1 : Int)) then some (FNMag.NORM 0 (exp + (1 : Int)) h)
    else none
  else some FNMag.INF

def Spec.ieee_ (N : Nat) (q : Rat) : Option (FNMag N) := do
  if q = (0 : Rat) then
    if h : FNMag.SUBNORM_ok N 0 then some (FNMag.SUBNORM 0 h)
    else none
  else
    let n ← Spec.fexp_ N q
    let n_1 ← Spec.M N
    let n_2 ← Spec.pow2 ((n_1 : Int) - n)
    let n_3 ← Int.toNat? (Spec.nearz (q * n_2))
    Spec.fround_ N n_3 n

def Spec.float_ (N : Nat) (q : Rat) : Option (fN N) := do
  if q ≥ (0 : Rat) then
    let fNmag ← Spec.ieee_ N q
    some (fN.POS fNmag)
  else
    let fNmag ← Spec.ieee_ N (-q)
    some (fN.NEG fNmag)

def Spec.fsqrt_scale_ (N : Nat) (q : Rat) : Option Int := do
  let n ← Spec.M N
  let n_1 ← Spec.log2z q
  some (((n + 2 : Nat) : Int) - Spec.floorz ((n_1 : Rat) / (2 : Rat)))

def Spec.fsqrt_near_ (N : Nat) (q : Rat) (i : Int) (n : Nat) : Option Rat := do
  if ∃ n_1 ∈ Spec.pow2 (i * (2 : Int)), ((n * n : Nat) : Rat) = q * n_1 then
    let n_2 ← Spec.pow2 (-i)
    some (n_2 * (n : Rat))
  else
    let n_1 ← Spec.pow2 (-i)
    some (n_1 * ((1 : Rat) / (2 : Rat) + (n : Rat)))

def Spec.fsqrt_float_ (N : Nat) (q : Rat) : Option (fN N) := do
  let n ← Spec.fsqrt_scale_ N q
  let n_1 ← Spec.pow2 (n * (2 : Int))
  let n_2 ← Spec.sqrtz (q * n_1)
  let n_3 ← Spec.fsqrt_near_ N q n n_2
  Spec.float_ N n_3

def Spec.fsamemag__ : (N : Nat) → (N' : Nat) → FNMag N → Option (FNMag N')
  | N, N', FNMag.INF => some FNMag.INF
  | N, N', p => do
    let n ← Spec.fmag_ N p
    Spec.ieee_ N' n

def Spec.fsame__ : (N : Nat) → (N' : Nat) → fN N → Option (fN N')
  | N, N', fN.POS p => do
    let fNmag ← Spec.fsamemag__ N N' p
    some (fN.POS fNmag)
  | N, N', fN.NEG p => do
    let fNmag ← Spec.fsamemag__ N N' p
    some (fN.NEG fNmag)

def Spec.canonical : (N : Nat) → fN N → Option Bool
  | N, fN.POS (FNMag.NAN n h) => do
    let n_1 ← Spec.canon_ N
    some (decide (n = n_1))
  | N, fN.NEG (FNMag.NAN n h) => do
    let n_1 ← Spec.canon_ N
    some (decide (n = n_1))
  | N, f => some true

def Spec.nans_ (P : Choices) (N : Nat) (fs : List (fN N)) : Option (List (fN N)) := do
  if P.ND = true ∧ (∀ f ∈ fs, ∃ b ∈ Spec.canonical N f, b = true) then
    let n ← Spec.canon_ N
    if h : FNMag.NAN_ok N n then some [fN.POS (FNMag.NAN n h), fN.NEG (FNMag.NAN n h)]
    else none
  else if P.ND = true then
    let n ← Spec.canon_ N
    let fs_1 ← (List.range n).mapM fun n => do let n_1 ← Spec.canon_ N; if h : FNMag.NAN_ok N (n_1 + n) then some (fN.POS (FNMag.NAN (n_1 + n) h)) else none
    let fs_2 ← (List.range n).mapM fun n_2 => if h_1 : FNMag.NAN_ok N (n + n_2) then some (fN.NEG (FNMag.NAN (n + n_2) h_1)) else none
    some (fs_1 ++ fs_2)
  else
    let n ← Spec.canon_ N
    if h : FNMag.NAN_ok N n then some [fN.POS (FNMag.NAN n h)]
    else none

def Spec.fma_ (P : Choices) : (N : Nat) → fN N → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2, f_3 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2, f_3]
  | N, fN.NEG (FNMag.NAN n h), f_2, f_3 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2, f_3]
  | N, f_1, fN.POS (FNMag.NAN n h), f_3 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1, f_3]
  | N, f_1, fN.NEG (FNMag.NAN n h), f_3 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1, f_3]
  | N, f_1, f_2, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1, f_2]
  | N, f_1, f_2, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1, f_2]
  | N, fN.POS FNMag.INF, fN.POS (FNMag.SUBNORM 0 h), f_3 => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.NEG (FNMag.SUBNORM 0 h), f_3 => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.NEG (FNMag.SUBNORM 0 h), f_3 => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.POS (FNMag.SUBNORM 0 h), f_3 => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS FNMag.INF, f_3 => Spec.nans_ P N []
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG FNMag.INF, f_3 => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG FNMag.INF, f_3 => Spec.nans_ P N []
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS FNMag.INF, f_3 => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS p_1, fN.POS FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG p_1, fN.NEG FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.POS p_1, fN.NEG FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG p_1, fN.POS FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.POS p_1, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.NEG p_1, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.POS p_1, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.NEG p_1, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1), fN.NEG (FNMag.SUBNORM 0 h_2) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1), fN.POS (FNMag.SUBNORM 0 h_2) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1), fN.POS (FNMag.SUBNORM 0 h_2) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1), fN.NEG (FNMag.SUBNORM 0 h_2) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1), fN.POS (FNMag.SUBNORM 0 h_2) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1), fN.POS (FNMag.SUBNORM 0 h_2) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1), fN.NEG (FNMag.SUBNORM 0 h_2) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1), fN.NEG (FNMag.SUBNORM 0 h_2) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG p_2, fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS p_2, fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS p_1, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG p_1, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF, f_3 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF, f_3 => some [fN.POS FNMag.INF]
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF, f_3 => some [fN.NEG FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF, f_3 => some [fN.NEG FNMag.INF]
  | N, fN.POS p_1, fN.POS FNMag.INF, f_3 => some [fN.POS FNMag.INF]
  | N, fN.NEG p_1, fN.NEG FNMag.INF, f_3 => some [fN.POS FNMag.INF]
  | N, fN.POS p_1, fN.NEG FNMag.INF, f_3 => some [fN.NEG FNMag.INF]
  | N, fN.NEG p_1, fN.POS FNMag.INF, f_3 => some [fN.NEG FNMag.INF]
  | N, fN.POS FNMag.INF, fN.POS p_2, f_3 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.NEG p_2, f_3 => some [fN.POS FNMag.INF]
  | N, fN.POS FNMag.INF, fN.NEG p_2, f_3 => some [fN.NEG FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.POS p_2, f_3 => some [fN.NEG FNMag.INF]
  | N, f_1, f_2, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, f_1, f_2, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, f_1, f_2, f_3 => do
    let n ← Spec.fval_ N f_1
    let n_1 ← Spec.fval_ N f_2
    let n_2 ← Spec.fval_ N f_3
    let f ← Spec.float_ N (n * n_1 + n_2)
    some [f]

def Spec.signed_ (N : Nat) (i : Nat) : Option Int :=
  if 1 ≤ N ∧ i < 2 ^ (N - 1) then some (i : Int)
  else if 1 ≤ N ∧ 2 ^ (N - 1) ≤ i ∧ i < 2 ^ N then some ((i : Int) - ((2 ^ N : Nat) : Int))
  else none

def Spec.inv_signed_ (N : Nat) (i : Int) : Option Nat :=
  if (0 : Int) ≤ i ∧ (1 ≤ N ∧ i < ((2 ^ (N - 1) : Nat) : Int)) then Int.toNat? i
  else if 1 ≤ N ∧ -((2 ^ (N - 1) : Nat) : Int) ≤ i ∧ i < (0 : Int) then Int.toNat? (i + ((2 ^ N : Nat) : Int))
  else none

def Spec.sx : StorageType → Option Sx
  | StorageType.I32 => none
  | StorageType.I64 => none
  | StorageType.F32 => none
  | StorageType.F64 => none
  | StorageType.V128 => none
  | StorageType.REF null?_valtype heaptype_valtype => none
  | StorageType.BOT => none
  | StorageType.I8 => some Sx.S
  | StorageType.I16 => some Sx.S

def Spec.zero : (lanetype : LaneType) → Option (Lane_ lanetype)
  | LaneType.I32 => some (BitVec.ofNat 32 0)
  | LaneType.I64 => some (BitVec.ofNat 64 0)
  | LaneType.I8 => some (BitVec.ofNat 8 0)
  | LaneType.I16 => some (BitVec.ofNat 16 0)
  | LaneType.F32 => Spec.fzero (Spec.size NumType.F32)
  | LaneType.F64 => Spec.fzero (Spec.size NumType.F64)

def Spec.bool : Bool → Nat
  | false => 0
  | true => 1

def Spec.truncz (q : Rat) : Int :=
  if q ≥ (0 : Rat) then Spec.floorz q
  else -Spec.floorz (-q)

def Spec.ceilz (q : Rat) : Int :=
  -Spec.floorz (-q)

def Spec.sat_u_ (N : Nat) (i : Int) : Option Nat :=
  if i < (0 : Int) then some 0
  else if i > ((2 ^ N : Nat) : Int) - (1 : Int) then
    if 1 ≤ 2 ^ N then some (2 ^ N - 1)
    else none
  else Int.toNat? i

def Spec.sat_s_ (N : Nat) (i : Int) : Int :=
  if 1 ≤ N ∧ i < -((2 ^ (N - 1) : Nat) : Int) then -((2 ^ (N - 1) : Nat) : Int)
  else if 1 ≤ N ∧ i > ((2 ^ (N - 1) : Nat) : Int) - (1 : Int) then ((2 ^ (N - 1) : Nat) : Int) - (1 : Int)
  else i

def Spec.ineg_ (N : Nat) (i_1 : iN N) : Option (iN N) := do
  let n ← Int.toNat? (Int.tmod (((2 ^ N : Nat) : Int) - (i_1.toNat : Int)) ((2 ^ N : Nat) : Int))
  uN.mk? N n

def Spec.iabs_ (N : Nat) (i_1 : iN N) : Option (iN N) :=
  if ∃ n ∈ Spec.signed_ N i_1.toNat, n ≥ (0 : Int) then some i_1
  else Spec.ineg_ N i_1

def Spec.iclz_ (N : Nat) (i : iN N) : Option (iN N) :=
  uN.mk? N (Spec.zeroes (Spec.highbits N i.toNat))

def Spec.ictz_ (N : Nat) (i : iN N) : Option (iN N) :=
  uN.mk? N (Spec.zeroes (Spec.lowbits N i.toNat))

def Spec.ipopcnt_ (N : Nat) (i : iN N) : Option (iN N) :=
  uN.mk? N (Spec.sum ((Spec.highbits N i.toNat).map fun bit => bit.toNat))

def Spec.iextend_ : (N : Nat) → Nat → Sx → iN N → Option (iN N)
  | N, K, Sx.U, i => uN.mk? N (i.toNat % 2 ^ K)
  | N, K, Sx.S, i => do
    let n ← Spec.signed_ K (i.toNat % 2 ^ K)
    let n_1 ← Spec.inv_signed_ N n
    uN.mk? N n_1

def Spec.iadd_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : iN N :=
  BitVec.ofNat N (i_1.toNat + i_2.toNat)

def Spec.isub_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) := do
  let n ← Int.toNat? (Int.tmod (((2 ^ N + i_1.toNat : Nat) : Int) - (i_2.toNat : Int)) ((2 ^ N : Nat) : Int))
  uN.mk? N n

def Spec.imul_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : iN N :=
  BitVec.ofNat N (i_1.toNat * i_2.toNat)

def Spec.idiv_ : (N : Nat) → Sx → iN N → iN N → Option (Option (iN N))
  | N, Sx.U, i_1, i => do
    if i.toNat = 0 then some none
    else if i.toNat ≠ 0 then
      let n ← Int.toNat? (Spec.truncz ((i_1.toNat : Rat) / (i.toNat : Rat)))
      let c ← uN.mk? N n
      some (some c)
    else none
  | N, Sx.S, i_1, i => do
    if i.toNat = 0 then some none
    else if ∃ n ∈ Spec.signed_ N i_1.toNat, ∃ n_1 ∈ Spec.signed_ N i.toNat, n_1 ≠ 0 ∧ (1 ≤ N ∧ (n : Rat) / (n_1 : Rat) = ((2 ^ (N - 1) : Nat) : Rat)) then some none
    else
      let n ← Spec.signed_ N i_1.toNat
      let n_1 ← Spec.signed_ N i.toNat
      if n_1 ≠ 0 then
        let n_2 ← Spec.inv_signed_ N (Spec.truncz ((n : Rat) / (n_1 : Rat)))
        let c ← uN.mk? N n_2
        some (some c)
      else none

def Spec.irem_ : (N : Nat) → Sx → iN N → iN N → Option (Option (iN N))
  | N, Sx.U, i_1, i => do
    if i.toNat = 0 then some none
    else if i.toNat ≠ 0 then
      let n ← Int.toNat? ((i_1.toNat : Int) - (i.toNat : Int) * Spec.truncz ((i_1.toNat : Rat) / (i.toNat : Rat)))
      let c ← uN.mk? N n
      some (some c)
    else none
  | N, Sx.S, i_1, i => do
    if i.toNat = 0 then some none
    else
      let n ← Spec.signed_ N i_1.toNat
      let n_1 ← Spec.signed_ N i.toNat
      if n_1 ≠ 0 then
        let n_2 ← Spec.inv_signed_ N (n - n_1 * Spec.truncz ((n : Rat) / (n_1 : Rat)))
        let c ← uN.mk? N n_2
        some (some c)
      else none

def Spec.imin_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 =>
    if i_1.toNat ≤ i_2.toNat then some i_1
    else if i_1.toNat > i_2.toNat then some i_2
    else none
  | N, Sx.S, i_1, i_2 =>
    if ∃ n ∈ Spec.signed_ N i_1.toNat, ∃ n_1 ∈ Spec.signed_ N i_2.toNat, n ≤ n_1 then some i_1
    else some i_2

def Spec.imax_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 =>
    if i_1.toNat ≥ i_2.toNat then some i_1
    else if i_1.toNat < i_2.toNat then some i_2
    else none
  | N, Sx.S, i_1, i_2 =>
    if ∃ n ∈ Spec.signed_ N i_1.toNat, ∃ n_1 ∈ Spec.signed_ N i_2.toNat, n ≥ n_1 then some i_1
    else some i_2

def Spec.iadd_sat_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 => do
    let n ← Spec.sat_u_ N ((i_1.toNat + i_2.toNat : Nat) : Int)
    uN.mk? N n
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    let n_2 ← Spec.inv_signed_ N (Spec.sat_s_ N (n + n_1))
    uN.mk? N n_2

def Spec.isub_sat_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 => do
    let n ← Spec.sat_u_ N ((i_1.toNat : Int) - (i_2.toNat : Int))
    uN.mk? N n
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    let n_2 ← Spec.inv_signed_ N (Spec.sat_s_ N (n - n_1))
    uN.mk? N n_2

def Spec.ishr_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 =>
    if N ≠ 0 ∧ i_2.toNat % N ≤ N then
      let v := Spec.ibits_ N i_1
      if (N : Int) - ((i_2.toNat % N : Nat) : Int) = ((v.take (N - i_2.toNat % N)).length : Int) ∧ (v.drop (N - i_2.toNat % N)).length = i_2.toNat % N then
        if (v.take (N - i_2.toNat % N)).length = N - i_2.toNat % N then Spec.inv_ibits_ N (List.replicate (i_2.toNat % N) (BitVec.ofNat 1 0) ++ v.take (N - i_2.toNat % N))
        else none
      else none
    else none
  | N, Sx.S, i_1, i_2 => do
    if N ≠ 0 then
      let n ← Int.toNat? ((1 : Int) + (((N : Int) - ((i_2.toNat % N : Nat) : Int)) - (1 : Int)))
      let v := Spec.ibits_ N i_1
      let (bit_0 :: bit_1s) := v.take n | none
      if ((N : Int) - ((i_2.toNat % N : Nat) : Int)) - (1 : Int) = (bit_1s.length : Int) ∧ (v.drop n).length = i_2.toNat % N then
        let n_1 ← Int.toNat? (((N : Int) - ((i_2.toNat % N : Nat) : Int)) - (1 : Int))
        if bit_1s.length = n_1 then Spec.inv_ibits_ N (List.replicate (i_2.toNat % N + 1) bit_0 ++ bit_1s)
        else none
      else none
    else none

def Spec.iq15mulr_sat_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    let n_2 ← Spec.inv_signed_ (2 * N) (n * n_1 + ((2 ^ 14 : Nat) : Int))
    let c ← uN.mk? (2 * N) n_2
    let c_1 ← uN.mk? (2 * N) 15
    let i ← Spec.ishr_ (2 * N) Sx.S c c_1
    let n_3 ← Spec.signed_ (2 * N) i.toNat
    let n_4 ← Spec.inv_signed_ N (Spec.sat_s_ N n_3)
    uN.mk? N n_4
  | _, _, _, _ => none

def Spec.irelaxed_q15mulr_ (P : Choices) : (N : Nat) → Sx → iN N → iN N → Option (List (iN N))
  | N, Sx.S, i_1, i_2 => do
    if 1 ≤ N ∧ (∃ n ∈ Spec.inv_signed_ N (-((2 ^ (N - 1) : Nat) : Int)), i_1.toNat = n ∧ i_2.toNat = n) then
      let n ← Spec.inv_signed_ N (-((2 ^ (N - 1) : Nat) : Int))
      if 1 ≤ 2 ^ (N - 1) then
        let c ← uN.mk? N (2 ^ (N - 1) - 1)
        let c_1 ← uN.mk? N n
        let i ← Spec.relaxed2 P P.R_iq15mulr c c_1
        some [i]
      else none
    else
      let i ← Spec.iq15mulr_sat_ N Sx.S i_1 i_2
      some [i]
  | _, _, _, _ => none

def Spec.iavgr_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 => do
    let n ← Int.toNat? (Spec.truncz (((i_1.toNat + i_2.toNat + 1 : Nat) : Rat) / (2 : Rat)))
    uN.mk? N n
  | _, _, _, _ => none

def Spec.inot_ (N : Nat) (i : iN N) : Option (iN N) := do
  if 1 ≤ 2 ^ N then
    let c ← uN.mk? N (2 ^ N - 1)
    if (Spec.ibits_ N i).length = (Spec.ibits_ N c).length then Spec.inv_ibits_ N ((List.zip (Spec.ibits_ N i) (Spec.ibits_ N c)).map fun (bit_1, bit_2) => Spec.bitxor bit_1 bit_2)
    else none
  else none

def Spec.irev_ (N : Nat) (i : iN N) : Option (iN N) := do
  if (Spec.ibits_ N i).length = N then
    let bits ← (List.range N).mapM fun (j : Nat) => do let n ← Int.toNat? (((N : Int) - (1 : Int)) - (j : Int)); (Spec.ibits_ N i)[n]?
    Spec.inv_ibits_ N bits
  else none

def Spec.iand_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) :=
  if (Spec.ibits_ N i_1).length = (Spec.ibits_ N i_2).length then Spec.inv_ibits_ N ((List.zip (Spec.ibits_ N i_1) (Spec.ibits_ N i_2)).map fun (bit_1, bit_2) => Spec.bitand bit_1 bit_2)
  else none

def Spec.iandnot_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) := do
  let i ← Spec.inot_ N i_2
  Spec.iand_ N i_1 i

def Spec.ior_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) :=
  if (Spec.ibits_ N i_1).length = (Spec.ibits_ N i_2).length then Spec.inv_ibits_ N ((List.zip (Spec.ibits_ N i_1) (Spec.ibits_ N i_2)).map fun (bit_1, bit_2) => Spec.bitor bit_1 bit_2)
  else none

def Spec.ixor_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) :=
  if (Spec.ibits_ N i_1).length = (Spec.ibits_ N i_2).length then Spec.inv_ibits_ N ((List.zip (Spec.ibits_ N i_1) (Spec.ibits_ N i_2)).map fun (bit_1, bit_2) => Spec.bitxor bit_1 bit_2)
  else none

def Spec.ishl_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) :=
  if N ≠ 0 then
    let v := Spec.ibits_ N i_1
    if (v.take (i_2.toNat % N)).length = i_2.toNat % N ∧ (N : Int) - ((i_2.toNat % N : Nat) : Int) = ((v.drop (i_2.toNat % N)).length : Int) then
      if i_2.toNat % N ≤ N ∧ (v.drop (i_2.toNat % N)).length = N - i_2.toNat % N then Spec.inv_ibits_ N (v.drop (i_2.toNat % N) ++ List.replicate (i_2.toNat % N) (BitVec.ofNat 1 0))
      else none
    else none
  else none

def Spec.irotl_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) :=
  if N ≠ 0 then
    let v := Spec.ibits_ N i_1
    if (v.take (i_2.toNat % N)).length = i_2.toNat % N ∧ (N : Int) - ((i_2.toNat % N : Nat) : Int) = ((v.drop (i_2.toNat % N)).length : Int) then
      if i_2.toNat % N ≤ N ∧ (v.drop (i_2.toNat % N)).length = N - i_2.toNat % N then Spec.inv_ibits_ N (v.drop (i_2.toNat % N) ++ v.take (i_2.toNat % N))
      else none
    else none
  else none

def Spec.irotr_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) :=
  if N ≠ 0 ∧ i_2.toNat % N ≤ N then
    let v := Spec.ibits_ N i_1
    if (N : Int) - ((i_2.toNat % N : Nat) : Int) = ((v.take (N - i_2.toNat % N)).length : Int) ∧ (v.drop (N - i_2.toNat % N)).length = i_2.toNat % N then
      if (v.take (N - i_2.toNat % N)).length = N - i_2.toNat % N then Spec.inv_ibits_ N (v.drop (N - i_2.toNat % N) ++ v.take (N - i_2.toNat % N))
      else none
    else none
  else none

def Spec.ibitselect_ (N : Nat) (i_1 : iN N) (i_2 : iN N) (i_3 : iN N) : Option (iN N) := do
  let i ← Spec.iand_ N i_1 i_3
  let i_4 ← Spec.inot_ N i_3
  let i_5 ← Spec.iand_ N i_2 i_4
  Spec.ior_ N i i_5

def Spec.extend__ : (N : Nat) → (N' : Nat) → Sx → iN N → Option (iN N')
  | N, N', Sx.U, i => uN.mk? N' i.toNat
  | N, N', Sx.S, i => do
    let n ← Spec.signed_ N i.toNat
    let n_1 ← Spec.inv_signed_ N' n
    uN.mk? N' n_1

def Spec.irelaxed_laneselect_ (P : Choices) (N : Nat) (i_1 : iN N) (i_2 : iN N) (i_3 : iN N) : Option (List (iN N)) := do
  if 1 ≤ N then
    let c ← uN.mk? N (N - 1)
    let i ← Spec.ishr_ N Sx.U i_3 c
    let c_1 ← uN.mk? 1 i.toNat
    let i_4 ← Spec.extend__ 1 N Sx.S c_1
    let i_5 ← Spec.relaxed2 P P.R_laneselect i_3 i_4
    let i_6 ← Spec.ibitselect_ N i_1 i_2 i_5
    some [i_6]
  else none

def Spec.ieqz_ (N : Nat) (i_1 : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat = 0)))

def Spec.inez_ (N : Nat) (i_1 : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat ≠ 0)))

def Spec.ieq_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i_1 = i_2)))

def Spec.ine_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i_1 ≠ i_2)))

def Spec.ilt_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat < i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n < n_1))))

def Spec.igt_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat > i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n > n_1))))

def Spec.ile_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat ≤ i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n ≤ n_1))))

def Spec.ige_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat ≥ i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n ≥ n_1))))

def Spec.fabs_ : (N : Nat) → fN N → List (fN N)
  | N, fN.POS (FNMag.NAN n h) => [fN.POS (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => [fN.POS (FNMag.NAN n h)]
  | N, fN.POS FNMag.INF => [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF => [fN.POS FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS p => [fN.POS p]
  | N, fN.NEG p => [fN.POS p]

def Spec.fneg_ : (N : Nat) → fN N → List (fN N)
  | N, fN.POS (FNMag.NAN n h) => [fN.NEG (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => [fN.POS (FNMag.NAN n h)]
  | N, fN.POS FNMag.INF => [fN.NEG FNMag.INF]
  | N, fN.NEG FNMag.INF => [fN.POS FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS p => [fN.NEG p]
  | N, fN.NEG p => [fN.POS p]

def Spec.fsqrt_ (P : Choices) : (N : Nat) → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h)]
  | N, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG p => Spec.nans_ P N []
  | N, fN.POS p => do
    let n ← Spec.fmag_ N p
    let f ← Spec.fsqrt_float_ N n
    some [f]

def Spec.fceil_ (P : Choices) : (N : Nat) → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h)]
  | N, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG p => do
    if ∃ n ∈ Spec.fmag_ N p, ((-1) : Rat) < -n ∧ -n < (0 : Rat) then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fmag_ N p
      let f ← Spec.float_ N (Spec.ceilz (-n) : Rat)
      some [f]
  | N, fN.POS p => do
    let n ← Spec.fmag_ N p
    let f ← Spec.float_ N (Spec.ceilz n : Rat)
    some [f]

def Spec.ffloor_ (P : Choices) : (N : Nat) → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h)]
  | N, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS p => do
    if ∃ n ∈ Spec.fmag_ N p, (0 : Rat) < n ∧ n < (1 : Rat) then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fmag_ N p
      let f ← Spec.float_ N (Spec.floorz n : Rat)
      some [f]
  | N, fN.NEG p => do
    let n ← Spec.fmag_ N p
    let f ← Spec.float_ N (Spec.floorz (-n) : Rat)
    some [f]

def Spec.ftrunc_ (P : Choices) : (N : Nat) → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h)]
  | N, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS p => do
    if ∃ n ∈ Spec.fmag_ N p, (0 : Rat) < n ∧ n < (1 : Rat) then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fmag_ N p
      let f ← Spec.float_ N (Spec.floorz n : Rat)
      some [f]
  | N, fN.NEG p => do
    if ∃ n ∈ Spec.fmag_ N p, ((-1) : Rat) < -n ∧ -n < (0 : Rat) then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fmag_ N p
      let f ← Spec.float_ N (-Spec.floorz n : Rat)
      some [f]

def Spec.fnearest_ (P : Choices) : (N : Nat) → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h)]
  | N, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h)]
  | N, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS p => do
    if ∃ n ∈ Spec.fmag_ N p, (0 : Rat) < n ∧ n ≤ (1 : Rat) / (2 : Rat) then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fmag_ N p
      let f ← Spec.float_ N (Spec.nearz n : Rat)
      some [f]
  | N, fN.NEG p => do
    if ∃ n ∈ Spec.fmag_ N p, -((1 : Rat) / (2 : Rat)) ≤ -n ∧ -n < (0 : Rat) then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fmag_ N p
      let f ← Spec.float_ N (-Spec.nearz n : Rat)
      some [f]

def Spec.fadd_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1]
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, f_1, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, f_1, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS FNMag.INF, f_2 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, f_2 => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, f_1, fN.POS (FNMag.SUBNORM 0 h) => some [f_1]
  | N, f_1, fN.NEG (FNMag.SUBNORM 0 h) => some [f_1]
  | N, fN.POS (FNMag.SUBNORM 0 h), f_2 => some [f_2]
  | N, fN.NEG (FNMag.SUBNORM 0 h), f_2 => some [f_2]
  | N, fN.POS p, fN.NEG p' => do
    if p = p' then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fval_ N (fN.POS p)
      let n_1 ← Spec.fval_ N (fN.NEG p')
      let f ← Spec.float_ N (n + n_1)
      some [f]
  | N, fN.NEG p, fN.POS p' => do
    if p = p' then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fval_ N (fN.NEG p)
      let n_1 ← Spec.fval_ N (fN.POS p')
      let f ← Spec.float_ N (n + n_1)
      some [f]
  | N, f_1, f_2 => do
    let n ← Spec.fval_ N f_1
    let n_1 ← Spec.fval_ N f_2
    let f ← Spec.float_ N (n + n_1)
    some [f]

def Spec.fsub_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1]
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF => some [fN.NEG FNMag.INF]
  | N, f_1, fN.POS FNMag.INF => some [fN.NEG FNMag.INF]
  | N, f_1, fN.NEG FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.POS FNMag.INF, f_2 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, f_2 => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, f_1, fN.POS (FNMag.SUBNORM 0 h) => some [f_1]
  | N, f_1, fN.NEG (FNMag.SUBNORM 0 h) => some [f_1]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS p_2 => some [fN.NEG p_2]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG p_2 => some [fN.POS p_2]
  | N, fN.POS p, fN.POS p' => do
    if p = p' then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fval_ N (fN.POS p)
      let n_1 ← Spec.fval_ N (fN.POS p')
      let f ← Spec.float_ N (n - n_1)
      some [f]
  | N, fN.NEG p, fN.NEG p' => do
    if p = p' then
      if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
      else none
    else
      let n ← Spec.fval_ N (fN.NEG p)
      let n_1 ← Spec.fval_ N (fN.NEG p')
      let f ← Spec.float_ N (n - n_1)
      some [f]
  | N, f_1, f_2 => do
    let n ← Spec.fval_ N f_1
    let n_1 ← Spec.fval_ N f_2
    let f ← Spec.float_ N (n - n_1)
    some [f]

def Spec.fmul_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1]
  | N, fN.POS FNMag.INF, fN.POS (FNMag.SUBNORM 0 h) => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.NEG (FNMag.SUBNORM 0 h) => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.NEG (FNMag.SUBNORM 0 h) => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.POS (FNMag.SUBNORM 0 h) => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS p_1, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.NEG p_1, fN.NEG FNMag.INF => some [fN.POS FNMag.INF]
  | N, fN.POS p_1, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.NEG p_1, fN.POS FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS FNMag.INF, fN.POS p_2 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.NEG p_2 => some [fN.POS FNMag.INF]
  | N, fN.POS FNMag.INF, fN.NEG p_2 => some [fN.NEG FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.POS p_2 => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS p_2 => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG p_2 => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG p_2 => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS p_2 => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS p_1, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG p_1, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS p_1, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG p_1, fN.POS (FNMag.SUBNORM 0 h) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, f_1, f_2 => do
    let n ← Spec.fval_ N f_1
    let n_1 ← Spec.fval_ N f_2
    let f ← Spec.float_ N (n * n_1)
    some [f]

def Spec.fdiv_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1]
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF => Spec.nans_ P N []
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => Spec.nans_ P N []
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => Spec.nans_ P N []
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => Spec.nans_ P N []
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => Spec.nans_ P N []
  | N, fN.POS FNMag.INF, fN.POS p_2 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.NEG p_2 => some [fN.POS FNMag.INF]
  | N, fN.POS FNMag.INF, fN.NEG p_2 => some [fN.NEG FNMag.INF]
  | N, fN.NEG FNMag.INF, fN.POS p_2 => some [fN.NEG FNMag.INF]
  | N, fN.POS p_1, fN.POS FNMag.INF =>
    if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
    else none
  | N, fN.NEG p_1, fN.NEG FNMag.INF =>
    if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)]
    else none
  | N, fN.POS p_1, fN.NEG FNMag.INF =>
    if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)]
    else none
  | N, fN.NEG p_1, fN.POS FNMag.INF =>
    if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)]
    else none
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS p_2 => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG p_2 => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG p_2 => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS p_2 => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.POS p_1, fN.POS (FNMag.SUBNORM 0 h) => some [fN.POS FNMag.INF]
  | N, fN.NEG p_1, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.POS FNMag.INF]
  | N, fN.POS p_1, fN.NEG (FNMag.SUBNORM 0 h) => some [fN.NEG FNMag.INF]
  | N, fN.NEG p_1, fN.POS (FNMag.SUBNORM 0 h) => some [fN.NEG FNMag.INF]
  | N, f_1, f_2 => do
    let n ← Spec.fval_ N f_1
    let n_1 ← Spec.fval_ N f_2
    if n_1 ≠ 0 then
      let f ← Spec.float_ N (n / n_1)
      some [f]
    else none

def Spec.fmin_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1]
  | N, fN.POS FNMag.INF, f_2 => some [f_2]
  | N, fN.NEG FNMag.INF, f_2 => some [fN.NEG FNMag.INF]
  | N, f_1, fN.POS FNMag.INF => some [f_1]
  | N, f_1, fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => some [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, f_1, f_2 => do
    if ∃ n ∈ Spec.fval_ N f_1, ∃ n_1 ∈ Spec.fval_ N f_2, n ≤ n_1 then some [f_1]
    else
      let n ← Spec.fval_ N f_2
      let n_1 ← Spec.fval_ N f_1
      if n ≤ n_1 then some [f_2]
      else none

def Spec.fmax_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1]
  | N, fN.POS FNMag.INF, f_2 => some [fN.POS FNMag.INF]
  | N, fN.NEG FNMag.INF, f_2 => some [f_2]
  | N, f_1, fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, f_1, fN.NEG FNMag.INF => some [f_1]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => some [fN.POS (FNMag.SUBNORM 0 h)]
  | N, f_1, f_2 => do
    if ∃ n ∈ Spec.fval_ N f_1, ∃ n_1 ∈ Spec.fval_ N f_2, n ≥ n_1 then some [f_1]
    else
      let n ← Spec.fval_ N f_2
      let n_1 ← Spec.fval_ N f_1
      if n ≥ n_1 then some [f_2]
      else none

def Spec.flt_ : (N : Nat) → fN N → fN N → Option U32
  | N, fN.POS (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, fN.NEG (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, f_1, fN.POS (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, f_1, fN.NEG (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, fN.POS FNMag.INF, v =>
    if v = (fN.POS FNMag.INF) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, fN.NEG FNMag.INF, v =>
    if v = (fN.NEG FNMag.INF) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 1)
  | N, f, fN.POS FNMag.INF =>
    if (fN.POS FNMag.INF) = f then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 1)
  | N, f, fN.NEG FNMag.INF =>
    if (fN.NEG FNMag.INF) = f then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, f, v => do
    if v = f then some (BitVec.ofNat 32 0)
    else
      let n ← Spec.fval_ N f
      let n_1 ← Spec.fval_ N v
      some (BitVec.ofNat 32 (Spec.bool (decide (n < n_1))))

def Spec.fpmin_ (N : Nat) (f_1 : fN N) (f_2 : fN N) : Option (List (fN N)) :=
  if ∃ u32 ∈ Spec.flt_ N f_2 f_1, u32.toNat = 1 then some [f_2]
  else some [f_1]

def Spec.fpmax_ (N : Nat) (f_1 : fN N) (f_2 : fN N) : Option (List (fN N)) :=
  if ∃ u32 ∈ Spec.flt_ N f_1 f_2, u32.toNat = 1 then some [f_2]
  else some [f_1]

def Spec.frelaxed_min_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => do
    let fs ← Spec.fmin_ P N (fN.POS (FNMag.NAN n h)) f_2
    Spec.relaxed4 P P.R_fmin fs [fN.POS (FNMag.NAN n h)] [f_2] [f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => do
    let fs ← Spec.fmin_ P N (fN.NEG (FNMag.NAN n h)) f_2
    Spec.relaxed4 P P.R_fmin fs [fN.NEG (FNMag.NAN n h)] [f_2] [f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => do
    let fs ← Spec.fmin_ P N f_1 (fN.POS (FNMag.NAN n h))
    Spec.relaxed4 P P.R_fmin fs [f_1] [fN.POS (FNMag.NAN n h)] [f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => do
    let fs ← Spec.fmin_ P N f_1 (fN.NEG (FNMag.NAN n h))
    Spec.relaxed4 P P.R_fmin fs [f_1] [fN.NEG (FNMag.NAN n h)] [f_1]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => do
    let fs ← Spec.fmin_ P N (fN.POS (FNMag.SUBNORM 0 h)) (fN.NEG (FNMag.SUBNORM 0 h))
    Spec.relaxed4 P P.R_fmin fs [fN.POS (FNMag.SUBNORM 0 h)] [fN.NEG (FNMag.SUBNORM 0 h)] [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => do
    let fs ← Spec.fmin_ P N (fN.NEG (FNMag.SUBNORM 0 h)) (fN.POS (FNMag.SUBNORM 0 h))
    Spec.relaxed4 P P.R_fmin fs [fN.NEG (FNMag.SUBNORM 0 h)] [fN.POS (FNMag.SUBNORM 0 h)] [fN.NEG (FNMag.SUBNORM 0 h)]
  | N, f_1, f_2 => Spec.fmin_ P N f_1 f_2

def Spec.frelaxed_max_ (P : Choices) : (N : Nat) → fN N → fN N → Option (List (fN N))
  | N, fN.POS (FNMag.NAN n h), f_2 => do
    let fs ← Spec.fmax_ P N (fN.POS (FNMag.NAN n h)) f_2
    Spec.relaxed4 P P.R_fmax fs [fN.POS (FNMag.NAN n h)] [f_2] [f_2]
  | N, fN.NEG (FNMag.NAN n h), f_2 => do
    let fs ← Spec.fmax_ P N (fN.NEG (FNMag.NAN n h)) f_2
    Spec.relaxed4 P P.R_fmax fs [fN.NEG (FNMag.NAN n h)] [f_2] [f_2]
  | N, f_1, fN.POS (FNMag.NAN n h) => do
    let fs ← Spec.fmax_ P N f_1 (fN.POS (FNMag.NAN n h))
    Spec.relaxed4 P P.R_fmax fs [f_1] [fN.POS (FNMag.NAN n h)] [f_1]
  | N, f_1, fN.NEG (FNMag.NAN n h) => do
    let fs ← Spec.fmax_ P N f_1 (fN.NEG (FNMag.NAN n h))
    Spec.relaxed4 P P.R_fmax fs [f_1] [fN.NEG (FNMag.NAN n h)] [f_1]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => do
    let fs ← Spec.fmax_ P N (fN.POS (FNMag.SUBNORM 0 h)) (fN.NEG (FNMag.SUBNORM 0 h))
    Spec.relaxed4 P P.R_fmax fs [fN.POS (FNMag.SUBNORM 0 h)] [fN.NEG (FNMag.SUBNORM 0 h)] [fN.POS (FNMag.SUBNORM 0 h)]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => do
    let fs ← Spec.fmax_ P N (fN.NEG (FNMag.SUBNORM 0 h)) (fN.POS (FNMag.SUBNORM 0 h))
    Spec.relaxed4 P P.R_fmax fs [fN.NEG (FNMag.SUBNORM 0 h)] [fN.POS (FNMag.SUBNORM 0 h)] [fN.POS (FNMag.SUBNORM 0 h)]
  | N, f_1, f_2 => Spec.fmax_ P N f_1 f_2

def Spec.fcopysign_ : (N : Nat) → fN N → fN N → List (fN N)
  | N, fN.POS p_1, fN.POS p_2 => [fN.POS p_1]
  | N, fN.NEG p_1, fN.NEG p_2 => [fN.NEG p_1]
  | N, fN.POS p_1, fN.NEG p_2 => [fN.NEG p_1]
  | N, fN.NEG p_1, fN.POS p_2 => [fN.POS p_1]

def Spec.feq_ : (N : Nat) → fN N → fN N → U32
  | N, fN.POS (FNMag.NAN n h), f_2 => BitVec.ofNat 32 0
  | N, fN.NEG (FNMag.NAN n h), f_2 => BitVec.ofNat 32 0
  | N, f_1, fN.POS (FNMag.NAN n h) => BitVec.ofNat 32 0
  | N, f_1, fN.NEG (FNMag.NAN n h) => BitVec.ofNat 32 0
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => BitVec.ofNat 32 1
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => BitVec.ofNat 32 1
  | N, f_1, f_2 => BitVec.ofNat 32 (Spec.bool (decide (f_1 = f_2)))

def Spec.fne_ : (N : Nat) → fN N → fN N → U32
  | N, fN.POS (FNMag.NAN n h), f_2 => BitVec.ofNat 32 1
  | N, fN.NEG (FNMag.NAN n h), f_2 => BitVec.ofNat 32 1
  | N, f_1, fN.POS (FNMag.NAN n h) => BitVec.ofNat 32 1
  | N, f_1, fN.NEG (FNMag.NAN n h) => BitVec.ofNat 32 1
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) => BitVec.ofNat 32 0
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) => BitVec.ofNat 32 0
  | N, f_1, f_2 => BitVec.ofNat 32 (Spec.bool (decide (f_1 ≠ f_2)))

def Spec.fgt_ : (N : Nat) → fN N → fN N → Option U32
  | N, fN.POS (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, fN.NEG (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, f_1, fN.POS (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, f_1, fN.NEG (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, fN.POS FNMag.INF, v =>
    if v = (fN.POS FNMag.INF) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 1)
  | N, fN.NEG FNMag.INF, v =>
    if v = (fN.NEG FNMag.INF) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, f, fN.POS FNMag.INF =>
    if (fN.POS FNMag.INF) = f then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, f, fN.NEG FNMag.INF =>
    if (fN.NEG FNMag.INF) = f then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 1)
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 0)
    else some (BitVec.ofNat 32 0)
  | N, f, v => do
    if v = f then some (BitVec.ofNat 32 0)
    else
      let n ← Spec.fval_ N f
      let n_1 ← Spec.fval_ N v
      some (BitVec.ofNat 32 (Spec.bool (decide (n > n_1))))

def Spec.fle_ : (N : Nat) → fN N → fN N → Option U32
  | N, fN.POS (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, fN.NEG (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, f_1, fN.POS (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, f_1, fN.NEG (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, fN.POS FNMag.INF, v =>
    if v = (fN.POS FNMag.INF) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 0)
  | N, fN.NEG FNMag.INF, v =>
    if v = (fN.NEG FNMag.INF) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, f, fN.POS FNMag.INF =>
    if (fN.POS FNMag.INF) = f then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, f, fN.NEG FNMag.INF =>
    if (fN.NEG FNMag.INF) = f then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 0)
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, f, v => do
    if v = f then some (BitVec.ofNat 32 1)
    else
      let n ← Spec.fval_ N f
      let n_1 ← Spec.fval_ N v
      some (BitVec.ofNat 32 (Spec.bool (decide (n ≤ n_1))))

def Spec.fge_ : (N : Nat) → fN N → fN N → Option U32
  | N, fN.POS (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, fN.NEG (FNMag.NAN n h), f_2 => some (BitVec.ofNat 32 0)
  | N, f_1, fN.POS (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, f_1, fN.NEG (FNMag.NAN n h) => some (BitVec.ofNat 32 0)
  | N, fN.POS FNMag.INF, v =>
    if v = (fN.POS FNMag.INF) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, fN.NEG FNMag.INF, v =>
    if v = (fN.NEG FNMag.INF) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 0)
  | N, f, fN.POS FNMag.INF =>
    if (fN.POS FNMag.INF) = f then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 0)
  | N, f, fN.NEG FNMag.INF =>
    if (fN.NEG FNMag.INF) = f then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then some (BitVec.ofNat 32 1)
    else some (BitVec.ofNat 32 1)
  | N, f, v => do
    if v = f then some (BitVec.ofNat 32 1)
    else
      let n ← Spec.fval_ N f
      let n_1 ← Spec.fval_ N v
      some (BitVec.ofNat 32 (Spec.bool (decide (n ≥ n_1))))

def Spec.frelaxed_madd_ (P : Choices) (N : Nat) (f_1 : fN N) (f_2 : fN N) (f_3 : fN N) : Option (List (fN N)) := do
  let fs ← Spec.fmul_ P N f_1 f_2
  let fss ← fs.mapM fun f => Spec.fadd_ P N f f_3
  let fs_2 ← Spec.fma_ P N f_1 f_2 f_3
  Spec.relaxed2 P P.R_fmadd (Spec.concat_ fss) fs_2

def Spec.frelaxed_nmadd_ (P : Choices) (N : Nat) (f_1 : fN N) (f_2 : fN N) (f_3 : fN N) : Option (List (fN N)) :=
  Spec.frelaxed_madd_ P N (Spec.fminus_ N f_1) f_2 f_3

def Spec.wrap__ (N : Nat) (N' : Nat) (i : iN N) : iN N' :=
  BitVec.ofNat N' i.toNat

def Spec.trunc__ : (N : Nat) → (N' : Nat) → Sx → fN N → Option (Option (iN N'))
  | N, N', Sx.U, fN.POS (FNMag.NAN n h) => some none
  | N, N', Sx.U, fN.NEG (FNMag.NAN n h) => some none
  | N, N', Sx.U, fN.POS FNMag.INF => some none
  | N, N', Sx.U, fN.NEG FNMag.INF => some none
  | N, N', Sx.U, fN.POS p => do
    if ∃ n ∈ Spec.fmag_ N p, (-1) < Spec.truncz n ∧ Spec.truncz n < ((2 ^ N' : Nat) : Int) then
      let n ← Spec.fmag_ N p
      let n_1 ← Int.toNat? (Spec.truncz n)
      let c ← uN.mk? N' n_1
      some (some c)
    else some none
  | N, N', Sx.U, fN.NEG p => do
    if ∃ n ∈ Spec.fmag_ N p, (-1) < Spec.truncz (-n) ∧ Spec.truncz (-n) < ((2 ^ N' : Nat) : Int) then
      let n ← Spec.fmag_ N p
      let n_1 ← Int.toNat? (Spec.truncz (-n))
      let c ← uN.mk? N' n_1
      some (some c)
    else some none
  | N, N', Sx.S, fN.POS (FNMag.NAN n h) => some none
  | N, N', Sx.S, fN.NEG (FNMag.NAN n h) => some none
  | N, N', Sx.S, fN.POS FNMag.INF => some none
  | N, N', Sx.S, fN.NEG FNMag.INF => some none
  | N, N', Sx.S, fN.POS p => do
    if 1 ≤ N' ∧ (∃ n ∈ Spec.fmag_ N p, -((2 ^ (N' - 1) : Nat) : Int) - (1 : Int) < Spec.truncz n ∧ Spec.truncz n < ((2 ^ (N' - 1) : Nat) : Int)) then
      let n ← Spec.fmag_ N p
      let n_1 ← Spec.inv_signed_ N' (Spec.truncz n)
      let c ← uN.mk? N' n_1
      some (some c)
    else some none
  | N, N', Sx.S, fN.NEG p => do
    if 1 ≤ N' ∧ (∃ n ∈ Spec.fmag_ N p, -((2 ^ (N' - 1) : Nat) : Int) - (1 : Int) < Spec.truncz (-n) ∧ Spec.truncz (-n) < ((2 ^ (N' - 1) : Nat) : Int)) then
      let n ← Spec.fmag_ N p
      let n_1 ← Spec.inv_signed_ N' (Spec.truncz (-n))
      let c ← uN.mk? N' n_1
      some (some c)
    else some none

def Spec.trunc_sat__ : (N : Nat) → (N' : Nat) → Sx → fN N → Option (Option (iN N'))
  | N, N', Sx.U, fN.POS (FNMag.NAN n h) => do
    let c ← uN.mk? N' 0
    some (some c)
  | N, N', Sx.U, fN.NEG (FNMag.NAN n h) => do
    let c ← uN.mk? N' 0
    some (some c)
  | N, N', Sx.U, fN.NEG FNMag.INF => do
    let c ← uN.mk? N' 0
    some (some c)
  | N, N', Sx.U, fN.POS FNMag.INF => do
    if 1 ≤ 2 ^ N' then
      let c ← uN.mk? N' (2 ^ N' - 1)
      some (some c)
    else none
  | N, N', Sx.U, f => do
    let n ← Spec.fval_ N f
    let n_1 ← Spec.sat_u_ N' (Spec.truncz n)
    let c ← uN.mk? N' n_1
    some (some c)
  | N, N', Sx.S, fN.POS (FNMag.NAN n h) => do
    let c ← uN.mk? N' 0
    some (some c)
  | N, N', Sx.S, fN.NEG (FNMag.NAN n h) => do
    let c ← uN.mk? N' 0
    some (some c)
  | N, N', Sx.S, fN.NEG FNMag.INF => do
    if 1 ≤ N' then
      let n ← Spec.inv_signed_ N' (-((2 ^ (N' - 1) : Nat) : Int))
      let c ← uN.mk? N' n
      some (some c)
    else none
  | N, N', Sx.S, fN.POS FNMag.INF => do
    if 1 ≤ N' ∧ 1 ≤ 2 ^ (N' - 1) then
      let c ← uN.mk? N' (2 ^ (N' - 1) - 1)
      some (some c)
    else none
  | N, N', Sx.S, f => do
    let n ← Spec.fval_ N f
    let n_1 ← Spec.inv_signed_ N' (Spec.sat_s_ N' (Spec.truncz n))
    let c ← uN.mk? N' n_1
    some (some c)

def Spec.relaxed_trunc__ (P : Choices) : (N : Nat) → (N' : Nat) → Sx → fN N → Option (List (iN N'))
  | N, N', Sx.U, fN.POS p => do
    if Spec.rational N p = true ∧ (∃ n ∈ Spec.fmag_ N p, (0 : Int) ≤ Spec.truncz n ∧ Spec.truncz n < ((2 ^ N' : Nat) : Int)) then
      let i? ← Spec.trunc__ N N' Sx.U (fN.POS p)
      some i?.toList
    else
      let i? ← Spec.trunc_sat__ N N' Sx.U (fN.POS p)
      let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i
      Spec.relaxed2 P P.R_trunc_u i?.toList us
  | N, N', Sx.U, fN.NEG p => do
    if Spec.rational N p = true ∧ (∃ n ∈ Spec.fmag_ N p, (0 : Int) ≤ Spec.truncz (-n) ∧ Spec.truncz (-n) < ((2 ^ N' : Nat) : Int)) then
      let i? ← Spec.trunc__ N N' Sx.U (fN.NEG p)
      some i?.toList
    else
      let i? ← Spec.trunc_sat__ N N' Sx.U (fN.NEG p)
      let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i
      Spec.relaxed2 P P.R_trunc_u i?.toList us
  | N, N', Sx.S, fN.POS p => do
    if Spec.rational N p = true ∧ (1 ≤ N' ∧ (∃ n ∈ Spec.fmag_ N p, -((2 ^ (N' - 1) : Nat) : Int) ≤ Spec.truncz n ∧ Spec.truncz n < ((2 ^ (N' - 1) : Nat) : Int))) then
      let i? ← Spec.trunc__ N N' Sx.S (fN.POS p)
      some i?.toList
    else
      let i? ← Spec.trunc_sat__ N N' Sx.S (fN.POS p)
      let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i
      Spec.relaxed2 P P.R_trunc_s i?.toList us
  | N, N', Sx.S, fN.NEG p => do
    if Spec.rational N p = true ∧ (1 ≤ N' ∧ (∃ n ∈ Spec.fmag_ N p, -((2 ^ (N' - 1) : Nat) : Int) ≤ Spec.truncz (-n) ∧ Spec.truncz (-n) < ((2 ^ (N' - 1) : Nat) : Int))) then
      let i? ← Spec.trunc__ N N' Sx.S (fN.NEG p)
      some i?.toList
    else
      let i? ← Spec.trunc_sat__ N N' Sx.S (fN.NEG p)
      let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i
      Spec.relaxed2 P P.R_trunc_s i?.toList us

def Spec.demote__ (P : Choices) : (N : Nat) → (N' : Nat) → fN N → Option (List (fN N'))
  | N, N', fN.POS (FNMag.NAN n h) =>
    if ∃ n_1 ∈ Spec.canon_ N, n = n_1 then Spec.nans_ P N' []
    else if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)]
    else none
  | N, N', fN.NEG (FNMag.NAN n h) =>
    if ∃ n_1 ∈ Spec.canon_ N, n = n_1 then Spec.nans_ P N' []
    else if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)]
    else none
  | N, N', fN.POS FNMag.INF => some [fN.POS FNMag.INF]
  | N, N', fN.NEG FNMag.INF => some [fN.NEG FNMag.INF]
  | N, N', fN.POS (FNMag.SUBNORM 0 h) =>
    if h_1 : FNMag.SUBNORM_ok N' 0 then some [fN.POS (FNMag.SUBNORM 0 h_1)]
    else none
  | N, N', fN.NEG (FNMag.SUBNORM 0 h) =>
    if h_1 : FNMag.SUBNORM_ok N' 0 then some [fN.NEG (FNMag.SUBNORM 0 h_1)]
    else none
  | N, N', fN.POS p => do
    let n ← Spec.fmag_ N p
    let f ← Spec.float_ N' n
    some [f]
  | N, N', fN.NEG p => do
    let n ← Spec.fmag_ N p
    let f ← Spec.float_ N' (-n)
    some [f]

def Spec.promote__ (P : Choices) : (N : Nat) → (N' : Nat) → fN N → Option (List (fN N'))
  | N, N', fN.POS (FNMag.NAN n h) =>
    if ∃ n_1 ∈ Spec.canon_ N, n = n_1 then Spec.nans_ P N' []
    else if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)]
    else none
  | N, N', fN.NEG (FNMag.NAN n h) =>
    if ∃ n_1 ∈ Spec.canon_ N, n = n_1 then Spec.nans_ P N' []
    else if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)]
    else none
  | N, N', f => do
    let f_1 ← Spec.fsame__ N N' f
    some [f_1]

def Spec.convert__ : (N : Nat) → (N' : Nat) → Sx → iN N → Option (fN N')
  | N, N', Sx.U, i => Spec.float_ N' (i.toNat : Rat)
  | N, N', Sx.S, i => do
    let n ← Spec.signed_ N i.toNat
    Spec.float_ N' (n : Rat)

def Spec.narrow__ : (N : Nat) → (N' : Nat) → Sx → iN N → Option (iN N')
  | N, N', Sx.S, i => do
    let n ← Spec.signed_ N i.toNat
    let n_1 ← Spec.inv_signed_ N' (Spec.sat_s_ N' n)
    uN.mk? N' n_1
  | N, N', Sx.U, i => do
    let n ← Spec.signed_ N i.toNat
    let n_1 ← Spec.sat_u_ N' n
    uN.mk? N' n_1

def Spec.reinterpret__ : (numtype_1 : NumType) → (numtype_2 : NumType) → Num_ numtype_1 → Option (Num_ numtype_2)
  | NumType.I32, NumType.I32, c => Spec.inv_ibits_ (Spec.size NumType.I32) (Spec.ibits_ (Spec.size NumType.I32) c)
  | NumType.I32, NumType.I64, c => Spec.inv_ibits_ (Spec.size NumType.I64) (Spec.ibits_ (Spec.size NumType.I32) c)
  | NumType.I64, NumType.I32, c => Spec.inv_ibits_ (Spec.size NumType.I32) (Spec.ibits_ (Spec.size NumType.I64) c)
  | NumType.I64, NumType.I64, c => Spec.inv_ibits_ (Spec.size NumType.I64) (Spec.ibits_ (Spec.size NumType.I64) c)
  | NumType.I32, NumType.F32, c => Spec.inv_fbits_ (Spec.size NumType.F32) (Spec.ibits_ (Spec.size NumType.I32) c)
  | NumType.I32, NumType.F64, c => Spec.inv_fbits_ (Spec.size NumType.F64) (Spec.ibits_ (Spec.size NumType.I32) c)
  | NumType.I64, NumType.F32, c => Spec.inv_fbits_ (Spec.size NumType.F32) (Spec.ibits_ (Spec.size NumType.I64) c)
  | NumType.I64, NumType.F64, c => Spec.inv_fbits_ (Spec.size NumType.F64) (Spec.ibits_ (Spec.size NumType.I64) c)
  | NumType.F32, NumType.I32, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F32) c
    Spec.inv_ibits_ (Spec.size NumType.I32) bits
  | NumType.F32, NumType.I64, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F32) c
    Spec.inv_ibits_ (Spec.size NumType.I64) bits
  | NumType.F64, NumType.I32, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F64) c
    Spec.inv_ibits_ (Spec.size NumType.I32) bits
  | NumType.F64, NumType.I64, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F64) c
    Spec.inv_ibits_ (Spec.size NumType.I64) bits
  | NumType.F32, NumType.F32, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F32) c
    Spec.inv_fbits_ (Spec.size NumType.F32) bits
  | NumType.F32, NumType.F64, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F32) c
    Spec.inv_fbits_ (Spec.size NumType.F64) bits
  | NumType.F64, NumType.F32, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F64) c
    Spec.inv_fbits_ (Spec.size NumType.F32) bits
  | NumType.F64, NumType.F64, c => do
    let bits ← Spec.fbits_ (Spec.size NumType.F64) c
    Spec.inv_fbits_ (Spec.size NumType.F64) bits

def Spec.lpacknum_ : (lanetype : LaneType) → Num_ (Spec.lunpack lanetype) → Lane_ lanetype
  | LaneType.I32, c => c
  | LaneType.I64, c => c
  | LaneType.F32, c => c
  | LaneType.F64, c => c
  | LaneType.I8, c => Spec.wrap__ (Spec.size (Spec.lunpack LaneType.I8)) (Spec.psize PackType.I8) c
  | LaneType.I16, c => Spec.wrap__ (Spec.size (Spec.lunpack LaneType.I16)) (Spec.psize PackType.I16) c

def Spec.cpacknum_ : (storagetype : StorageType) → (extra : ConstType) → Lit_ extra.toStorageType → Option (Lit_ storagetype)
  | StorageType.I32, ConstType.I32, c => some c
  | StorageType.I64, ConstType.I64, c => some c
  | StorageType.F32, ConstType.F32, c => some c
  | StorageType.F64, ConstType.F64, c => some c
  | StorageType.V128, ConstType.V128, c => some c
  | StorageType.I8, ConstType.I32, c => some (Spec.wrap__ (Spec.size (Spec.lunpack LaneType.I8)) (Spec.psize PackType.I8) c)
  | StorageType.I16, ConstType.I32, c => some (Spec.wrap__ (Spec.size (Spec.lunpack LaneType.I16)) (Spec.psize PackType.I16) c)
  | _, _, _ => none

def Spec.lunpacknum_ : (lanetype : LaneType) → Lane_ lanetype → Option (Num_ (Spec.lunpack lanetype))
  | LaneType.I32, c => some c
  | LaneType.I64, c => some c
  | LaneType.F32, c => some c
  | LaneType.F64, c => some c
  | LaneType.I8, c => Spec.extend__ (Spec.psize PackType.I8) (Spec.size (Spec.lunpack LaneType.I8)) Sx.U c
  | LaneType.I16, c => Spec.extend__ (Spec.psize PackType.I16) (Spec.size (Spec.lunpack LaneType.I16)) Sx.U c

def Spec.cunpacknum_ : (storagetype : StorageType) → Lit_ storagetype → (extra : ConstType) → Option (Lit_ extra.toStorageType)
  | StorageType.I32, c, ConstType.I32 => some c
  | StorageType.I64, c, ConstType.I64 => some c
  | StorageType.F32, c, ConstType.F32 => some c
  | StorageType.F64, c, ConstType.F64 => some c
  | StorageType.V128, c, ConstType.V128 => some c
  | StorageType.I8, c, ConstType.I32 => Spec.extend__ (Spec.psize PackType.I8) (Spec.size (Spec.lunpack LaneType.I8)) Sx.U c
  | StorageType.I16, c, ConstType.I32 => Spec.extend__ (Spec.psize PackType.I16) (Spec.size (Spec.lunpack LaneType.I16)) Sx.U c
  | _, _, _ => none

def Spec.unop_ (P : Choices) : (numtype : NumType) → UnOp numtype → Num_ numtype → Option (List (Num_ numtype))
  | NumType.I32, UnOp.Inn.CLZ, i => do
    let i_1 ← Spec.iclz_ (Spec.sizenn NumType.I32) i
    some [i_1]
  | NumType.I64, UnOp.Inn.CLZ, i => do
    let i_1 ← Spec.iclz_ (Spec.sizenn NumType.I64) i
    some [i_1]
  | NumType.I32, UnOp.Inn.CTZ, i => do
    let i_1 ← Spec.ictz_ (Spec.sizenn NumType.I32) i
    some [i_1]
  | NumType.I64, UnOp.Inn.CTZ, i => do
    let i_1 ← Spec.ictz_ (Spec.sizenn NumType.I64) i
    some [i_1]
  | NumType.I32, UnOp.Inn.POPCNT, i => do
    let i_1 ← Spec.ipopcnt_ (Spec.sizenn NumType.I32) i
    some [i_1]
  | NumType.I64, UnOp.Inn.POPCNT, i => do
    let i_1 ← Spec.ipopcnt_ (Spec.sizenn NumType.I64) i
    some [i_1]
  | NumType.I32, UnOp.Inn.EXTEND (Sz.mk N' h) h_1, i => do
    let i_1 ← Spec.iextend_ (Spec.sizenn NumType.I32) N' Sx.S i
    some [i_1]
  | NumType.I64, UnOp.Inn.EXTEND (Sz.mk N' h) h_1, i => do
    let i_1 ← Spec.iextend_ (Spec.sizenn NumType.I64) N' Sx.S i
    some [i_1]
  | NumType.F32, UnOp.Fnn.ABS, f => some (Spec.fabs_ (Spec.sizenn NumType.F32) f)
  | NumType.F64, UnOp.Fnn.ABS, f => some (Spec.fabs_ (Spec.sizenn NumType.F64) f)
  | NumType.F32, UnOp.Fnn.NEG, f => some (Spec.fneg_ (Spec.sizenn NumType.F32) f)
  | NumType.F64, UnOp.Fnn.NEG, f => some (Spec.fneg_ (Spec.sizenn NumType.F64) f)
  | NumType.F32, UnOp.Fnn.SQRT, f => Spec.fsqrt_ P (Spec.sizenn NumType.F32) f
  | NumType.F64, UnOp.Fnn.SQRT, f => Spec.fsqrt_ P (Spec.sizenn NumType.F64) f
  | NumType.F32, UnOp.Fnn.CEIL, f => Spec.fceil_ P (Spec.sizenn NumType.F32) f
  | NumType.F64, UnOp.Fnn.CEIL, f => Spec.fceil_ P (Spec.sizenn NumType.F64) f
  | NumType.F32, UnOp.Fnn.FLOOR, f => Spec.ffloor_ P (Spec.sizenn NumType.F32) f
  | NumType.F64, UnOp.Fnn.FLOOR, f => Spec.ffloor_ P (Spec.sizenn NumType.F64) f
  | NumType.F32, UnOp.Fnn.TRUNC, f => Spec.ftrunc_ P (Spec.sizenn NumType.F32) f
  | NumType.F64, UnOp.Fnn.TRUNC, f => Spec.ftrunc_ P (Spec.sizenn NumType.F64) f
  | NumType.F32, UnOp.Fnn.NEAREST, f => Spec.fnearest_ P (Spec.sizenn NumType.F32) f
  | NumType.F64, UnOp.Fnn.NEAREST, f => Spec.fnearest_ P (Spec.sizenn NumType.F64) f

def Spec.binop_ (P : Choices) : (numtype : NumType) → BinOp numtype → Num_ numtype → Num_ numtype → Option (List (Num_ numtype))
  | NumType.I32, BinOp.Inn.ADD, i_1, i_2 => some [Spec.iadd_ (Spec.sizenn NumType.I32) i_1 i_2]
  | NumType.I64, BinOp.Inn.ADD, i_1, i_2 => some [Spec.iadd_ (Spec.sizenn NumType.I64) i_1 i_2]
  | NumType.I32, BinOp.Inn.SUB, i_1, i_2 => do
    let i ← Spec.isub_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.SUB, i_1, i_2 => do
    let i ← Spec.isub_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.MUL, i_1, i_2 => some [Spec.imul_ (Spec.sizenn NumType.I32) i_1 i_2]
  | NumType.I64, BinOp.Inn.MUL, i_1, i_2 => some [Spec.imul_ (Spec.sizenn NumType.I64) i_1 i_2]
  | NumType.I32, BinOp.Inn.DIV sx, i_1, i_2 => do
    let i? ← Spec.idiv_ (Spec.sizenn NumType.I32) sx i_1 i_2
    some i?.toList
  | NumType.I64, BinOp.Inn.DIV sx, i_1, i_2 => do
    let i? ← Spec.idiv_ (Spec.sizenn NumType.I64) sx i_1 i_2
    some i?.toList
  | NumType.I32, BinOp.Inn.REM sx, i_1, i_2 => do
    let i? ← Spec.irem_ (Spec.sizenn NumType.I32) sx i_1 i_2
    some i?.toList
  | NumType.I64, BinOp.Inn.REM sx, i_1, i_2 => do
    let i? ← Spec.irem_ (Spec.sizenn NumType.I64) sx i_1 i_2
    some i?.toList
  | NumType.I32, BinOp.Inn.AND, i_1, i_2 => do
    let i ← Spec.iand_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.AND, i_1, i_2 => do
    let i ← Spec.iand_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.OR, i_1, i_2 => do
    let i ← Spec.ior_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.OR, i_1, i_2 => do
    let i ← Spec.ior_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.XOR, i_1, i_2 => do
    let i ← Spec.ixor_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.XOR, i_1, i_2 => do
    let i ← Spec.ixor_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.SHL, i_1, i_2 => do
    let i ← Spec.ishl_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.SHL, i_1, i_2 => do
    let i ← Spec.ishl_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.SHR sx, i_1, i_2 => do
    let i ← Spec.ishr_ (Spec.sizenn NumType.I32) sx i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.SHR sx, i_1, i_2 => do
    let i ← Spec.ishr_ (Spec.sizenn NumType.I64) sx i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.ROTL, i_1, i_2 => do
    let i ← Spec.irotl_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.ROTL, i_1, i_2 => do
    let i ← Spec.irotl_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.I32, BinOp.Inn.ROTR, i_1, i_2 => do
    let i ← Spec.irotr_ (Spec.sizenn NumType.I32) i_1 i_2
    some [i]
  | NumType.I64, BinOp.Inn.ROTR, i_1, i_2 => do
    let i ← Spec.irotr_ (Spec.sizenn NumType.I64) i_1 i_2
    some [i]
  | NumType.F32, BinOp.Fnn.ADD, f_1, f_2 => Spec.fadd_ P (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, BinOp.Fnn.ADD, f_1, f_2 => Spec.fadd_ P (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, BinOp.Fnn.SUB, f_1, f_2 => Spec.fsub_ P (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, BinOp.Fnn.SUB, f_1, f_2 => Spec.fsub_ P (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, BinOp.Fnn.MUL, f_1, f_2 => Spec.fmul_ P (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, BinOp.Fnn.MUL, f_1, f_2 => Spec.fmul_ P (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, BinOp.Fnn.DIV, f_1, f_2 => Spec.fdiv_ P (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, BinOp.Fnn.DIV, f_1, f_2 => Spec.fdiv_ P (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, BinOp.Fnn.MIN, f_1, f_2 => Spec.fmin_ P (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, BinOp.Fnn.MIN, f_1, f_2 => Spec.fmin_ P (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, BinOp.Fnn.MAX, f_1, f_2 => Spec.fmax_ P (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, BinOp.Fnn.MAX, f_1, f_2 => Spec.fmax_ P (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, BinOp.Fnn.COPYSIGN, f_1, f_2 => some (Spec.fcopysign_ (Spec.sizenn NumType.F32) f_1 f_2)
  | NumType.F64, BinOp.Fnn.COPYSIGN, f_1, f_2 => some (Spec.fcopysign_ (Spec.sizenn NumType.F64) f_1 f_2)

def Spec.testop_ : (numtype : NumType) → TestOp numtype → Num_ numtype → Option U32
  | NumType.I32, TestOp.Inn.EQZ, i => some (Spec.ieqz_ (Spec.sizenn NumType.I32) i)
  | NumType.I64, TestOp.Inn.EQZ, i => some (Spec.ieqz_ (Spec.sizenn NumType.I64) i)
  | _, _, _ => none

def Spec.relop_ : (numtype : NumType) → RelOp numtype → Num_ numtype → Num_ numtype → Option U32
  | NumType.I32, RelOp.Inn.EQ, i_1, i_2 => some (Spec.ieq_ (Spec.sizenn NumType.I32) i_1 i_2)
  | NumType.I64, RelOp.Inn.EQ, i_1, i_2 => some (Spec.ieq_ (Spec.sizenn NumType.I64) i_1 i_2)
  | NumType.I32, RelOp.Inn.NE, i_1, i_2 => some (Spec.ine_ (Spec.sizenn NumType.I32) i_1 i_2)
  | NumType.I64, RelOp.Inn.NE, i_1, i_2 => some (Spec.ine_ (Spec.sizenn NumType.I64) i_1 i_2)
  | NumType.I32, RelOp.Inn.LT sx, i_1, i_2 => Spec.ilt_ (Spec.sizenn NumType.I32) sx i_1 i_2
  | NumType.I64, RelOp.Inn.LT sx, i_1, i_2 => Spec.ilt_ (Spec.sizenn NumType.I64) sx i_1 i_2
  | NumType.I32, RelOp.Inn.GT sx, i_1, i_2 => Spec.igt_ (Spec.sizenn NumType.I32) sx i_1 i_2
  | NumType.I64, RelOp.Inn.GT sx, i_1, i_2 => Spec.igt_ (Spec.sizenn NumType.I64) sx i_1 i_2
  | NumType.I32, RelOp.Inn.LE sx, i_1, i_2 => Spec.ile_ (Spec.sizenn NumType.I32) sx i_1 i_2
  | NumType.I64, RelOp.Inn.LE sx, i_1, i_2 => Spec.ile_ (Spec.sizenn NumType.I64) sx i_1 i_2
  | NumType.I32, RelOp.Inn.GE sx, i_1, i_2 => Spec.ige_ (Spec.sizenn NumType.I32) sx i_1 i_2
  | NumType.I64, RelOp.Inn.GE sx, i_1, i_2 => Spec.ige_ (Spec.sizenn NumType.I64) sx i_1 i_2
  | NumType.F32, RelOp.Fnn.EQ, f_1, f_2 => some (Spec.feq_ (Spec.sizenn NumType.F32) f_1 f_2)
  | NumType.F64, RelOp.Fnn.EQ, f_1, f_2 => some (Spec.feq_ (Spec.sizenn NumType.F64) f_1 f_2)
  | NumType.F32, RelOp.Fnn.NE, f_1, f_2 => some (Spec.fne_ (Spec.sizenn NumType.F32) f_1 f_2)
  | NumType.F64, RelOp.Fnn.NE, f_1, f_2 => some (Spec.fne_ (Spec.sizenn NumType.F64) f_1 f_2)
  | NumType.F32, RelOp.Fnn.LT, f_1, f_2 => Spec.flt_ (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, RelOp.Fnn.LT, f_1, f_2 => Spec.flt_ (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, RelOp.Fnn.GT, f_1, f_2 => Spec.fgt_ (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, RelOp.Fnn.GT, f_1, f_2 => Spec.fgt_ (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, RelOp.Fnn.LE, f_1, f_2 => Spec.fle_ (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, RelOp.Fnn.LE, f_1, f_2 => Spec.fle_ (Spec.sizenn NumType.F64) f_1 f_2
  | NumType.F32, RelOp.Fnn.GE, f_1, f_2 => Spec.fge_ (Spec.sizenn NumType.F32) f_1 f_2
  | NumType.F64, RelOp.Fnn.GE, f_1, f_2 => Spec.fge_ (Spec.sizenn NumType.F64) f_1 f_2

def Spec.cvtop__ (P : Choices) : (numtype_1 : NumType) → (numtype_2 : NumType) → CvtOp numtype_1 numtype_2 → Num_ numtype_1 → Option (List (Num_ numtype_2))
  | NumType.I32, NumType.I32, CvtOp.Inn_Inn.EXTEND sx h, i_1 => do
    let i ← Spec.extend__ (Spec.sizenn1 NumType.I32) (Spec.sizenn2 NumType.I32) sx i_1
    some [i]
  | NumType.I32, NumType.I64, CvtOp.Inn_Inn.EXTEND sx h, i_1 => do
    let i ← Spec.extend__ (Spec.sizenn1 NumType.I32) (Spec.sizenn2 NumType.I64) sx i_1
    some [i]
  | NumType.I64, NumType.I32, CvtOp.Inn_Inn.EXTEND sx h, i_1 => do
    let i ← Spec.extend__ (Spec.sizenn1 NumType.I64) (Spec.sizenn2 NumType.I32) sx i_1
    some [i]
  | NumType.I64, NumType.I64, CvtOp.Inn_Inn.EXTEND sx h, i_1 => do
    let i ← Spec.extend__ (Spec.sizenn1 NumType.I64) (Spec.sizenn2 NumType.I64) sx i_1
    some [i]
  | NumType.I32, NumType.I32, CvtOp.Inn_Inn.WRAP h, i_1 => some [Spec.wrap__ (Spec.sizenn1 NumType.I32) (Spec.sizenn2 NumType.I32) i_1]
  | NumType.I32, NumType.I64, CvtOp.Inn_Inn.WRAP h, i_1 => some [Spec.wrap__ (Spec.sizenn1 NumType.I32) (Spec.sizenn2 NumType.I64) i_1]
  | NumType.I64, NumType.I32, CvtOp.Inn_Inn.WRAP h, i_1 => some [Spec.wrap__ (Spec.sizenn1 NumType.I64) (Spec.sizenn2 NumType.I32) i_1]
  | NumType.I64, NumType.I64, CvtOp.Inn_Inn.WRAP h, i_1 => some [Spec.wrap__ (Spec.sizenn1 NumType.I64) (Spec.sizenn2 NumType.I64) i_1]
  | NumType.F32, NumType.I32, CvtOp.Fnn_Inn.TRUNC sx, f_1 => do
    let i? ← Spec.trunc__ (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.I32) sx f_1
    some i?.toList
  | NumType.F32, NumType.I64, CvtOp.Fnn_Inn.TRUNC sx, f_1 => do
    let i? ← Spec.trunc__ (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.I64) sx f_1
    some i?.toList
  | NumType.F64, NumType.I32, CvtOp.Fnn_Inn.TRUNC sx, f_1 => do
    let i? ← Spec.trunc__ (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.I32) sx f_1
    some i?.toList
  | NumType.F64, NumType.I64, CvtOp.Fnn_Inn.TRUNC sx, f_1 => do
    let i? ← Spec.trunc__ (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.I64) sx f_1
    some i?.toList
  | NumType.F32, NumType.I32, CvtOp.Fnn_Inn.TRUNC_SAT sx, f_1 => do
    let i? ← Spec.trunc_sat__ (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.I32) sx f_1
    some i?.toList
  | NumType.F32, NumType.I64, CvtOp.Fnn_Inn.TRUNC_SAT sx, f_1 => do
    let i? ← Spec.trunc_sat__ (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.I64) sx f_1
    some i?.toList
  | NumType.F64, NumType.I32, CvtOp.Fnn_Inn.TRUNC_SAT sx, f_1 => do
    let i? ← Spec.trunc_sat__ (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.I32) sx f_1
    some i?.toList
  | NumType.F64, NumType.I64, CvtOp.Fnn_Inn.TRUNC_SAT sx, f_1 => do
    let i? ← Spec.trunc_sat__ (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.I64) sx f_1
    some i?.toList
  | NumType.I32, NumType.F32, CvtOp.Inn_Fnn.CONVERT sx, i_1 => do
    let f ← Spec.convert__ (Spec.sizenn1 NumType.I32) (Spec.sizenn2 NumType.F32) sx i_1
    some [f]
  | NumType.I32, NumType.F64, CvtOp.Inn_Fnn.CONVERT sx, i_1 => do
    let f ← Spec.convert__ (Spec.sizenn1 NumType.I32) (Spec.sizenn2 NumType.F64) sx i_1
    some [f]
  | NumType.I64, NumType.F32, CvtOp.Inn_Fnn.CONVERT sx, i_1 => do
    let f ← Spec.convert__ (Spec.sizenn1 NumType.I64) (Spec.sizenn2 NumType.F32) sx i_1
    some [f]
  | NumType.I64, NumType.F64, CvtOp.Inn_Fnn.CONVERT sx, i_1 => do
    let f ← Spec.convert__ (Spec.sizenn1 NumType.I64) (Spec.sizenn2 NumType.F64) sx i_1
    some [f]
  | NumType.F32, NumType.F32, CvtOp.Fnn_Fnn.PROMOTE h, f_1 => Spec.promote__ P (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.F32) f_1
  | NumType.F32, NumType.F64, CvtOp.Fnn_Fnn.PROMOTE h, f_1 => Spec.promote__ P (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.F64) f_1
  | NumType.F64, NumType.F32, CvtOp.Fnn_Fnn.PROMOTE h, f_1 => Spec.promote__ P (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.F32) f_1
  | NumType.F64, NumType.F64, CvtOp.Fnn_Fnn.PROMOTE h, f_1 => Spec.promote__ P (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.F64) f_1
  | NumType.F32, NumType.F32, CvtOp.Fnn_Fnn.DEMOTE h, f_1 => Spec.demote__ P (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.F32) f_1
  | NumType.F32, NumType.F64, CvtOp.Fnn_Fnn.DEMOTE h, f_1 => Spec.demote__ P (Spec.sizenn1 NumType.F32) (Spec.sizenn2 NumType.F64) f_1
  | NumType.F64, NumType.F32, CvtOp.Fnn_Fnn.DEMOTE h, f_1 => Spec.demote__ P (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.F32) f_1
  | NumType.F64, NumType.F64, CvtOp.Fnn_Fnn.DEMOTE h, f_1 => Spec.demote__ P (Spec.sizenn1 NumType.F64) (Spec.sizenn2 NumType.F64) f_1
  | NumType.I32, NumType.F32, CvtOp.Inn_Fnn.REINTERPRET h, i_1 => do
    if Spec.size NumType.I32 = Spec.size NumType.F32 then
      let num ← Spec.reinterpret__ NumType.I32 NumType.F32 i_1
      some [num]
    else none
  | NumType.I32, NumType.F64, CvtOp.Inn_Fnn.REINTERPRET h, i_1 => do
    if Spec.size NumType.I32 = Spec.size NumType.F64 then
      let num ← Spec.reinterpret__ NumType.I32 NumType.F64 i_1
      some [num]
    else none
  | NumType.I64, NumType.F32, CvtOp.Inn_Fnn.REINTERPRET h, i_1 => do
    if Spec.size NumType.I64 = Spec.size NumType.F32 then
      let num ← Spec.reinterpret__ NumType.I64 NumType.F32 i_1
      some [num]
    else none
  | NumType.I64, NumType.F64, CvtOp.Inn_Fnn.REINTERPRET h, i_1 => do
    if Spec.size NumType.I64 = Spec.size NumType.F64 then
      let num ← Spec.reinterpret__ NumType.I64 NumType.F64 i_1
      some [num]
    else none
  | NumType.F32, NumType.I32, CvtOp.Fnn_Inn.REINTERPRET h, f_1 => do
    if Spec.size NumType.F32 = Spec.size NumType.I32 then
      let num ← Spec.reinterpret__ NumType.F32 NumType.I32 f_1
      some [num]
    else none
  | NumType.F32, NumType.I64, CvtOp.Fnn_Inn.REINTERPRET h, f_1 => do
    if Spec.size NumType.F32 = Spec.size NumType.I64 then
      let num ← Spec.reinterpret__ NumType.F32 NumType.I64 f_1
      some [num]
    else none
  | NumType.F64, NumType.I32, CvtOp.Fnn_Inn.REINTERPRET h, f_1 => do
    if Spec.size NumType.F64 = Spec.size NumType.I32 then
      let num ← Spec.reinterpret__ NumType.F64 NumType.I32 f_1
      some [num]
    else none
  | NumType.F64, NumType.I64, CvtOp.Fnn_Inn.REINTERPRET h, f_1 => do
    if Spec.size NumType.F64 = Spec.size NumType.I64 then
      let num ← Spec.reinterpret__ NumType.F64 NumType.I64 f_1
      some [num]
    else none

def Spec.atop_ : (N : Nat) → Atop → iN N → iN N → Option (iN N)
  | N, Atop.ADD, i_1, i_2 => some (Spec.iadd_ N i_1 i_2)
  | N, Atop.SUB, i_1, i_2 => Spec.isub_ N i_1 i_2
  | N, Atop.AND, i_1, i_2 => Spec.iand_ N i_1 i_2
  | N, Atop.OR, i_1, i_2 => Spec.ior_ N i_1 i_2
  | N, Atop.XOR, i_1, i_2 => Spec.ixor_ N i_1 i_2
  | N, Atop.XCHG, i_1, i_2 => some i_2

def Spec.iconcat_ : (numtype : NumType) → (N : Nat) → Num_ numtype → Num_ numtype → Option (iN N)
  | NumType.I32, N, i_1, i_2 => do
    let i ← Spec.extend__ (Spec.sizenn NumType.I32) N Sx.U i_1
    let i_3 ← Spec.extend__ (Spec.sizenn NumType.I32) N Sx.U i_2
    let c ← uN.mk? N (Spec.sizenn NumType.I32)
    let i_4 ← Spec.ishl_ N i_3 c
    Spec.ior_ N i i_4
  | NumType.I64, N, i_1, i_2 => do
    let i ← Spec.extend__ (Spec.sizenn NumType.I64) N Sx.U i_1
    let i_3 ← Spec.extend__ (Spec.sizenn NumType.I64) N Sx.U i_2
    let c ← uN.mk? N (Spec.sizenn NumType.I64)
    let i_4 ← Spec.ishl_ N i_3 c
    Spec.ior_ N i i_4
  | _, _, _, _ => none

def Spec.isplit_ : (numtype : NumType) → (N : Nat) → iN N → Option ((Num_ numtype) × (Num_ numtype))
  | NumType.I32, N, i_1 => do
    let c ← uN.mk? N (Spec.sizenn NumType.I32)
    let i ← Spec.ishr_ N Sx.U i_1 c
    some (Spec.wrap__ N (Spec.sizenn NumType.I32) i_1, Spec.wrap__ N (Spec.sizenn NumType.I32) i)
  | NumType.I64, N, i_1 => do
    let c ← uN.mk? N (Spec.sizenn NumType.I64)
    let i ← Spec.ishr_ N Sx.U i_1 c
    some (Spec.wrap__ N (Spec.sizenn NumType.I64) i_1, Spec.wrap__ N (Spec.sizenn NumType.I64) i)
  | _, _, _ => none

def Spec.wideop_ : (numtype : NumType) → (N : Nat) → Wideop_ numtype → iN N → iN N → Option (iN N)
  | NumType.I32, N, Wideop_.Inn.ADD128 h, i_1, i_2 => some (Spec.iadd_ N i_1 i_2)
  | NumType.I64, N, Wideop_.Inn.ADD128 h, i_1, i_2 => some (Spec.iadd_ N i_1 i_2)
  | NumType.I32, N, Wideop_.Inn.SUB128 h, i_1, i_2 => Spec.isub_ N i_1 i_2
  | NumType.I64, N, Wideop_.Inn.SUB128 h, i_1, i_2 => Spec.isub_ N i_1 i_2
  | _, _, _, _, _ => none

def Spec.wideop__ : (numtype : NumType) → Wideop_ numtype → Num_ numtype → Num_ numtype → Num_ numtype → Num_ numtype → Option ((Num_ numtype) × (Num_ numtype))
  | NumType.I32, wideop, i_1, i_2, i_3, i_4 => do
    let i ← Spec.iconcat_ NumType.I32 128 i_1 i_2
    let i_5 ← Spec.iconcat_ NumType.I32 128 i_3 i_4
    let i_6 ← Spec.wideop_ NumType.I32 128 wideop i i_5
    Spec.isplit_ NumType.I32 128 i_6
  | NumType.I64, wideop, i_1, i_2, i_3, i_4 => do
    let i ← Spec.iconcat_ NumType.I64 128 i_1 i_2
    let i_5 ← Spec.iconcat_ NumType.I64 128 i_3 i_4
    let i_6 ← Spec.wideop_ NumType.I64 128 wideop i i_5
    Spec.isplit_ NumType.I64 128 i_6
  | _, _, _, _, _, _ => none

def Spec.extwideop__ : (numtype : NumType) → ExtWideop_ numtype → Num_ numtype → Num_ numtype → Option ((Num_ numtype) × (Num_ numtype))
  | NumType.I32, ExtWideop_.Inn.MUL_WIDE sx h, i_1, i_2 => do
    let i ← Spec.extend__ (Spec.sizenn NumType.I32) 128 sx i_1
    let i_3 ← Spec.extend__ (Spec.sizenn NumType.I32) 128 sx i_2
    Spec.isplit_ NumType.I32 128 (Spec.imul_ 128 i i_3)
  | NumType.I64, ExtWideop_.Inn.MUL_WIDE sx h, i_1, i_2 => do
    let i ← Spec.extend__ (Spec.sizenn NumType.I64) 128 sx i_1
    let i_3 ← Spec.extend__ (Spec.sizenn NumType.I64) 128 sx i_2
    Spec.isplit_ NumType.I64 128 (Spec.imul_ 128 i i_3)
  | _, _, _, _ => none

end Wasm
