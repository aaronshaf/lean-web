import Wasm.Gen.SyntaxTypes

/-!
Generated from `specification/wasm-latest/1.3-syntax.instructions.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `num_` -/
@[reducible] def Num_ : NumType → Type
  | NumType.I32 => uN (Spec.size NumType.I32)
  | NumType.I64 => uN (Spec.size NumType.I64)
  | NumType.F32 => fN (Spec.size NumType.F32)
  | NumType.F64 => fN (Spec.size NumType.F64)

instance : (a1 : NumType) → DecidableEq (Num_ a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (uN (Spec.size NumType.I32)))
  | NumType.I64 => inferInstanceAs (DecidableEq (uN (Spec.size NumType.I64)))
  | NumType.F32 => inferInstanceAs (DecidableEq (fN (Spec.size NumType.F32)))
  | NumType.F64 => inferInstanceAs (DecidableEq (fN (Spec.size NumType.F64)))

abbrev Pack_ (pnn : Pnn) := iN (Spec.psizenn pnn)

/-- `lane_` -/
@[reducible] def Lane_ : LaneType → Type
  | LaneType.I32 => uN (Spec.lsize LaneType.I32)
  | LaneType.I64 => uN (Spec.lsize LaneType.I64)
  | LaneType.I8 => uN (Spec.lsize LaneType.I8)
  | LaneType.I16 => uN (Spec.lsize LaneType.I16)
  | LaneType.F32 => fN (Spec.size NumType.F32)
  | LaneType.F64 => fN (Spec.size NumType.F64)

instance : (a1 : LaneType) → DecidableEq (Lane_ a1)
  | LaneType.I32 => inferInstanceAs (DecidableEq (uN (Spec.lsize LaneType.I32)))
  | LaneType.I64 => inferInstanceAs (DecidableEq (uN (Spec.lsize LaneType.I64)))
  | LaneType.I8 => inferInstanceAs (DecidableEq (uN (Spec.lsize LaneType.I8)))
  | LaneType.I16 => inferInstanceAs (DecidableEq (uN (Spec.lsize LaneType.I16)))
  | LaneType.F32 => inferInstanceAs (DecidableEq (fN (Spec.size NumType.F32)))
  | LaneType.F64 => inferInstanceAs (DecidableEq (fN (Spec.size NumType.F64)))

abbrev Vec_ (vnn : Vnn) := vN (Spec.vsizenn vnn)

/-- `lit_` -/
@[reducible] def Lit_ : StorageType → Type
  | StorageType.I32 => uN 32
  | StorageType.I64 => uN 64
  | StorageType.F32 => fN 32
  | StorageType.F64 => fN 64
  | StorageType.V128 => uN 128
  | StorageType.I8 => uN (Spec.psize PackType.I8)
  | StorageType.I16 => uN (Spec.psize PackType.I16)
  | StorageType.REF _ _ => Empty
  | StorageType.BOT => Empty

instance : (a1 : StorageType) → DecidableEq (Lit_ a1)
  | StorageType.I32 => inferInstanceAs (DecidableEq (uN 32))
  | StorageType.I64 => inferInstanceAs (DecidableEq (uN 64))
  | StorageType.F32 => inferInstanceAs (DecidableEq (fN 32))
  | StorageType.F64 => inferInstanceAs (DecidableEq (fN 64))
  | StorageType.V128 => inferInstanceAs (DecidableEq (uN 128))
  | StorageType.I8 => inferInstanceAs (DecidableEq (uN (Spec.psize PackType.I8)))
  | StorageType.I16 => inferInstanceAs (DecidableEq (uN (Spec.psize PackType.I16)))
  | StorageType.REF _ _ => inferInstanceAs (DecidableEq Empty)
  | StorageType.BOT => inferInstanceAs (DecidableEq Empty)

abbrev Sz.mk_ok (i : Nat) : Prop :=
  ((i = 8 ∨ i = 16) ∨ i = 32) ∨ i = 64

/-- `sz` -/
structure Sz : Type where
  mk ::
  i : Nat
  h : Sz.mk_ok i
deriving DecidableEq

/-- `sx` -/
inductive Sx : Type where
  | U
  | S
deriving DecidableEq

abbrev UnOp.Inn.EXTEND_ok (inn : Inn) (sz : Sz) : Prop :=
  sz.i < Spec.sizenn inn.toNumType

/-- `unop_` -/
inductive UnOp.Inn (inn : Inn) : Type where
  | CLZ
  | CTZ
  | POPCNT
  | EXTEND (sz : Sz) (h : UnOp.Inn.EXTEND_ok inn sz)
deriving DecidableEq

/-- `unop_` -/
inductive UnOp.Fnn (fnn : Fnn) : Type where
  | ABS
  | NEG
  | SQRT
  | CEIL
  | FLOOR
  | TRUNC
  | NEAREST
deriving DecidableEq

/-- `unop_` -/
@[reducible] def UnOp : NumType → Type
  | NumType.I32 => UnOp.Inn AddrType.I32
  | NumType.I64 => UnOp.Inn AddrType.I64
  | NumType.F32 => UnOp.Fnn Fnn.F32
  | NumType.F64 => UnOp.Fnn Fnn.F64

instance : (a1 : NumType) → DecidableEq (UnOp a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (UnOp.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (UnOp.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq (UnOp.Fnn Fnn.F32))
  | NumType.F64 => inferInstanceAs (DecidableEq (UnOp.Fnn Fnn.F64))

/-- `binop_` -/
inductive BinOp.Inn (inn : Inn) : Type where
  | ADD
  | SUB
  | MUL
  | DIV (sx : Sx)
  | REM (sx : Sx)
  | AND
  | OR
  | XOR
  | SHL
  | SHR (sx : Sx)
  | ROTL
  | ROTR
deriving DecidableEq

/-- `binop_` -/
inductive BinOp.Fnn (fnn : Fnn) : Type where
  | ADD
  | SUB
  | MUL
  | DIV
  | MIN
  | MAX
  | COPYSIGN
deriving DecidableEq

/-- `binop_` -/
@[reducible] def BinOp : NumType → Type
  | NumType.I32 => BinOp.Inn AddrType.I32
  | NumType.I64 => BinOp.Inn AddrType.I64
  | NumType.F32 => BinOp.Fnn Fnn.F32
  | NumType.F64 => BinOp.Fnn Fnn.F64

instance : (a1 : NumType) → DecidableEq (BinOp a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (BinOp.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (BinOp.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq (BinOp.Fnn Fnn.F32))
  | NumType.F64 => inferInstanceAs (DecidableEq (BinOp.Fnn Fnn.F64))

abbrev Wideop_.Inn.ADD128_ok (inn : Inn) : Prop :=
  Spec.sizenn inn.toNumType = 64

abbrev Wideop_.Inn.SUB128_ok (inn : Inn) : Prop :=
  Spec.sizenn inn.toNumType = 64

/-- `wideop_` -/
inductive Wideop_.Inn (inn : Inn) : Type where
  | ADD128 (h : Wideop_.Inn.ADD128_ok inn)
  | SUB128 (h : Wideop_.Inn.SUB128_ok inn)
deriving DecidableEq

/-- `wideop_` -/
@[reducible] def Wideop_ : NumType → Type
  | NumType.I32 => Wideop_.Inn AddrType.I32
  | NumType.I64 => Wideop_.Inn AddrType.I64
  | NumType.F32 => Empty
  | NumType.F64 => Empty

instance : (a1 : NumType) → DecidableEq (Wideop_ a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (Wideop_.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (Wideop_.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq Empty)
  | NumType.F64 => inferInstanceAs (DecidableEq Empty)

abbrev ExtWideop_.Inn.MUL_WIDE_ok (inn : Inn) (sx : Sx) : Prop :=
  Spec.sizenn inn.toNumType = 64

/-- `extwideop_` -/
structure ExtWideop_.Inn (inn : Inn) : Type where
  MUL_WIDE ::
  sx : Sx
  h : ExtWideop_.Inn.MUL_WIDE_ok inn sx
deriving DecidableEq

/-- `extwideop_` -/
@[reducible] def ExtWideop_ : NumType → Type
  | NumType.I32 => ExtWideop_.Inn AddrType.I32
  | NumType.I64 => ExtWideop_.Inn AddrType.I64
  | NumType.F32 => Empty
  | NumType.F64 => Empty

instance : (a1 : NumType) → DecidableEq (ExtWideop_ a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (ExtWideop_.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (ExtWideop_.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq Empty)
  | NumType.F64 => inferInstanceAs (DecidableEq Empty)

/-- `testop_` -/
structure TestOp.Inn (inn : Inn) : Type where
  EQZ ::
deriving DecidableEq

/-- `testop_` -/
@[reducible] def TestOp : NumType → Type
  | NumType.I32 => TestOp.Inn AddrType.I32
  | NumType.I64 => TestOp.Inn AddrType.I64
  | NumType.F32 => Empty
  | NumType.F64 => Empty

instance : (a1 : NumType) → DecidableEq (TestOp a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (TestOp.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (TestOp.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq Empty)
  | NumType.F64 => inferInstanceAs (DecidableEq Empty)

/-- `relop_` -/
inductive RelOp.Inn (inn : Inn) : Type where
  | EQ
  | NE
  | LT (sx : Sx)
  | GT (sx : Sx)
  | LE (sx : Sx)
  | GE (sx : Sx)
deriving DecidableEq

/-- `relop_` -/
inductive RelOp.Fnn (fnn : Fnn) : Type where
  | EQ
  | NE
  | LT
  | GT
  | LE
  | GE
deriving DecidableEq

/-- `relop_` -/
@[reducible] def RelOp : NumType → Type
  | NumType.I32 => RelOp.Inn AddrType.I32
  | NumType.I64 => RelOp.Inn AddrType.I64
  | NumType.F32 => RelOp.Fnn Fnn.F32
  | NumType.F64 => RelOp.Fnn Fnn.F64

instance : (a1 : NumType) → DecidableEq (RelOp a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (RelOp.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (RelOp.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq (RelOp.Fnn Fnn.F32))
  | NumType.F64 => inferInstanceAs (DecidableEq (RelOp.Fnn Fnn.F64))

abbrev CvtOp.Inn_Inn.EXTEND_ok (inn_1 : Inn) (inn_2 : Inn) (sx : Sx) : Prop :=
  Spec.sizenn1 inn_1.toNumType < Spec.sizenn2 inn_2.toNumType

abbrev CvtOp.Inn_Inn.WRAP_ok (inn_1 : Inn) (inn_2 : Inn) : Prop :=
  Spec.sizenn1 inn_1.toNumType > Spec.sizenn2 inn_2.toNumType

abbrev CvtOp.Inn_Fnn.REINTERPRET_ok (inn_1 : Inn) (fnn_2 : Fnn) : Prop :=
  Spec.sizenn1 inn_1.toNumType = Spec.sizenn2 fnn_2.toNumType

abbrev CvtOp.Fnn_Inn.REINTERPRET_ok (fnn_1 : Fnn) (inn_2 : Inn) : Prop :=
  Spec.sizenn1 fnn_1.toNumType = Spec.sizenn2 inn_2.toNumType

abbrev CvtOp.Fnn_Fnn.PROMOTE_ok (fnn_1 : Fnn) (fnn_2 : Fnn) : Prop :=
  Spec.sizenn1 fnn_1.toNumType < Spec.sizenn2 fnn_2.toNumType

abbrev CvtOp.Fnn_Fnn.DEMOTE_ok (fnn_1 : Fnn) (fnn_2 : Fnn) : Prop :=
  Spec.sizenn1 fnn_1.toNumType > Spec.sizenn2 fnn_2.toNumType

/-- `cvtop__` -/
inductive CvtOp.Inn_Inn (inn_1 : Inn) (inn_2 : Inn) : Type where
  | EXTEND (sx : Sx) (h : CvtOp.Inn_Inn.EXTEND_ok inn_1 inn_2 sx)
  | WRAP (h : CvtOp.Inn_Inn.WRAP_ok inn_1 inn_2)
deriving DecidableEq

/-- `cvtop__` -/
inductive CvtOp.Inn_Fnn (inn_1 : Inn) (fnn_2 : Fnn) : Type where
  | CONVERT (sx : Sx)
  | REINTERPRET (h : CvtOp.Inn_Fnn.REINTERPRET_ok inn_1 fnn_2)
deriving DecidableEq

/-- `cvtop__` -/
inductive CvtOp.Fnn_Inn (fnn_1 : Fnn) (inn_2 : Inn) : Type where
  | TRUNC (sx : Sx)
  | TRUNC_SAT (sx : Sx)
  | REINTERPRET (h : CvtOp.Fnn_Inn.REINTERPRET_ok fnn_1 inn_2)
deriving DecidableEq

/-- `cvtop__` -/
inductive CvtOp.Fnn_Fnn (fnn_1 : Fnn) (fnn_2 : Fnn) : Type where
  | PROMOTE (h : CvtOp.Fnn_Fnn.PROMOTE_ok fnn_1 fnn_2)
  | DEMOTE (h : CvtOp.Fnn_Fnn.DEMOTE_ok fnn_1 fnn_2)
deriving DecidableEq

/-- `cvtop__` -/
@[reducible] def CvtOp : NumType → NumType → Type
  | NumType.I32, NumType.I32 => CvtOp.Inn_Inn AddrType.I32 AddrType.I32
  | NumType.I32, NumType.I64 => CvtOp.Inn_Inn AddrType.I32 AddrType.I64
  | NumType.I64, NumType.I32 => CvtOp.Inn_Inn AddrType.I64 AddrType.I32
  | NumType.I64, NumType.I64 => CvtOp.Inn_Inn AddrType.I64 AddrType.I64
  | NumType.I32, NumType.F32 => CvtOp.Inn_Fnn AddrType.I32 Fnn.F32
  | NumType.I32, NumType.F64 => CvtOp.Inn_Fnn AddrType.I32 Fnn.F64
  | NumType.I64, NumType.F32 => CvtOp.Inn_Fnn AddrType.I64 Fnn.F32
  | NumType.I64, NumType.F64 => CvtOp.Inn_Fnn AddrType.I64 Fnn.F64
  | NumType.F32, NumType.I32 => CvtOp.Fnn_Inn Fnn.F32 AddrType.I32
  | NumType.F32, NumType.I64 => CvtOp.Fnn_Inn Fnn.F32 AddrType.I64
  | NumType.F64, NumType.I32 => CvtOp.Fnn_Inn Fnn.F64 AddrType.I32
  | NumType.F64, NumType.I64 => CvtOp.Fnn_Inn Fnn.F64 AddrType.I64
  | NumType.F32, NumType.F32 => CvtOp.Fnn_Fnn Fnn.F32 Fnn.F32
  | NumType.F32, NumType.F64 => CvtOp.Fnn_Fnn Fnn.F32 Fnn.F64
  | NumType.F64, NumType.F32 => CvtOp.Fnn_Fnn Fnn.F64 Fnn.F32
  | NumType.F64, NumType.F64 => CvtOp.Fnn_Fnn Fnn.F64 Fnn.F64

instance : (a1 : NumType) → (a2 : NumType) → DecidableEq (CvtOp a1 a2)
  | NumType.I32, NumType.I32 => inferInstanceAs (DecidableEq (CvtOp.Inn_Inn AddrType.I32 AddrType.I32))
  | NumType.I32, NumType.I64 => inferInstanceAs (DecidableEq (CvtOp.Inn_Inn AddrType.I32 AddrType.I64))
  | NumType.I64, NumType.I32 => inferInstanceAs (DecidableEq (CvtOp.Inn_Inn AddrType.I64 AddrType.I32))
  | NumType.I64, NumType.I64 => inferInstanceAs (DecidableEq (CvtOp.Inn_Inn AddrType.I64 AddrType.I64))
  | NumType.I32, NumType.F32 => inferInstanceAs (DecidableEq (CvtOp.Inn_Fnn AddrType.I32 Fnn.F32))
  | NumType.I32, NumType.F64 => inferInstanceAs (DecidableEq (CvtOp.Inn_Fnn AddrType.I32 Fnn.F64))
  | NumType.I64, NumType.F32 => inferInstanceAs (DecidableEq (CvtOp.Inn_Fnn AddrType.I64 Fnn.F32))
  | NumType.I64, NumType.F64 => inferInstanceAs (DecidableEq (CvtOp.Inn_Fnn AddrType.I64 Fnn.F64))
  | NumType.F32, NumType.I32 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Inn Fnn.F32 AddrType.I32))
  | NumType.F32, NumType.I64 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Inn Fnn.F32 AddrType.I64))
  | NumType.F64, NumType.I32 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Inn Fnn.F64 AddrType.I32))
  | NumType.F64, NumType.I64 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Inn Fnn.F64 AddrType.I64))
  | NumType.F32, NumType.F32 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Fnn Fnn.F32 Fnn.F32))
  | NumType.F32, NumType.F64 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Fnn Fnn.F32 Fnn.F64))
  | NumType.F64, NumType.F32 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Fnn Fnn.F64 Fnn.F32))
  | NumType.F64, NumType.F64 => inferInstanceAs (DecidableEq (CvtOp.Fnn_Fnn Fnn.F64 Fnn.F64))

abbrev Dim.mk_ok (i : Nat) : Prop :=
  (((i = 1 ∨ i = 2) ∨ i = 4) ∨ i = 8) ∨ i = 16

/-- `dim` -/
structure Dim : Type where
  mk ::
  i : Nat
  h : Dim.mk_ok i
deriving DecidableEq

abbrev Shape.X_ok (lanetype : LaneType) (dim : Dim) : Prop :=
  Spec.lsize lanetype * dim.i = 128

/-- `shape` -/
structure Shape : Type where
  X ::
  lanetype : LaneType
  dim : Dim
  h : Shape.X_ok lanetype dim
deriving DecidableEq

def Spec.dim : Shape → Dim
  | Shape.X lnn M h => M

def Spec.lanetype : Shape → LaneType
  | Shape.X lnn M h => lnn

def Spec.unpackshape : Shape → NumType
  | Shape.X lnn M h => Spec.lunpack lnn

abbrev IShape.mk_ok (shape : Shape) : Prop :=
  (LaneType.toJnn? (Spec.lanetype shape)).isSome = true

/-- `ishape` -/
structure IShape : Type where
  mk ::
  shape : Shape
  h : IShape.mk_ok shape
deriving DecidableEq

abbrev BShape.mk_ok (shape : Shape) : Prop :=
  Spec.lanetype shape = LaneType.I8

/-- `bshape` -/
structure BShape : Type where
  mk ::
  shape : Shape
  h : BShape.mk_ok shape
deriving DecidableEq

/-- `zero` -/
structure ZeroOp : Type where
  ZERO ::
deriving DecidableEq

/-- `half` -/
inductive HalfOp : Type where
  | LOW
  | HIGH
deriving DecidableEq

/-- `vvunop` -/
structure VVUnOp : Type where
  NOT ::
deriving DecidableEq

/-- `vvbinop` -/
inductive VVBinOp : Type where
  | AND
  | ANDNOT
  | OR
  | XOR
deriving DecidableEq

/-- `vvternop` -/
structure VVTernOp : Type where
  BITSELECT ::
deriving DecidableEq

/-- `vvtestop` -/
structure VVTestOp : Type where
  ANY_TRUE ::
deriving DecidableEq

abbrev VUnOp.Jnn.POPCNT_ok (jnn : Jnn) (M : Dim) : Prop :=
  Spec.lsizenn jnn.toLaneType = 8

/-- `vunop_` -/
inductive VUnOp.Jnn (jnn : Jnn) (M : Dim) : Type where
  | ABS
  | NEG
  | POPCNT (h : VUnOp.Jnn.POPCNT_ok jnn M)
deriving DecidableEq

/-- `vunop_` -/
inductive VUnOp.Fnn (fnn : Fnn) (M : Dim) : Type where
  | ABS
  | NEG
  | SQRT
  | CEIL
  | FLOOR
  | TRUNC
  | NEAREST
deriving DecidableEq

/-- `vunop_` -/
@[reducible] def VUnOp : Shape → Type
  | Shape.X LaneType.I32 M h => VUnOp.Jnn Jnn.I32 M
  | Shape.X LaneType.I64 M h => VUnOp.Jnn Jnn.I64 M
  | Shape.X LaneType.I8 M h => VUnOp.Jnn Jnn.I8 M
  | Shape.X LaneType.I16 M h => VUnOp.Jnn Jnn.I16 M
  | Shape.X LaneType.F32 M h => VUnOp.Fnn Fnn.F32 M
  | Shape.X LaneType.F64 M h => VUnOp.Fnn Fnn.F64 M

instance : (a1 : Shape) → DecidableEq (VUnOp a1)
  | Shape.X LaneType.I32 M h => inferInstanceAs (DecidableEq (VUnOp.Jnn Jnn.I32 M))
  | Shape.X LaneType.I64 M h => inferInstanceAs (DecidableEq (VUnOp.Jnn Jnn.I64 M))
  | Shape.X LaneType.I8 M h => inferInstanceAs (DecidableEq (VUnOp.Jnn Jnn.I8 M))
  | Shape.X LaneType.I16 M h => inferInstanceAs (DecidableEq (VUnOp.Jnn Jnn.I16 M))
  | Shape.X LaneType.F32 M h => inferInstanceAs (DecidableEq (VUnOp.Fnn Fnn.F32 M))
  | Shape.X LaneType.F64 M h => inferInstanceAs (DecidableEq (VUnOp.Fnn Fnn.F64 M))

abbrev VBinOp.Jnn.ADD_SAT_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≤ 16

abbrev VBinOp.Jnn.SUB_SAT_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≤ 16

abbrev VBinOp.Jnn.MUL_ok (jnn : Jnn) (M : Dim) : Prop :=
  Spec.lsizenn jnn.toLaneType ≥ 16

abbrev VBinOp.Jnn.AVGR_U_ok (jnn : Jnn) (M : Dim) : Prop :=
  Spec.lsizenn jnn.toLaneType ≤ 16

abbrev VBinOp.Jnn.Q15MULR_SAT_S_ok (jnn : Jnn) (M : Dim) : Prop :=
  Spec.lsizenn jnn.toLaneType = 16

abbrev VBinOp.Jnn.RELAXED_Q15MULR_S_ok (jnn : Jnn) (M : Dim) : Prop :=
  Spec.lsizenn jnn.toLaneType = 16

abbrev VBinOp.Jnn.MIN_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≤ 32

abbrev VBinOp.Jnn.MAX_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≤ 32

/-- `vbinop_` -/
inductive VBinOp.Jnn (jnn : Jnn) (M : Dim) : Type where
  | ADD
  | SUB
  | ADD_SAT (sx : Sx) (h : VBinOp.Jnn.ADD_SAT_ok jnn M sx)
  | SUB_SAT (sx : Sx) (h : VBinOp.Jnn.SUB_SAT_ok jnn M sx)
  | MUL (h : VBinOp.Jnn.MUL_ok jnn M)
  | AVGR_U (h : VBinOp.Jnn.AVGR_U_ok jnn M)
  | Q15MULR_SAT_S (h : VBinOp.Jnn.Q15MULR_SAT_S_ok jnn M)
  | RELAXED_Q15MULR_S (h : VBinOp.Jnn.RELAXED_Q15MULR_S_ok jnn M)
  | MIN (sx : Sx) (h : VBinOp.Jnn.MIN_ok jnn M sx)
  | MAX (sx : Sx) (h : VBinOp.Jnn.MAX_ok jnn M sx)
deriving DecidableEq

/-- `vbinop_` -/
inductive VBinOp.Fnn (fnn : Fnn) (M : Dim) : Type where
  | ADD
  | SUB
  | MUL
  | DIV
  | MIN
  | MAX
  | PMIN
  | PMAX
  | RELAXED_MIN
  | RELAXED_MAX
deriving DecidableEq

/-- `vbinop_` -/
@[reducible] def VBinOp : Shape → Type
  | Shape.X LaneType.I32 M h => VBinOp.Jnn Jnn.I32 M
  | Shape.X LaneType.I64 M h => VBinOp.Jnn Jnn.I64 M
  | Shape.X LaneType.I8 M h => VBinOp.Jnn Jnn.I8 M
  | Shape.X LaneType.I16 M h => VBinOp.Jnn Jnn.I16 M
  | Shape.X LaneType.F32 M h => VBinOp.Fnn Fnn.F32 M
  | Shape.X LaneType.F64 M h => VBinOp.Fnn Fnn.F64 M

instance : (a1 : Shape) → DecidableEq (VBinOp a1)
  | Shape.X LaneType.I32 M h => inferInstanceAs (DecidableEq (VBinOp.Jnn Jnn.I32 M))
  | Shape.X LaneType.I64 M h => inferInstanceAs (DecidableEq (VBinOp.Jnn Jnn.I64 M))
  | Shape.X LaneType.I8 M h => inferInstanceAs (DecidableEq (VBinOp.Jnn Jnn.I8 M))
  | Shape.X LaneType.I16 M h => inferInstanceAs (DecidableEq (VBinOp.Jnn Jnn.I16 M))
  | Shape.X LaneType.F32 M h => inferInstanceAs (DecidableEq (VBinOp.Fnn Fnn.F32 M))
  | Shape.X LaneType.F64 M h => inferInstanceAs (DecidableEq (VBinOp.Fnn Fnn.F64 M))

/-- `vternop_` -/
structure VTernOp.Jnn (jnn : Jnn) (M : Dim) : Type where
  RELAXED_LANESELECT ::
deriving DecidableEq

/-- `vternop_` -/
inductive VTernOp.Fnn (fnn : Fnn) (M : Dim) : Type where
  | RELAXED_MADD
  | RELAXED_NMADD
deriving DecidableEq

/-- `vternop_` -/
@[reducible] def VTernOp : Shape → Type
  | Shape.X LaneType.I32 M h => VTernOp.Jnn Jnn.I32 M
  | Shape.X LaneType.I64 M h => VTernOp.Jnn Jnn.I64 M
  | Shape.X LaneType.I8 M h => VTernOp.Jnn Jnn.I8 M
  | Shape.X LaneType.I16 M h => VTernOp.Jnn Jnn.I16 M
  | Shape.X LaneType.F32 M h => VTernOp.Fnn Fnn.F32 M
  | Shape.X LaneType.F64 M h => VTernOp.Fnn Fnn.F64 M

instance : (a1 : Shape) → DecidableEq (VTernOp a1)
  | Shape.X LaneType.I32 M h => inferInstanceAs (DecidableEq (VTernOp.Jnn Jnn.I32 M))
  | Shape.X LaneType.I64 M h => inferInstanceAs (DecidableEq (VTernOp.Jnn Jnn.I64 M))
  | Shape.X LaneType.I8 M h => inferInstanceAs (DecidableEq (VTernOp.Jnn Jnn.I8 M))
  | Shape.X LaneType.I16 M h => inferInstanceAs (DecidableEq (VTernOp.Jnn Jnn.I16 M))
  | Shape.X LaneType.F32 M h => inferInstanceAs (DecidableEq (VTernOp.Fnn Fnn.F32 M))
  | Shape.X LaneType.F64 M h => inferInstanceAs (DecidableEq (VTernOp.Fnn Fnn.F64 M))

/-- `vtestop_` -/
structure VTestOp.Jnn (jnn : Jnn) (M : Dim) : Type where
  ALL_TRUE ::
deriving DecidableEq

/-- `vtestop_` -/
@[reducible] def VTestOp : Shape → Type
  | Shape.X LaneType.I32 M h => VTestOp.Jnn Jnn.I32 M
  | Shape.X LaneType.I64 M h => VTestOp.Jnn Jnn.I64 M
  | Shape.X LaneType.I8 M h => VTestOp.Jnn Jnn.I8 M
  | Shape.X LaneType.I16 M h => VTestOp.Jnn Jnn.I16 M
  | Shape.X LaneType.F32 _ _ => Empty
  | Shape.X LaneType.F64 _ _ => Empty

instance : (a1 : Shape) → DecidableEq (VTestOp a1)
  | Shape.X LaneType.I32 M h => inferInstanceAs (DecidableEq (VTestOp.Jnn Jnn.I32 M))
  | Shape.X LaneType.I64 M h => inferInstanceAs (DecidableEq (VTestOp.Jnn Jnn.I64 M))
  | Shape.X LaneType.I8 M h => inferInstanceAs (DecidableEq (VTestOp.Jnn Jnn.I8 M))
  | Shape.X LaneType.I16 M h => inferInstanceAs (DecidableEq (VTestOp.Jnn Jnn.I16 M))
  | Shape.X LaneType.F32 _ _ => inferInstanceAs (DecidableEq Empty)
  | Shape.X LaneType.F64 _ _ => inferInstanceAs (DecidableEq Empty)

abbrev VRelOp.Jnn.LT_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≠ 64 ∨ sx = Sx.S

abbrev VRelOp.Jnn.GT_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≠ 64 ∨ sx = Sx.S

abbrev VRelOp.Jnn.LE_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≠ 64 ∨ sx = Sx.S

abbrev VRelOp.Jnn.GE_ok (jnn : Jnn) (M : Dim) (sx : Sx) : Prop :=
  Spec.lsizenn jnn.toLaneType ≠ 64 ∨ sx = Sx.S

/-- `vrelop_` -/
inductive VRelOp.Jnn (jnn : Jnn) (M : Dim) : Type where
  | EQ
  | NE
  | LT (sx : Sx) (h : VRelOp.Jnn.LT_ok jnn M sx)
  | GT (sx : Sx) (h : VRelOp.Jnn.GT_ok jnn M sx)
  | LE (sx : Sx) (h : VRelOp.Jnn.LE_ok jnn M sx)
  | GE (sx : Sx) (h : VRelOp.Jnn.GE_ok jnn M sx)
deriving DecidableEq

/-- `vrelop_` -/
inductive VRelOp.Fnn (fnn : Fnn) (M : Dim) : Type where
  | EQ
  | NE
  | LT
  | GT
  | LE
  | GE
deriving DecidableEq

/-- `vrelop_` -/
@[reducible] def VRelOp : Shape → Type
  | Shape.X LaneType.I32 M h => VRelOp.Jnn Jnn.I32 M
  | Shape.X LaneType.I64 M h => VRelOp.Jnn Jnn.I64 M
  | Shape.X LaneType.I8 M h => VRelOp.Jnn Jnn.I8 M
  | Shape.X LaneType.I16 M h => VRelOp.Jnn Jnn.I16 M
  | Shape.X LaneType.F32 M h => VRelOp.Fnn Fnn.F32 M
  | Shape.X LaneType.F64 M h => VRelOp.Fnn Fnn.F64 M

instance : (a1 : Shape) → DecidableEq (VRelOp a1)
  | Shape.X LaneType.I32 M h => inferInstanceAs (DecidableEq (VRelOp.Jnn Jnn.I32 M))
  | Shape.X LaneType.I64 M h => inferInstanceAs (DecidableEq (VRelOp.Jnn Jnn.I64 M))
  | Shape.X LaneType.I8 M h => inferInstanceAs (DecidableEq (VRelOp.Jnn Jnn.I8 M))
  | Shape.X LaneType.I16 M h => inferInstanceAs (DecidableEq (VRelOp.Jnn Jnn.I16 M))
  | Shape.X LaneType.F32 M h => inferInstanceAs (DecidableEq (VRelOp.Fnn Fnn.F32 M))
  | Shape.X LaneType.F64 M h => inferInstanceAs (DecidableEq (VRelOp.Fnn Fnn.F64 M))

/-- `vshiftop_` -/
inductive VShiftOp.Jnn (jnn : Jnn) (M : Dim) : Type where
  | SHL
  | SHR (sx : Sx)
deriving DecidableEq

/-- `vshiftop_` -/
@[reducible] def VShiftOp : IShape → Type
  | IShape.mk (Shape.X LaneType.I32 M h) h_1 => VShiftOp.Jnn Jnn.I32 M
  | IShape.mk (Shape.X LaneType.I64 M h) h_1 => VShiftOp.Jnn Jnn.I64 M
  | IShape.mk (Shape.X LaneType.I8 M h) h_1 => VShiftOp.Jnn Jnn.I8 M
  | IShape.mk (Shape.X LaneType.I16 M h) h_1 => VShiftOp.Jnn Jnn.I16 M
  | IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty

instance : (a1 : IShape) → DecidableEq (VShiftOp a1)
  | IShape.mk (Shape.X LaneType.I32 M h) h_1 => inferInstanceAs (DecidableEq (VShiftOp.Jnn Jnn.I32 M))
  | IShape.mk (Shape.X LaneType.I64 M h) h_1 => inferInstanceAs (DecidableEq (VShiftOp.Jnn Jnn.I64 M))
  | IShape.mk (Shape.X LaneType.I8 M h) h_1 => inferInstanceAs (DecidableEq (VShiftOp.Jnn Jnn.I8 M))
  | IShape.mk (Shape.X LaneType.I16 M h) h_1 => inferInstanceAs (DecidableEq (VShiftOp.Jnn Jnn.I16 M))
  | IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)

/-- `vswizzlop_` -/
inductive VSwizzleOp.Only (M : Dim) : Type where
  | SWIZZLE
  | RELAXED_SWIZZLE
deriving DecidableEq

/-- `vswizzlop_` -/
@[reducible] def VSwizzleOp : BShape → Type
  | BShape.mk (Shape.X LaneType.I8 M h) h_1 => VSwizzleOp.Only M
  | BShape.mk (Shape.X LaneType.I32 _ _) _ => Empty
  | BShape.mk (Shape.X LaneType.I64 _ _) _ => Empty
  | BShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | BShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | BShape.mk (Shape.X LaneType.I16 _ _) _ => Empty

instance : (a1 : BShape) → DecidableEq (VSwizzleOp a1)
  | BShape.mk (Shape.X LaneType.I8 M h) h_1 => inferInstanceAs (DecidableEq (VSwizzleOp.Only M))
  | BShape.mk (Shape.X LaneType.I32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | BShape.mk (Shape.X LaneType.I64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | BShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | BShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | BShape.mk (Shape.X LaneType.I16 _ _) _ => inferInstanceAs (DecidableEq Empty)

abbrev VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) (sx : Sx) : Prop :=
  16 ≤ 2 * Spec.lsizenn1 jnn_1.toLaneType ∧ (2 * Spec.lsizenn1 jnn_1.toLaneType = Spec.lsizenn2 jnn_2.toLaneType ∧ Spec.lsizenn2 jnn_2.toLaneType ≤ 32)

/-- `vextunop__` -/
structure VExtUnOp.Jnn_Jnn (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Type where
  EXTADD_PAIRWISE ::
  sx : Sx
  h : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok jnn_1 M_1 jnn_2 M_2 sx
deriving DecidableEq

/-- `vextunop__` -/
@[reducible] def VExtUnOp : IShape → IShape → Type
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.F32 _ _) _, _ => Empty
  | IShape.mk (Shape.X LaneType.F64 _ _) _, _ => Empty
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty

instance : (a1 : IShape) → (a2 : IShape) → DecidableEq (VExtUnOp a1 a2)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtUnOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F32 _ _) _, _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F64 _ _) _, _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)

abbrev VExtBinOp.Jnn_Jnn.EXTMUL_ok (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) (half : HalfOp) (sx : Sx) : Prop :=
  2 * Spec.lsizenn1 jnn_1.toLaneType = Spec.lsizenn2 jnn_2.toLaneType ∧ Spec.lsizenn2 jnn_2.toLaneType ≥ 16

abbrev VExtBinOp.Jnn_Jnn.DOT_S_ok (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Prop :=
  2 * Spec.lsizenn1 jnn_1.toLaneType = Spec.lsizenn2 jnn_2.toLaneType ∧ Spec.lsizenn2 jnn_2.toLaneType = 32

abbrev VExtBinOp.Jnn_Jnn.RELAXED_DOT_S_ok (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Prop :=
  2 * Spec.lsizenn1 jnn_1.toLaneType = Spec.lsizenn2 jnn_2.toLaneType ∧ Spec.lsizenn2 jnn_2.toLaneType = 16

/-- `vextbinop__` -/
inductive VExtBinOp.Jnn_Jnn (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Type where
  | EXTMUL (half : HalfOp) (sx : Sx) (h : VExtBinOp.Jnn_Jnn.EXTMUL_ok jnn_1 M_1 jnn_2 M_2 half sx)
  | DOT_S (h : VExtBinOp.Jnn_Jnn.DOT_S_ok jnn_1 M_1 jnn_2 M_2)
  | RELAXED_DOT_S (h : VExtBinOp.Jnn_Jnn.RELAXED_DOT_S_ok jnn_1 M_1 jnn_2 M_2)
deriving DecidableEq

/-- `vextbinop__` -/
@[reducible] def VExtBinOp : IShape → IShape → Type
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.F32 _ _) _, _ => Empty
  | IShape.mk (Shape.X LaneType.F64 _ _) _, _ => Empty
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty

instance : (a1 : IShape) → (a2 : IShape) → DecidableEq (VExtBinOp a1 a2)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtBinOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F32 _ _) _, _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F64 _ _) _, _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)

abbrev VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S_ok (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Prop :=
  4 * Spec.lsizenn1 jnn_1.toLaneType = Spec.lsizenn2 jnn_2.toLaneType ∧ Spec.lsizenn2 jnn_2.toLaneType = 32

/-- `vextternop__` -/
structure VExtTernOp.Jnn_Jnn (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Type where
  RELAXED_DOT_ADD_S ::
  h : VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S_ok jnn_1 M_1 jnn_2 M_2
deriving DecidableEq

/-- `vextternop__` -/
@[reducible] def VExtTernOp : IShape → IShape → Type
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.F32 _ _) _, _ => Empty
  | IShape.mk (Shape.X LaneType.F64 _ _) _, _ => Empty
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => Empty
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => Empty

instance : (a1 : IShape) → (a2 : IShape) → DecidableEq (VExtTernOp a1 a2)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2))
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3 => inferInstanceAs (DecidableEq (VExtTernOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2))
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I32 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I64 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F32 _ _) _, _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.F64 _ _) _, _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I8 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F32 _ _) _ => inferInstanceAs (DecidableEq Empty)
  | IShape.mk (Shape.X LaneType.I16 _ _) _, IShape.mk (Shape.X LaneType.F64 _ _) _ => inferInstanceAs (DecidableEq Empty)

abbrev VCvtOp.Jnn_Jnn.EXTEND_ok (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) (half : HalfOp) (sx : Sx) : Prop :=
  Spec.lsizenn2 jnn_2.toLaneType = 2 * Spec.lsizenn1 jnn_1.toLaneType

abbrev VCvtOp.Jnn_Fnn.CONVERT_ok (jnn_1 : Jnn) (M_1 : Dim) (fnn_2 : Fnn) (M_2 : Dim) (half? : Option HalfOp) (sx : Sx) : Prop :=
  (Spec.sizenn2 fnn_2.toNumType = Spec.lsizenn1 jnn_1.toLaneType ∧ Spec.lsizenn1 jnn_1.toLaneType = 32) ∧ half? = none ∨ Spec.sizenn2 fnn_2.toNumType = 2 * Spec.lsizenn1 jnn_1.toLaneType ∧ half? = some HalfOp.LOW

abbrev VCvtOp.Fnn_Inn.TRUNC_SAT_ok (fnn_1 : Fnn) (M_1 : Dim) (inn_2 : Inn) (M_2 : Dim) (sx : Sx) (zero? : Option ZeroOp) : Prop :=
  (Spec.sizenn1 fnn_1.toNumType = Spec.lsizenn2 inn_2.toLaneType ∧ Spec.lsizenn2 inn_2.toLaneType = 32) ∧ zero? = none ∨ Spec.sizenn1 fnn_1.toNumType = 2 * Spec.lsizenn2 inn_2.toLaneType ∧ zero? = some ZeroOp.ZERO

abbrev VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok (fnn_1 : Fnn) (M_1 : Dim) (inn_2 : Inn) (M_2 : Dim) (sx : Sx) (zero? : Option ZeroOp) : Prop :=
  (Spec.sizenn1 fnn_1.toNumType = Spec.lsizenn2 inn_2.toLaneType ∧ Spec.lsizenn2 inn_2.toLaneType = 32) ∧ zero? = none ∨ Spec.sizenn1 fnn_1.toNumType = 2 * Spec.lsizenn2 inn_2.toLaneType ∧ zero? = some ZeroOp.ZERO

abbrev VCvtOp.Fnn_Fnn.DEMOTE_ok (fnn_1 : Fnn) (M_1 : Dim) (fnn_2 : Fnn) (M_2 : Dim) (zero : ZeroOp) : Prop :=
  Spec.sizenn1 fnn_1.toNumType = 2 * Spec.sizenn2 fnn_2.toNumType

abbrev VCvtOp.Fnn_Fnn.PROMOTE_LOW_ok (fnn_1 : Fnn) (M_1 : Dim) (fnn_2 : Fnn) (M_2 : Dim) : Prop :=
  2 * Spec.sizenn1 fnn_1.toNumType = Spec.sizenn2 fnn_2.toNumType

/-- `vcvtop__` -/
structure VCvtOp.Jnn_Jnn (jnn_1 : Jnn) (M_1 : Dim) (jnn_2 : Jnn) (M_2 : Dim) : Type where
  EXTEND ::
  half : HalfOp
  sx : Sx
  h : VCvtOp.Jnn_Jnn.EXTEND_ok jnn_1 M_1 jnn_2 M_2 half sx
deriving DecidableEq

/-- `vcvtop__` -/
structure VCvtOp.Jnn_Fnn (jnn_1 : Jnn) (M_1 : Dim) (fnn_2 : Fnn) (M_2 : Dim) : Type where
  CONVERT ::
  half? : Option HalfOp
  sx : Sx
  h : VCvtOp.Jnn_Fnn.CONVERT_ok jnn_1 M_1 fnn_2 M_2 half? sx
deriving DecidableEq

/-- `vcvtop__` -/
inductive VCvtOp.Fnn_Inn (fnn_1 : Fnn) (M_1 : Dim) (inn_2 : Inn) (M_2 : Dim) : Type where
  | TRUNC_SAT (sx : Sx) (zero? : Option ZeroOp) (h : VCvtOp.Fnn_Inn.TRUNC_SAT_ok fnn_1 M_1 inn_2 M_2 sx zero?)
  | RELAXED_TRUNC (sx : Sx) (zero? : Option ZeroOp) (h : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok fnn_1 M_1 inn_2 M_2 sx zero?)
deriving DecidableEq

/-- `vcvtop__` -/
inductive VCvtOp.Fnn_Fnn (fnn_1 : Fnn) (M_1 : Dim) (fnn_2 : Fnn) (M_2 : Dim) : Type where
  | DEMOTE (zero : ZeroOp) (h : VCvtOp.Fnn_Fnn.DEMOTE_ok fnn_1 M_1 fnn_2 M_2 zero)
  | PROMOTE_LOW (h : VCvtOp.Fnn_Fnn.PROMOTE_LOW_ok fnn_1 M_1 fnn_2 M_2)
deriving DecidableEq

/-- `vcvtop__` -/
@[reducible] def VCvtOp : Shape → Shape → Type
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1 => VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F32 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I32 M_1 Fnn.F32 M_2
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F64 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I32 M_1 Fnn.F64 M_2
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F32 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I64 M_1 Fnn.F32 M_2
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F64 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I64 M_1 Fnn.F64 M_2
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F32 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I8 M_1 Fnn.F32 M_2
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F64 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I8 M_1 Fnn.F64 M_2
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F32 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I16 M_1 Fnn.F32 M_2
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F64 M_2 h_1 => VCvtOp.Jnn_Fnn Jnn.I16 M_1 Fnn.F64 M_2
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1 => VCvtOp.Fnn_Inn Fnn.F32 M_1 AddrType.I32 M_2
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1 => VCvtOp.Fnn_Inn Fnn.F32 M_1 AddrType.I64 M_2
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1 => VCvtOp.Fnn_Inn Fnn.F64 M_1 AddrType.I32 M_2
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1 => VCvtOp.Fnn_Inn Fnn.F64 M_1 AddrType.I64 M_2
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1 => VCvtOp.Fnn_Fnn Fnn.F32 M_1 Fnn.F32 M_2
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1 => VCvtOp.Fnn_Fnn Fnn.F32 M_1 Fnn.F64 M_2
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1 => VCvtOp.Fnn_Fnn Fnn.F64 M_1 Fnn.F32 M_2
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1 => VCvtOp.Fnn_Fnn Fnn.F64 M_1 Fnn.F64 M_2
  | Shape.X LaneType.F32 _ _, Shape.X LaneType.I8 _ _ => Empty
  | Shape.X LaneType.F32 _ _, Shape.X LaneType.I16 _ _ => Empty
  | Shape.X LaneType.F64 _ _, Shape.X LaneType.I8 _ _ => Empty
  | Shape.X LaneType.F64 _ _, Shape.X LaneType.I16 _ _ => Empty

instance : (a1 : Shape) → (a2 : Shape) → DecidableEq (VCvtOp a1 a2)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I32 M_2))
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I64 M_2))
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I8 M_2))
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I32 M_1 Jnn.I16 M_2))
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I32 M_2))
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I64 M_2))
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I8 M_2))
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I64 M_1 Jnn.I16 M_2))
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I32 M_2))
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I64 M_2))
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I8 M_2))
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I8 M_1 Jnn.I16 M_2))
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I32 M_2))
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I64 M_2))
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I8 M_2))
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Jnn Jnn.I16 M_1 Jnn.I16 M_2))
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I32 M_1 Fnn.F32 M_2))
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I32 M_1 Fnn.F64 M_2))
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I64 M_1 Fnn.F32 M_2))
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I64 M_1 Fnn.F64 M_2))
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I8 M_1 Fnn.F32 M_2))
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I8 M_1 Fnn.F64 M_2))
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I16 M_1 Fnn.F32 M_2))
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Jnn_Fnn Jnn.I16 M_1 Fnn.F64 M_2))
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Inn Fnn.F32 M_1 AddrType.I32 M_2))
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Inn Fnn.F32 M_1 AddrType.I64 M_2))
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Inn Fnn.F64 M_1 AddrType.I32 M_2))
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Inn Fnn.F64 M_1 AddrType.I64 M_2))
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Fnn Fnn.F32 M_1 Fnn.F32 M_2))
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Fnn Fnn.F32 M_1 Fnn.F64 M_2))
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Fnn Fnn.F64 M_1 Fnn.F32 M_2))
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1 => inferInstanceAs (DecidableEq (VCvtOp.Fnn_Fnn Fnn.F64 M_1 Fnn.F64 M_2))
  | Shape.X LaneType.F32 _ _, Shape.X LaneType.I8 _ _ => inferInstanceAs (DecidableEq Empty)
  | Shape.X LaneType.F32 _ _, Shape.X LaneType.I16 _ _ => inferInstanceAs (DecidableEq Empty)
  | Shape.X LaneType.F64 _ _, Shape.X LaneType.I8 _ _ => inferInstanceAs (DecidableEq Empty)
  | Shape.X LaneType.F64 _ _, Shape.X LaneType.I16 _ _ => inferInstanceAs (DecidableEq Empty)

/-- `memarg` -/
structure MemArg : Type where
  ALIGN : U32
  OFFSET : U64
deriving DecidableEq

abbrev LoadOp.Inn.mk_ok (inn : Inn) (sz : Sz) (sx : Sx) : Prop :=
  sz.i < Spec.sizenn inn.toNumType

/-- `loadop_` -/
structure LoadOp.Inn (inn : Inn) : Type where
  mk ::
  sz : Sz
  sx : Sx
  h : LoadOp.Inn.mk_ok inn sz sx
deriving DecidableEq

/-- `loadop_` -/
@[reducible] def LoadOp : NumType → Type
  | NumType.I32 => LoadOp.Inn AddrType.I32
  | NumType.I64 => LoadOp.Inn AddrType.I64
  | NumType.F32 => Empty
  | NumType.F64 => Empty

instance : (a1 : NumType) → DecidableEq (LoadOp a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (LoadOp.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (LoadOp.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq Empty)
  | NumType.F64 => inferInstanceAs (DecidableEq Empty)

abbrev StoreOp.Inn.mk_ok (inn : Inn) (sz : Sz) : Prop :=
  sz.i < Spec.sizenn inn.toNumType

/-- `storeop_` -/
structure StoreOp.Inn (inn : Inn) : Type where
  mk ::
  sz : Sz
  h : StoreOp.Inn.mk_ok inn sz
deriving DecidableEq

/-- `storeop_` -/
@[reducible] def StoreOp : NumType → Type
  | NumType.I32 => StoreOp.Inn AddrType.I32
  | NumType.I64 => StoreOp.Inn AddrType.I64
  | NumType.F32 => Empty
  | NumType.F64 => Empty

instance : (a1 : NumType) → DecidableEq (StoreOp a1)
  | NumType.I32 => inferInstanceAs (DecidableEq (StoreOp.Inn AddrType.I32))
  | NumType.I64 => inferInstanceAs (DecidableEq (StoreOp.Inn AddrType.I64))
  | NumType.F32 => inferInstanceAs (DecidableEq Empty)
  | NumType.F64 => inferInstanceAs (DecidableEq Empty)

abbrev VLoadOp.SHAPE_X_ok (vectype : VecType) (sz : Sz) (M : Dim) (sx : Sx) : Prop :=
  ((sz.i * M.i : Nat) : Rat) = (Spec.vsize vectype : Rat) / (2 : Rat) ∧ M.i > 1

abbrev VLoadOp.ZERO_ok (vectype : VecType) (sz : Sz) : Prop :=
  sz.i ≥ 32

/-- `vloadop_` -/
inductive VLoadOp (vectype : VecType) : Type where
  | SHAPE_X (sz : Sz) (M : Dim) (sx : Sx) (h : VLoadOp.SHAPE_X_ok vectype sz M sx)
  | SPLAT (sz : Sz)
  | ZERO (sz : Sz) (h : VLoadOp.ZERO_ok vectype sz)
deriving DecidableEq

/-- `atop` -/
inductive Atop : Type where
  | ADD
  | SUB
  | AND
  | OR
  | XOR
  | XCHG
deriving DecidableEq

/-- `blocktype` -/
inductive BlockType : Type where
  | RESULT (valtype? : Option ValType)
  | IDX (typeidx : TypeIdx)
deriving DecidableEq

/-- `catch` -/
inductive Catch : Type where
  | CATCH (tagidx : TagIdx) (labelidx : LabelIdx)
  | CATCH_REF (tagidx : TagIdx) (labelidx : LabelIdx)
  | CATCH_ALL (labelidx : LabelIdx)
  | CATCH_ALL_REF (labelidx : LabelIdx)
deriving DecidableEq

def Spec.memarg0 : MemArg :=
  { ALIGN := BitVec.ofNat 32 0, OFFSET := BitVec.ofNat 64 0 : MemArg }

def Spec.free_shape : Shape → Free
  | Shape.X lanetype dim h => Spec.free_lanetype lanetype

def Spec.free_blocktype : BlockType → Free
  | BlockType.RESULT valtype? => Spec.free_opt (valtype?.map Spec.free_valtype)
  | BlockType.IDX typeidx => Spec.free_typeidx typeidx

def Spec.free_catch : Catch → Free
  | Catch.CATCH tagidx labelidx => Spec.free_tagidx tagidx ++ Spec.free_labelidx labelidx
  | Catch.CATCH_REF tagidx labelidx => Spec.free_tagidx tagidx ++ Spec.free_labelidx labelidx
  | Catch.CATCH_ALL labelidx => Spec.free_labelidx labelidx
  | Catch.CATCH_ALL_REF labelidx => Spec.free_labelidx labelidx

def Spec.shift_labelidxs : List LabelIdx → Option (List LabelIdx)
  | [] => some []
  | i :: labelidx's => do
    if i.toNat = 0 then Spec.shift_labelidxs labelidx's
    else if 1 ≤ i.toNat then
      let c ← uN.mk? 32 (i.toNat - 1)
      let labelidxs ← Spec.shift_labelidxs labelidx's
      some ([c] ++ labelidxs)
    else none
termination_by structural x => x

end Wasm
