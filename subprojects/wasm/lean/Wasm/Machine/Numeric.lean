import Wasm.Machine.Vectors

/-!
# The instructions on numbers

What an instruction that only computes makes of the values on the stack. Where an operator has no result, the reason is found from its operands, which the source leaves out (spec 016 FR10, FR11).
-/

namespace Wasm.Machine

def numbers (nt : NumType) (why : Trap) : Option (List (Num_ nt)) → Computed
  | none => none
  | some [] => some (.error why)
  | some cs => some (.ok (cs.map (.CONST nt)))

/-- Why a division has no result. -/
def divisionTrap (nt : NumType) (c_2 : Num_ nt) : Trap := if bitsOf nt c_2 = some 0 then .divideByZero else .integerOverflow

/-- Why a number is no integer of a type. -/
def conversionTrap : (nt : NumType) → Num_ nt → Trap
  | .F32, .POS (.NAN _ _) | .F32, .NEG (.NAN _ _) | .F64, .POS (.NAN _ _) | .F64, .NEG (.NAN _ _) => .invalidConversion
  | _, _ => .integerOverflow

/-- What an instruction makes of the values on the stack: the results, and the values that stay. -/
def numeric (P : Choices) (i : Instr) (vs : List Val) : Option (Except Trap (List Val) × List Val) :=
  match i, vs with
  | .CONST nt c, vs => some (.ok [.CONST nt c], vs)
  | .UNOP nt op, v :: vs => do let c ← num? nt v; some (← numbers nt .integerOverflow (Spec.unop_ P nt op c), vs)
  | .BINOP nt op, v_2 :: v_1 :: vs => do
    let c_1 ← num? nt v_1
    let c_2 ← num? nt v_2
    some (← numbers nt (divisionTrap nt c_2) (Spec.binop_ P nt op c_1 c_2), vs)
  | .TESTOP nt op, v :: vs => do let c ← num? nt v; let b ← Spec.testop_ nt op c; some (.ok [.CONST .I32 b], vs)
  | .RELOP nt op, v_2 :: v_1 :: vs => do
    let c_1 ← num? nt v_1
    let c_2 ← num? nt v_2
    let b ← Spec.relop_ nt op c_1 c_2
    some (.ok [.CONST .I32 b], vs)
  | .CVTOP nt_2 nt_1 op, v :: vs => do
    let c ← num? nt_1 v
    some (← numbers nt_2 (conversionTrap nt_1 c) (Spec.cvtop__ P nt_1 nt_2 op c), vs)
  | i, vs => vectorial P i vs

end Wasm.Machine
