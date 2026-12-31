import Pdf.Function.Real
import Pdf.Gen.Data.Operators
import Pdf.Reader

/-!
# The programs of functions of type 4 (ISO 32000-2, 7.10.5)

They are written in a small part of PostScript (0xc9dd3baf): numbers, truth values, comments, and expressions that are only computed if
something is true. What an operator does says the PostScript Language Reference, third edition, §8.2 (0xa594968f), and nothing else of
PostScript is needed (0xc120c740). Numbers are written as in PDF (0xb8e2aa70). Table 42 and annex B have the names of the operators.
-/

namespace Pdf.Calculator

open Pdf.Function (kept)

/-- What can be on the stack. -/
inductive Item where
  | boolean (value : Bool)
  | integer (value : Int)
  | real (value : Rat)
deriving DecidableEq, Repr, Inhabited

/-- An integer, as one if it has no more than 32 bits, and as a real otherwise. -/
def Item.ofInt (n : Int) : Item := if -2 ^ 31 ≤ n && n < 2 ^ 31 then .integer n else .real n

/-- The number that an item is. -/
def Item.number? : Item → Option Rat
  | .integer n => some n
  | .real x => some x
  | .boolean _ => none

/-- The items, with the last one first. -/
abbrev Stack := List Item

abbrev Result := Except FunctionFailure Stack

/-! ## Operators (annex B) -/

/-- What an operator makes of the last number. -/
def one (integer : Int → Except FunctionFailure Item) (real : Rat → Except FunctionFailure Rat) : Stack → Result
  | .integer n :: rest => return (← integer n) :: rest
  | .real x :: rest => return .real (← real x) :: rest
  | [] => .error .stackUnderflow
  | _ => .error .typeCheck

/-- The same for one whose result is always a real. -/
def toReal (f : Rat → Except FunctionFailure Rat) : Stack → Result := one (fun n => (f n).map .real) f

/-- What an operator makes of the last two numbers: of two integers an integer, if it can. -/
def two (integer : Int → Int → Int) (real : Rat → Rat → Rat) : Stack → Result
  | .integer b :: .integer a :: rest => .ok (.ofInt (integer a b) :: rest)
  | b :: a :: rest =>
    match a.number?, b.number? with
    | some a, some b => return .real (← kept (real a b)) :: rest
    | _, _ => .error .typeCheck
  | _ => .error .stackUnderflow

/-- One of two numbers whose result is always a real. -/
def twoToReal (f : Rat → Rat → Except FunctionFailure Rat) : Stack → Result
  | b :: a :: rest =>
    match a.number?, b.number? with
    | some a, some b => return .real (← f a b) :: rest
    | _, _ => .error .typeCheck
  | _ => .error .stackUnderflow

/-- One for two integers only, the second of which is not 0. -/
def dividing (f : Int → Int → Int) : Stack → Result
  | .integer b :: .integer a :: rest =>
    -- The greatest quotient is none that has 32 bits.
    if b = 0 || f a b ≥ 2 ^ 31 then .error .undefinedResult else .ok (.integer (f a b) :: rest)
  | _ :: _ :: _ => .error .typeCheck
  | _ => .error .stackUnderflow

/-- A comparison of two numbers by their value, whichever of the two types they have. -/
def comparing (f : Rat → Rat → Bool) : Stack → Result
  | b :: a :: rest =>
    match a.number?, b.number? with
    | some a, some b => .ok (.boolean (f a b) :: rest)
    | _, _ => .error .typeCheck
  | _ => .error .stackUnderflow

/-- Whether two items are equal. Numbers are by their values, and a truth value is no number. -/
def areEqual (a b : Item) : Bool :=
  match a.number?, b.number? with
  | some a, some b => a == b
  | _, _ => a = b

/-- The 32 bits of an integer in two's complement, and the integer that such bits are. -/
def bitsOf (n : Int) : Nat := (n % 2 ^ 32).toNat
def ofBits (n : Nat) : Int := if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

/-- An operator for two truth values, or for the bits of two integers. -/
def logical (truth : Bool → Bool → Bool) (bits : Nat → Nat → Nat) : Stack → Result
  | .boolean b :: .boolean a :: rest => .ok (.boolean (truth a b) :: rest)
  | .integer b :: .integer a :: rest => .ok (.integer (ofBits (bits (bitsOf a) (bitsOf b))) :: rest)
  | _ :: _ :: _ => .error .typeCheck
  | _ => .error .stackUnderflow

/-- A natural number that says how many items an operator is for, and what is below it. -/
def counted : Stack → Except FunctionFailure (Nat × Stack)
  | .integer n :: rest => if 0 ≤ n then .ok (n.toNat, rest) else .error .rangeCheck
  | [] => .error .stackUnderflow
  | _ => .error .typeCheck

/-- What each operator does, but for the two that have expressions. -/
def operator? : String → Option (Stack → Result)
  | "add" => some (two (· + ·) (· + ·))
  | "sub" => some (two (· - ·) (· - ·))
  | "mul" => some (two (· * ·) (· * ·))
  -- The quotient is a real, also of two integers.
  | "div" => some (twoToReal fun a b => if b = 0 then .error .undefinedResult else kept (a / b))
  | "idiv" => some (dividing Int.tdiv)
  -- The rest has the sign of what is divided.
  | "mod" => some (dividing Int.tmod)
  -- Of the least integer these are reals.
  | "neg" => some (one (fun n => .ok (.ofInt (-n))) fun x => .ok (-x))
  | "abs" => some (one (fun n => .ok (.ofInt n.natAbs)) fun x => .ok (if x < 0 then -x else x))
  -- These four give what they were given, a real or an integer.
  | "ceiling" => some (one (fun n => .ok (.integer n)) fun x => .ok x.ceil)
  | "floor" => some (one (fun n => .ok (.integer n)) fun x => .ok x.floor)
  -- Of two that are as near the greater one.
  | "round" => some (one (fun n => .ok (.integer n)) fun x => .ok (x + 1 / 2).floor)
  | "truncate" => some (one (fun n => .ok (.integer n)) fun x => .ok (truncated x))
  | "sqrt" => some (toReal Function.squareRoot)
  | "sin" => some (toReal Function.sine)
  | "cos" => some (toReal Function.cosine)
  | "atan" => some (twoToReal Function.angleOf)
  | "exp" => some (twoToReal Function.power)
  | "ln" => some (toReal Function.ln)
  | "log" => some (toReal Function.log)
  | "cvi" => some fun
    | .real x :: rest =>
      let n := truncated x
      if -2 ^ 31 ≤ n && n < 2 ^ 31 then .ok (.integer n :: rest) else .error .rangeCheck
    | stack => one (fun n => .ok (.integer n)) .ok stack
  | "cvr" => some (toReal .ok)
  | "eq" => some fun
    | b :: a :: rest => .ok (.boolean (areEqual a b) :: rest)
    | _ => .error .stackUnderflow
  | "ne" => some fun
    | b :: a :: rest => .ok (.boolean (!areEqual a b) :: rest)
    | _ => .error .stackUnderflow
  | "gt" => some (comparing (· > ·))
  | "ge" => some (comparing (· ≥ ·))
  | "lt" => some (comparing (· < ·))
  | "le" => some (comparing (· ≤ ·))
  | "and" => some (logical and (· &&& ·))
  | "or" => some (logical or (· ||| ·))
  | "xor" => some (logical xor (· ^^^ ·))
  | "not" => some fun
    | .boolean a :: rest => .ok (.boolean (!a) :: rest)
    | .integer a :: rest => .ok (.integer (-a - 1) :: rest)
    | [] => .error .stackUnderflow
    | _ => .error .typeCheck
  -- To the left, or to the right for a number below 0. What comes in is 0 on both sides.
  | "bitshift" => some fun
    | .integer shift :: .integer a :: rest =>
      let bits := if shift ≥ 32 || shift ≤ -32 then 0
        else if 0 ≤ shift then (bitsOf a <<< shift.toNat) % 2 ^ 32 else bitsOf a >>> (-shift).toNat
      .ok (.integer (ofBits bits) :: rest)
    | _ :: _ :: _ => .error .typeCheck
    | _ => .error .stackUnderflow
  | "true" => some fun stack => .ok (.boolean true :: stack)
  | "false" => some fun stack => .ok (.boolean false :: stack)
  | "pop" => some fun
    | _ :: rest => .ok rest
    | [] => .error .stackUnderflow
  | "exch" => some fun
    | b :: a :: rest => .ok (a :: b :: rest)
    | _ => .error .stackUnderflow
  | "dup" => some fun
    | a :: rest => .ok (a :: a :: rest)
    | [] => .error .stackUnderflow
  | "copy" => some fun stack => do
    let (n, rest) ← counted stack
    if rest.length < n then throw .stackUnderflow
    return rest.take n ++ rest
  -- The last item has the number 0.
  | "index" => some fun stack => do
    let (n, rest) ← counted stack
    match rest[n]? with
    | some item => return item :: rest
    | none => throw .stackUnderflow
  -- The last items of a number of them come to the front, so many times, and for a number below 0 the first ones to the end.
  | "roll" => some fun
    | .integer times :: rest => do
      let (n, rest) ← counted rest
      if rest.length < n then throw .stackUnderflow
      let own := rest.take n
      let last := (times % (n : Int)).toNat
      return own.drop last ++ own.take last ++ rest.drop n
    | _ :: _ :: _ => .error .typeCheck
    | _ => .error .stackUnderflow
  | _ => none
where
  truncated (x : Rat) : Int := if x < 0 then x.ceil else x.floor

/-- Table 42 has an operator of this name, each kind of operators in a list of its own, which are the sections of annex B. -/
def IsOperator (name : String) : Prop :=
  ∃ one ∈ Gen.arithmeticOperators ++ Gen.relationalOperators ++ Gen.conditionalOperators ++ Gen.stackOperators, one.name = name

/-- spec 070 FR9: the operators that a program can have are those of table 42, with the two that take expressions, and no others. -/
theorem operators_are_those_of_the_table (name : String) : (operator? name).isSome ∨ name = "if" ∨ name = "ifelse" ↔ IsOperator name := by
  constructor
  · rintro (h | rfl | rfl)
    · unfold operator? at h
      split at h <;> first
        | (simp [IsOperator, Gen.arithmeticOperators, Gen.relationalOperators, Gen.conditionalOperators, Gen.stackOperators]; done)
        | simp at h
    all_goals simp [IsOperator, Gen.arithmeticOperators, Gen.relationalOperators, Gen.conditionalOperators, Gen.stackOperators]
  · rintro ⟨one, isThere, rfl⟩
    have all : ∀ one ∈ Gen.arithmeticOperators ++ Gen.relationalOperators ++ Gen.conditionalOperators ++ Gen.stackOperators,
        one.name = "if" ∨ one.name = "ifelse" ∨ one.name ∈ ["add", "sub", "mul", "div", "idiv", "mod", "neg", "abs", "ceiling", "floor",
          "round", "truncate", "sqrt", "sin",
          "cos", "atan", "exp", "ln", "log", "cvi", "cvr", "eq", "ne", "gt", "ge", "lt", "le", "and", "or", "xor", "not", "bitshift", "true", "false", "pop", "exch", "dup",
          "copy", "index", "roll"] := by decide +kernel
    rcases all one isThere with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · refine .inl ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> rfl

/-! ## Programs -/

/-- A part of a program. -/
inductive Instruction where
  | push (item : Item)
  | operator (does : Stack → Result)
  /-- `if` and `ifelse`: the first expression where the last item is true, and the second one where it is false. -/
  | choice (first second : List Instruction)
deriving Inhabited

/-- What is between two braces that are open: the parts so far, the last first, and the expressions behind them that no `if` has taken yet,
the last first. -/
structure Block where
  before : List Instruction := []
  expressions : List (List Instruction) := []

/-- Put a word into a block (0xe67922f0). An expression is no value (0x0e1a823f): behind it there has to be another one, `if` or
`ifelse`. -/
def Block.with? (block : Block) (word : List UInt8) : Option Block :=
  match block.expressions, text word with
  | [first], "if" => some { before := .choice first [] :: block.before }
  | [second, first], "ifelse" => some { before := .choice first second :: block.before }
  | [], name =>
    let instruction := (integer? word).map (.push <| .ofInt ·) <|> (real? word).map (.push <| .real ·) <|> (operator? name).map .operator
    instruction.map fun one => { before := one :: block.before }
  | _, _ => none

/-- A program from a place behind its first brace on. All of it is between two braces (0x8b92369f), with nothing behind the last one.
`blocks` are the open ones, the innermost first, and no more than `atMost`; a writer has no more than 255 (0xb13a4cc4). -/
def programAt (bytes : ByteArray) (atMost : Nat) : (fuel pos : Nat) → (blocks : List Block) → Except Stop (List Instruction)
  | 0, pos, _ => .error (.wrong ⟨pos, .program⟩)
  | fuel + 1, pos, blocks =>
    let pos := skip bytes bytes.size pos
    let wrong : Except Stop (List Instruction) := .error (.wrong ⟨pos, .program⟩)
    match blocks, bytes[pos]? with
    | block :: rest, some c =>
      if c == '{'.toUInt8 then
        if blocks.length < atMost then programAt bytes atMost fuel (pos + 1) ({} :: blocks) else .error (.limit "expressions in each other")
      else if c == '}'.toUInt8 then
        if !block.expressions.isEmpty then wrong
        else match rest with
          | [] => if skip bytes bytes.size (pos + 1) = bytes.size then .ok block.before.reverse else wrong
          | outer :: rest =>
            programAt bytes atMost fuel (pos + 1) ({ outer with expressions := block.before.reverse :: outer.expressions } :: rest)
      else
        let (word, next) := regular bytes Class.inFunction bytes.size pos []
        match block.with? word with
        | some block => programAt bytes atMost fuel next (block :: rest)
        | none => wrong
    | _, _ => wrong

/-- The program that the data of a function are. -/
def program (bytes : ByteArray) (limits : Limits := {}) : Except Stop (List Instruction) :=
  let start := skip bytes bytes.size 0
  if bytes[start]? = some '{'.toUInt8 then programAt bytes limits.depth (bytes.size + 1) (start + 1) [{}]
  else .error (.wrong ⟨start, .program⟩)

/-- How many items there can be on the stack (0xa48b70da, 0xa3f159f4). -/
def room : Nat := 100

mutual

/-- What a part of a program makes of the stack. -/
def Instruction.run : Instruction → Stack → Result
  | .push item, stack => checked (item :: stack)
  | .operator does, stack => do checked (← does stack)
  | .choice first second, stack =>
    match stack with
    | .boolean holds :: rest => if holds then runAll first rest else runAll second rest
    | [] => .error .stackUnderflow
    | _ => .error .typeCheck

def runAll : List Instruction → Stack → Result
  | [], stack => .ok stack
  | instruction :: rest, stack => do runAll rest (← instruction.run stack)

/-- More items than there is room for are an error. -/
def checked (stack : Stack) : Result := if stack.length ≤ room then .ok stack else .error .stackOverflow

end

end Pdf.Calculator
