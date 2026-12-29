import Fonts.Cff.Table
import Fonts.Outline

/-!
# Charstrings

The glyphs of a CFF font are programs: numbers go on a stack, and operators take them to draw lines and curves, to
declare hints and to compute (Adobe Technical Note #5177, "The Type 2 Charstring Format", whose section numbers these
are; CFF2, "CharString", has fewer operators and two for variations).

A program is run into the steps it takes, in order: the stems it declares, the masks, and the path. A program that the
format does not allow, or whose result it calls undefined, has none: what an engine makes of it is the engine's.
-/

namespace Fonts.Cff

/-- What a charstring does, one after the other. Coordinates are absolute. -/
inductive Step where
  /-- A horizontal stem, from its bottom edge to its top edge. A height of -20 or -21 means an edge hint (§4.3). -/
  | hstem (low high : Rat)
  /-- A vertical stem, from its left edge to its right edge. -/
  | vstem (low high : Rat)
  /-- Which of the stems count from here on, in the order they were declared. -/
  | hintmask (active : Array Bool)
  /-- Stems with a counter between them. -/
  | cntrmask (stems : Array Bool)
  /-- A new contour begins. -/
  | moveTo (x y : Rat)
  | lineTo (x y : Rat)
  | curveTo (x1 y1 x2 y2 x3 y3 : Rat)
  /-- The next two curves are a flex, which can be drawn as a line when it is less deep than so many hundredths of a
  pixel (§4.1, flex). -/
  | flex (depth : Rat)
deriving Repr, DecidableEq, Inhabited

/-! ## Random numbers -/

/-- A number "greater than zero and less than or equal to one" (§4.4, random). -/
abbrev Fraction := { r : Rat // 0 < r ∧ r ≤ 1 }

/-- One of 65,536 fractions. -/
def Fraction.of (n : Fin 0x10000) : Fraction :=
  ⟨((n.val + 1 : Nat) : Rat) / (0x10000 : Nat), by
    have h : (0 : Rat) < (0x10000 : Nat) := by decide +kernel
    have hn : (0 : Rat) < (n.val + 1 : Nat) := by exact_mod_cast Nat.succ_pos n.val
    refine ⟨by rw [Rat.div_def]; exact Rat.mul_pos hn (Rat.inv_pos.mpr h), ?_⟩
    refine Rat.le_of_mul_le_mul_right ?_ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h), Rat.one_mul]
    exact_mod_cast n.isLt⟩

/-- What `random` gives when nobody says something else: the k-th number of a generator that begins at a seed. The text asks
for "a pseudo random number" and does not say which. This is SplitMix64 (G. L. Steele, D. Lea and C. H. Flood, "Fast
splittable pseudorandom number generators", 2014), whose highest 16 bits count. -/
def pseudoRandom (seed : Int) (k : Nat) : Fraction :=
  let z : UInt64 := UInt64.ofInt seed + UInt64.ofNat (k + 1) * 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  .of (Fin.ofNat 0x10000 (z >>> 48).toNat)

/-- The square root of a number that is not negative: the number itself when it is rational, and else cut to 1/65536, which
is what a number in a charstring can hold (§3.2). -/
def root (a : Rat) : Rat :=
  let (n, d) := (a.num.toNat.sqrt, a.den.sqrt)
  if n * n = a.num.toNat ∧ d * d = a.den then mkRat n d
  else mkRat (Nat.sqrt (a.num.toNat * 0x100000000 / a.den)) 0x10000

/-! ## The interpreter -/

/-- What a charstring needs from outside. -/
structure Env where
  cff2 : Bool
  globalSubrs : Index
  localSubrs : Index
  /-- The numbers that `random` gives, one after the other. -/
  random : Nat → Fraction := pseudoRandom 0
  /-- CFF2: the scalar of each region that `vsindex` picks, for the instance that is drawn. -/
  scalars : Nat → Read (Array Rat) := fun _ => throw "a blend without variations"
  /-- How long a number can get, and how many bytes all masks can have. -/
  mostBits : Nat := mostBits
  mostMasks : Nat := 1000000

/-- The parts of a charstring, in their order (§3.1; CFF2, "CharString organization"): horizontal stems, vertical ones,
counters, masks, and the path, in which there can be more masks. -/
inductive Part where
  | horizontal | vertical | counters | masks | path
deriving DecidableEq, Inhabited

/-- The state of the interpreter. -/
structure State where
  /-- The argument stack, its bottom first. -/
  stack : Array Rat := #[]
  x : Rat
  y : Rat
  /-- The first operator that clears the stack can have one number more, the width (§4.1, Note 4). It has come. -/
  widthDone : Bool
  /-- The width, as the difference from `nominalWidthX`. -/
  width? : Option Rat := none
  part : Part := .horizontal
  stems : Nat := 0
  steps : Array Step := #[]
  transient : Array (Option Rat) := #[]
  /-- How many random numbers have been used. -/
  drawn : Nat := 0
  /-- CFF2: which list of regions `blend` uses, and whether the charstring can still pick another one. -/
  vsindex : Nat := 0
  canPick : Bool := true
  /-- The scalars of that list, once a `blend` has used them. -/
  scalars? : Option (Array Rat) := none
  /-- How many bytes the masks had so far. -/
  masks : Nat := 0
  /-- `endchar` has come. -/
  ended : Bool := false
  /-- What `endchar` had before it when it stands for two glyphs in one (Appendix C): `adx ady bchar achar`. -/
  accent? : Option (Rat × Rat × Nat × Nat) := none
deriving Inhabited

namespace State

/-! ### The stack -/

/-- The top of the stack, and the state without it. -/
def pop (s : State) : Read (Rat × State) :=
  match s.stack.back? with
  | some v => .ok (v, { s with stack := s.stack.pop })
  | none => throw "an operator without enough numbers"

/-- The integer on top of the stack. -/
def popInt (s : State) : Read (Int × State) := do
  let (v, s) ← s.pop
  if v.den ≠ 1 then throw "a number that has to be an integer"
  return (v.num, s)

/-- "All stack operations must observe the stack limit" (Appendix B; CFF2, "Stack-based CFF2 decoding"). -/
def push (env : Env) (s : State) (v : Rat) : Read State :=
  if s.stack.size ≥ (if env.cff2 then 513 else 48) then throw "too many numbers on the stack"
  else return { s with stack := s.stack.push (← bounded env.mostBits v) }

/-- The numbers of an operator that takes all of the stack, if it can have so many: `takes` says how many. The width
comes before those of the first such operator (§4.1, Note 4). -/
def take (env : Env) (s : State) (takes : Nat → Bool) : Read (Array Rat × State) := do
  let n := s.stack.size
  let rest := { s with stack := #[], widthDone := true }
  if takes n then return (← addable env.mostBits s.stack, rest)
  if !s.widthDone ∧ n > 0 ∧ takes (n - 1) then
    return (← addable env.mostBits (s.stack.extract 1 n), { rest with width? := s.stack[0]? })
  throw "an operator with a wrong number of numbers"

/-! ### The path -/

def add (s : State) (step : Step) : State := { s with steps := s.steps.push step }

/-- Begin a contour. -/
def move (s : State) (dx dy : Rat) : State :=
  let x := s.x + dx
  let y := s.y + dy
  { s with x, y, part := .path, steps := s.steps.push (.moveTo x y) }

/-- Draw a line by a vector. -/
def line (s : State) (dx dy : Rat) : State :=
  let x := s.x + dx
  let y := s.y + dy
  { s with x, y, steps := s.steps.push (.lineTo x y) }

/-- Draw a curve: each vector is from the point before it. -/
def curve (s : State) (dxa dya dxb dyb dxc dyc : Rat) : State :=
  let x1 := s.x + dxa
  let y1 := s.y + dya
  let x2 := x1 + dxb
  let y2 := y1 + dyb
  let x3 := x2 + dxc
  let y3 := y2 + dyc
  { s with x := x3, y := y3, steps := s.steps.push (.curveTo x1 y1 x2 y2 x3 y3) }

/-- "Every character path and subpath must begin with one of the moveto operators" (§4.1). -/
def takePath (env : Env) (s : State) (takes : Nat → Bool) : Read (Array Rat × State) := do
  if s.part ≠ .path then throw "a path that does not begin with a move"
  s.take env takes

/-- Lines from numbers of any count: pairs from `first` on. -/
def lines (s : State) (a : Array Rat) (first count : Nat) : State :=
  (List.range count).foldl (init := s) fun s k => s.line a[first + 2 * k]! a[first + 2 * k + 1]!

/-- Curves from groups of six numbers, from `first` on. -/
def curves (s : State) (a : Array Rat) (first count : Nat) : State :=
  (List.range count).foldl (init := s) fun s k =>
    let n (i : Nat) := a[first + 6 * k + i]!
    s.curve (n 0) (n 1) (n 2) (n 3) (n 4) (n 5)

/-! ### Hints -/

/-- Declare the stems of some pairs of numbers, each relative to the one before it (§4.3, hstem). -/
def declare (env : Env) (s : State) (isHorizontal : Bool) (a : Array Rat) : Read State := do
  let (steps, _) := (List.range (a.size / 2)).foldl (init := (s.steps, (0 : Rat))) fun (steps, edge) k =>
    let low := edge + a[2 * k]!
    let high := low + a[2 * k + 1]!
    (steps.push (if isHorizontal then .hstem low high else .vstem low high), high)
  let stems := s.stems + a.size / 2
  -- Appendix B; CFF2 has no such limit
  if stems > 96 ∧ !env.cff2 then throw "too many stems"
  return { s with stems, steps, part := if isHorizontal then .horizontal else .vertical }

end State

/-- `hstem`, `vstem` and the two for charstrings with masks. "All hints must be declared at the beginning" (§4.3). -/
def stems (env : Env) (s : State) (isHorizontal : Bool) : Read State := do
  unless s.part = .horizontal ∨ s.part = .vertical ∧ !isHorizontal do throw "a stem after what has to follow it"
  let (a, s) ← s.take env fun n => n ≥ 2 ∧ n % 2 = 0
  s.declare env isHorizontal a

/-- `hintmask` and `cntrmask`, before the bits. Numbers before the first of them are vertical stems whose operator was
left out: "If hstem and vstem hints are both declared at the beginning of a charstring", then "the vstem hint operator
need not be included" (§4.3, hintmask). Fonts leave it out without horizontal stems too, and the numbers can be nothing
else then. -/
def beginMask (env : Env) (s : State) (isHint : Bool) : Read State := do
  let (a, s) ← s.take env (· % 2 = 0)
  let s ← if a.isEmpty then pure s else
    if s.part = .horizontal ∨ s.part = .vertical then s.declare env false a
    else throw "numbers before a mask that are no stems"
  -- "cntrmask and/or hintmask must not occur if the charstring has no stem hints" (§3.1)
  if s.stems = 0 then throw "a mask without stems"
  if isHint then return if s.part = .path then s else { s with part := .masks }
  if s.part = .masks ∨ s.part = .path then throw "counters after a mask"
  return { s with part := .counters }

/-- The bits of a mask, one for each stem, the highest bit of the first byte first. "Unused bits in the mask, if any,
must be zero." -/
def readMask (b : Bytes) (offset stems : Nat) : Read (Array Bool) := do
  let bits ← (List.range ((stems + 7) / 8 * 8)).mapM fun k => return (← b.u8 (offset + k / 8)).testBit (7 - k % 8)
  if (bits.drop stems).any id then throw "a mask with a bit for no stem"
  return (bits.take stems).toArray

/-! ## Operators -/

/-- What an operator leads to. -/
inductive Next where
  /-- Go on, so many bytes after the operator's first one. -/
  | go (bytes : Nat) (s : State)
  /-- Run a subroutine, and then go on. -/
  | call (subr : Bytes) (bytes : Nat) (s : State)
  /-- Go back to the caller. -/
  | back (s : State)
  /-- The glyph is done. -/
  | done (s : State)

/-- What is added to the number of a subroutine (§4.7; #5176 §16). -/
def bias (count : Nat) : Int :=
  if count < 1240 then 107 else if count < 33900 then 1131 else 32768

/-- The subroutine that a number means. "Calling an undefined subr (gsubr) has undefined results." -/
def subroutine (env : Env) (subrs : Index) (n : Int) : Read Bytes := do
  -- Appendix B
  if subrs.count > 65536 ∧ !env.cff2 then throw "too many subroutines"
  let k := n + bias subrs.count
  if k < 0 then throw "no subroutine with this number"
  subrs.get k.toNat

/-- `vvcurveto`, `hhcurveto` (§4.1): curves that start and end along one axis, the first one perhaps not. -/
def alongCurves (s : State) (isHorizontal : Bool) (a : Array Rat) : State :=
  let first := a.size % 4
  (List.range (a.size / 4)).foldl (init := s) fun s k =>
    let n (i : Nat) := a[first + 4 * k + i]!
    let across := if k = 0 ∧ first = 1 then a[0]! else 0
    if isHorizontal then s.curve (n 0) across (n 1) (n 2) (n 3) 0 else s.curve across (n 0) (n 1) (n 2) 0 (n 3)

/-- `hvcurveto`, `vhcurveto` (§4.1): curves that start along one axis and end along the other, by turns. The last one can
end off the axis. -/
def turningCurves (s : State) (isHorizontal : Bool) (a : Array Rat) : State :=
  let count := a.size / 4
  (List.range count).foldl (init := s) fun s k =>
    let n (i : Nat) := a[4 * k + i]!
    let last := if k + 1 = count ∧ a.size % 4 = 1 then n 4 else 0
    if isHorizontal = (k % 2 = 0) then s.curve (n 0) 0 (n 1) (n 2) last (n 3) else s.curve 0 (n 0) (n 1) (n 2) (n 3) last

/-- `endchar` (§4.2). Four numbers before it stand for two glyphs in one (Appendix C). -/
def endchar (env : Env) (s : State) : Read State := do
  let (a, s) ← s.take env fun n => n = 0 ∨ n = 4
  if a.isEmpty then return { s with ended := true }
  unless [a[2]!, a[3]!].all fun code => code.den = 1 ∧ 0 ≤ code.num ∧ code.num < 256 do throw "no character with this code"
  return { s with ended := true, accent? := some (a[0]!, a[1]!, a[2]!.num.toNat, a[3]!.num.toNat) }

/-- The four operators for two curves that can be drawn as a line. -/
def flex (env : Env) (s : State) (operator : Nat) : Read State := do
  match operator with
  | 34 =>  -- hflex: dx1 dx2 dy2 dx3 dx4 dx5 dx6
    let (a, s) ← s.takePath env (· = 7)
    return ((s.add (.flex 50)).curve a[0]! 0 a[1]! a[2]! a[3]! 0).curve a[4]! 0 a[5]! (-a[2]!) a[6]! 0
  | 35 =>  -- flex: dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 dx5 dy5 dx6 dy6 fd
    let (a, s) ← s.takePath env (· = 13)
    return (s.add (.flex a[12]!)).curves a 0 2
  | 36 =>  -- hflex1: dx1 dy1 dx2 dy2 dx3 dx4 dx5 dy5 dx6
    let (a, s) ← s.takePath env (· = 9)
    let back := -(a[1]! + a[3]! + a[7]!)
    return ((s.add (.flex 50)).curve a[0]! a[1]! a[2]! a[3]! a[4]! 0).curve a[5]! 0 a[6]! a[7]! a[8]! back
  | _ =>  -- flex1: dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 dx5 dy5 d6
    let (a, s) ← s.takePath env (· = 11)
    let sum (first : Nat) : Rat := (List.range 5).foldl (fun sum k => sum + a[first + 2 * k]!) 0
    let (dx, dy) := (sum 0, sum 1)
    -- "If abs(dx) > abs(dy), then the last point's x-value is given by d6, and its y-value is equal to y."
    let (dx6, dy6) := if dx.abs > dy.abs then (a[10]!, -dy) else (-dx, a[10]!)
    return ((s.add (.flex 50)).curves a 0 1).curve a[6]! a[7]! a[8]! a[9]! dx6 dy6

/-- The operators of `CFF ` with two bytes that compute (§4.4 to §4.6), by the second one. -/
def compute (env : Env) (s : State) (operator : Nat) : Read State := do
  let truth (b : Bool) : Rat := if b then 1 else 0
  let one (f : Rat → Read Rat) : Read State := do let (a, s) ← s.pop; s.push env (← f a)
  let two (f : Rat → Rat → Read Rat) : Read State := do let (b, s) ← s.pop; let (a, s) ← s.pop; s.push env (← f a b)
  match operator with
  | 3 => two fun a b => return truth (a ≠ 0 ∧ b ≠ 0)  -- and
  | 4 => two fun a b => return truth (a ≠ 0 ∨ b ≠ 0)  -- or
  | 5 => one fun a => return truth (a = 0)  -- not
  | 9 => one fun a => return a.abs
  | 10 => two fun a b => return a + b
  | 11 => two fun a b => return a - b
  | 12 => two fun a b => if b = 0 then throw "a division by zero" else return a / b  -- "undefined if overflow occurs"
  | 14 => one fun a => return -a  -- neg
  | 15 => two fun a b => return truth (a = b)  -- eq
  | 18 => return (← s.pop).2  -- drop
  | 20 =>  -- put
    let (i, s) ← s.popInt; let (v, s) ← s.pop
    if i < 0 ∨ i ≥ 32 then throw "a place that is not in the transient array"
    let t := if s.transient.isEmpty then Array.replicate 32 none else s.transient
    return { s with transient := t.set! i.toNat (some v) }
  | 21 =>  -- get: "If get is executed prior to put for i …, the value returned is undefined"
    let (i, s) ← s.popInt
    let some (some v) := if i < 0 then none else s.transient[i.toNat]? | throw "get without put"
    s.push env v
  | 22 =>  -- ifelse: s1 s2 v1 v2
    let (v2, s) ← s.pop; let (v1, s) ← s.pop; let (s2, s) ← s.pop; let (s1, s) ← s.pop
    s.push env (if v1 ≤ v2 then s1 else s2)
  | 23 => do  -- random
    let s ← s.push env (env.random s.drawn).val
    return { s with drawn := s.drawn + 1 }
  | 24 => two fun a b => return a * b
  | 26 => one fun a =>  -- sqrt: "If num is negative, the result is undefined"
    if a < 0 then throw "the root of a negative number" else return root a
  | 27 => do let (a, _) ← s.pop; s.push env a  -- dup
  | 28 => do let (b, s) ← s.pop; let (a, s) ← s.pop; (← s.push env b).push env a  -- exch
  | 29 =>  -- index: "If i is negative, the top element is copied. If i is greater than X, the operation is undefined."
    let (i, s) ← s.popInt
    let i := i.toNat
    if i ≥ s.stack.size then throw "index beyond the bottom of the stack"
    s.push env s.stack[s.stack.size - 1 - i]!
  | 30 =>  -- roll: N J, "N must be a non-negative integer"
    let (j, s) ← s.popInt; let (n, s) ← s.popInt
    if n < 0 ∨ n.toNat > s.stack.size then throw "roll of more numbers than there are"
    let n := n.toNat
    let base := s.stack.size - n
    let part := s.stack.extract base s.stack.size
    -- an upward motion by J: what was at place k from the bottom goes to place k + J
    let turned := (Array.range n).map fun (k : Nat) => part[(((k : Int) - j) % n).toNat]!
    return { s with stack := s.stack.extract 0 base ++ turned }
  -- "The behavior of undefined operators is unspecified" (§3.3)
  | _ => throw "an operator that is not defined"

/-- `vsindex`, which "may be used only once in a CharString and must precede the first use of the blend operator". -/
def pickRegions (env : Env) (s : State) : Read State := do
  if !s.canPick then throw "vsindex after blend, or a second time"
  let (a, s) ← s.take env (· = 1)
  unless a[0]!.den = 1 ∧ a[0]! ≥ 0 do throw "a vsindex that is no natural number"
  return { s with vsindex := a[0]!.num.toNat, canPick := false }

/-- One operator or number, from an offset inside of the bytes. -/
def step (env : Env) (b : Bytes) (offset : Nat) (s : State) : Read Next := do
  let b0 ← b.u8 offset
  let number (v : Rat) (bytes : Nat) : Read Next := return .go bytes (← s.push env v)
  -- numbers (§3.2)
  if b0 ≥ 32 then
    if b0 ≤ 246 then number ((b0 : Int) - 139 : Int) 0
    else if b0 ≤ 250 then number (((b0 : Int) - 247) * 256 + (← b.u8 (offset + 1)) + 108 : Int) 1
    else if b0 ≤ 254 then number (-((b0 : Int) - 251) * 256 - (← b.u8 (offset + 1)) - 108 : Int) 1
    else number (mkRat (← b.i32 (offset + 1)) 0x10000) 4
  else match b0 with
  | 28 => number (← b.i16 (offset + 1)) 2
  | 1 | 18 => return .go 0 (← stems env s true)
  | 3 | 23 => return .go 0 (← stems env s false)
  | 19 | 20 =>
    let s ← beginMask env s (b0 = 19)
    let size := (s.stems + 7) / 8
    -- CFF2 has as many stems as there are numbers for them, so a mask can be as long
    if s.masks + size > env.mostMasks then .error (.limit "operators of a charstring")
    let mask ← readMask b (offset + 1) s.stems
    let s := { s with masks := s.masks + size }
    return .go size (s.add (if b0 = 19 then .hintmask mask else .cntrmask mask))
  -- the path (§4.1)
  | 21 => do let (a, s) ← s.take env (· = 2); return .go 0 (s.move a[0]! a[1]!)  -- rmoveto
  | 22 => do let (a, s) ← s.take env (· = 1); return .go 0 (s.move a[0]! 0)  -- hmoveto
  | 4 => do let (a, s) ← s.take env (· = 1); return .go 0 (s.move 0 a[0]!)  -- vmoveto
  | 5 => do  -- rlineto
    let (a, s) ← s.takePath env fun n => n ≥ 2 ∧ n % 2 = 0
    return .go 0 (s.lines a 0 (a.size / 2))
  | 6 | 7 => do  -- hlineto, vlineto
    let (a, s) ← s.takePath env (· ≥ 1)
    return .go 0 ((List.range a.size).foldl (init := s) fun s k =>
      if decide (b0 = 6) = (k % 2 = 0) then s.line a[k]! 0 else s.line 0 a[k]!)
  | 8 => do  -- rrcurveto
    let (a, s) ← s.takePath env fun n => n ≥ 6 ∧ n % 6 = 0
    return .go 0 (s.curves a 0 (a.size / 6))
  | 24 => do  -- rcurveline
    let (a, s) ← s.takePath env fun n => n ≥ 8 ∧ n % 6 = 2
    return .go 0 ((s.curves a 0 (a.size / 6)).lines a (a.size - 2) 1)
  | 25 => do  -- rlinecurve
    let (a, s) ← s.takePath env fun n => n ≥ 8 ∧ n % 2 = 0
    return .go 0 ((s.lines a 0 ((a.size - 6) / 2)).curves a (a.size - 6) 1)
  | 26 | 27 | 30 | 31 => do  -- vvcurveto, hhcurveto, vhcurveto, hvcurveto
    let (a, s) ← s.takePath env fun n => n ≥ 4 ∧ n % 4 ≤ 1
    let isHorizontal := b0 = 27 ∨ b0 = 31
    return .go 0 (if b0 ≤ 27 then alongCurves s isHorizontal a else turningCurves s isHorizontal a)
  -- subroutines (§4.7)
  | 10 => do let (n, s) ← s.popInt; return .call (← subroutine env env.localSubrs n) 0 s
  | 29 => do let (n, s) ← s.popInt; return .call (← subroutine env env.globalSubrs n) 0 s
  | 12 =>
    let operator ← b.u8 (offset + 1)
    if 34 ≤ operator ∧ operator ≤ 37 then return .go 1 (← flex env s operator)
    -- "if an unrecognized operator is encountered while decoding, it is ignored and the stack is cleared"
    else if env.cff2 then return .go 1 { s with stack := #[] }
    -- `dotsection` "has always been treated as a no-op" (Appendix C)
    else if operator = 0 then do let (_, s) ← s.take env (· = 0); return .go 1 s
    else return .go 1 (← compute env s operator)
  | _ =>
    if env.cff2 then match b0 with
      | 15 => return .go 0 (← pickRegions env s)
      | 16 =>
        -- no other list can be picked after the first `blend`, so its scalars stay the same
        let scalars ← match s.scalars? with
          | some scalars => pure scalars
          | none => env.scalars s.vsindex
        let stack ← (← blend scalars s.stack).mapM (bounded env.mostBits)
        return .go 0 { s with stack, canPick := false, scalars? := some scalars }
      | _ => return .go 0 { s with stack := #[] }
    else match b0 with
      | 11 => return .back s
      | 14 => return .done (← endchar env s)
      | _ => throw "an operator that is not defined"

/-- Run the bytes from an offset on, for at most `fuel` operators. `callers` are the places that subroutines go back to,
the innermost first. In CFF2 the end of the bytes is the end of the charstring, or of the subroutine; in `CFF ` a
charstring "must end with an endchar operator", and a subroutine "with either an endchar or a return operator". -/
def run (env : Env) : (fuel : Nat) → (callers : List (Bytes × Nat)) → Bytes → (offset : Nat) → State → Read State
  | 0, _, _, _, _ => .error (.limit "operators of a charstring")
  | fuel + 1, callers, b, offset, s => do
    let next ← if offset < b.size then step env b offset s
      else if env.cff2 then pure (if callers.isEmpty then .done s else .back s)
      else throw "a charstring without an end"
    match next, callers with
    | .go bytes s, _ => do
      -- the point that is drawn from is a sum of all numbers before it
      let _ ← bounded env.mostBits s.x
      let _ ← bounded env.mostBits s.y
      run env fuel callers b (offset + 1 + bytes) s
    | .call subr bytes s, _ =>
      -- Appendix B; CFF2, "Subroutines"
      if callers.length ≥ 10 then throw "subroutines are nested too deep"
      run env fuel ((b, offset + 1 + bytes) :: callers) subr 0 s
    | .back s, (b, offset) :: callers => run env fuel callers b offset s
    | .back _, [] => throw "return outside of a subroutine"
    | .done s, _ => return s

/-- The steps of a glyph: its own, and for a glyph that stands for two in one, those of the accent and of the letter
below it. -/
structure GlyphSteps where
  /-- The width, as the difference from `nominalWidthX`; `none` is `defaultWidthX`. -/
  width? : Option Rat
  parts : Array (Array Step)
deriving Inhabited

/-- Run the charstring of a glyph for at most so many operators and numbers, and as many bytes of masks. `random?` are the numbers
that `random` gives; without them they come from the seed in the Private DICT of the glyph (#5176, Table 23, initialRandomSeed). -/
def glyphSteps (t : Table) (glyph : Nat) (mostOperators : Nat) (random? : Option (Nat → Fraction) := none)
    (mostBits : Nat := mostBits) : Read GlyphSteps := do
  -- "The CFF Top DICT must specify a CharstringType value of 2" (OpenType, "CFF")
  if !t.cff2 ∧ (← t.top.natural? 0x0C06).getD 2 ≠ 2 then throw "charstrings of a type other than 2"
  let scalars := (scalars t.variations? t.instance_ · mostBits)
  let run1 (glyph : Nat) (x y : Rat) (drawn : Nat) : Read State := do
    let f ← t.font glyph
    let seed ← match f.privateDict.get? 0x0C13 with
      | none => pure 0
      | some #[seed] => pure seed.floor
      | some _ => throw "an initialRandomSeed that is not one number"
    let env : Env := {
      cff2 := t.cff2, globalSubrs := t.globalSubrs, localSubrs := f.subrs, random := random?.getD (pseudoRandom seed), scalars
      mostBits, mostMasks := mostOperators }
    let b ← t.charStrings.get glyph
    if b.size > 65535 then throw "a charstring that is too long"
    run env mostOperators [] b 0 { x, y, drawn, vsindex := f.vsindex, widthDone := t.cff2 }
  let s ← run1 glyph 0 0 0
  match s.accent? with
  | none => return { width? := s.width?, parts := #[s.steps] }
  | some (adx, ady, bchar, achar) =>
    -- "The bchar and achar refer to glyph names in StandardEncoding" (Appendix C), and glyphs with CIDs have no names
    if t.isCid then throw "a glyph made of two in a font without names"
    let sids ← t.charset
    let named (code : Nat) : Read Nat := do
      let some glyph := if standardEncoding[code]! = 0 then none else sids.findIdx? (· = standardEncoding[code]!)
        | throw "a part of a glyph that is not in the font"
      return glyph
    let accent ← run1 (← named achar) adx ady s.drawn
    let base ← run1 (← named bchar) 0 0 accent.drawn
    -- "This construct may not be nested."
    if accent.accent?.isSome ∨ base.accent?.isSome then throw "a part of a glyph that has parts of its own"
    return { width? := s.width?, parts := #[s.steps, accent.steps, base.steps] }

/-! ## The exact outline -/

/-- What draws an outline: the points so far, where the contour that is drawn has its first one, and where it begins. -/
structure Pen where
  outline : Outline Rat := {}
  first : Nat := 0
  start : Rat × Rat := (0, 0)

namespace Pen

/-- End a contour. "If the current path is open when a moveto operator is encountered, the path is closed" (§4.1), with a
line, so a last point that is the first one is left out. A contour of one point draws nothing. -/
def close (p : Pen) : Pen :=
  let { outline := { points, ends }, first, start } := p
  let isBack := points.size > first + 1 ∧ (points.back?.any fun q => q.kind = .on ∧ (q.x, q.y) = start) = true
  let points := if isBack then points.pop else points
  if points.size ≤ first + 1 then
    { outline := { points := if points.size > first then points.pop else points, ends }, first, start }
  else
    let last := points.size - 1
    { outline := { points, ends := ends.push last }, first := last + 1, start }

/-- Add points to the contour, which has its first one before them. -/
def add (p : Pen) (points : List (OutlinePoint Rat)) : Pen :=
  let o := p.outline
  let before := if o.points.size = p.first then o.points.push ⟨p.start.1, p.start.2, .on⟩ else o.points
  { p with outline := { o with points := points.foldl (·.push ·) before } }

end Pen

/-- Whether two curves are drawn as a line, on a device that takes charstrings to pixels by `device`: "when the flex depth is
less than fd/100 device pixels". The depth is how far the point where they join is from the last one, up or down when the
curves are more horizontal than vertical, and across when not. Which one they are says how far the last control point is from
where they start (§4.1, flex and flex1 with Figure 3). -/
def isShallow (device : FontMatrix) (fd : Rat) (first join control last : Rat × Rat) : Bool :=
  let isHorizontal := (control.1 - first.1).abs > (control.2 - first.2).abs
  let (x, y) := if isHorizontal then (0, join.2 - last.2) else (join.1 - last.1, 0)
  let (x, y) := (device.a * x + device.c * y, device.b * x + device.d * y)
  decide (0 < fd ∧ x * x + y * y < fd / 100 * (fd / 100))

/-- The outline that steps draw, with every contour closed. On a device a flex that is not deep is a line. -/
def outlineOf (device? : Option FontMatrix) (steps : Array Step) : Outline Rat := Id.run do
  let mut pen : Pen := {}
  let mut here : Rat × Rat := (0, 0)
  -- how many of the next steps have been drawn
  let mut drawn := 0
  for h : i in [0:steps.size] do
    if drawn > 0 then drawn := drawn - 1; continue
    match steps[i] with
    | .moveTo x y =>
      pen := { pen.close with start := (x, y) }
      here := (x, y)
    | .lineTo x y =>
      pen := pen.add [⟨x, y, .on⟩]
      here := (x, y)
    | .curveTo x1 y1 x2 y2 x3 y3 =>
      pen := pen.add [⟨x1, y1, .cubic⟩, ⟨x2, y2, .cubic⟩, ⟨x3, y3, .on⟩]
      here := (x3, y3)
    | .flex fd =>
      if let (some device, some (.curveTo _ _ _ _ jx jy), some (.curveTo _ _ cx cy x y)) :=
          (device?, steps[i + 1]?, steps[i + 2]?) then
        if isShallow device fd here (jx, jy) (cx, cy) (x, y) then
          pen := pen.add [⟨x, y, .on⟩]
          here := (x, y)
          drawn := 2
    | _ => pure ()
  return pen.close.outline

/-- The exact outline of a glyph in units of the font, `unitsPerEm` to an em. `size?` are the pixels of an em, across and
up, for what depends on them. -/
def exactOutline (t : Table) (unitsPerEm glyph mostOperators : Nat) (size? : Option (Rat × Rat) := none)
    (random? : Option (Nat → Fraction) := none) (mostBits : Nat := mostBits) : Read (Outline Rat) := do
  -- a path is filled when PaintType is 0, the default
  let isStroked (d : Dict) : Bool := (d.get? 0x0C05).any (· ≠ #[0])
  if !t.cff2 ∧ (isStroked t.top ∨ isStroked (← t.font glyph).dict) then
    unsupported "glyphs that are stroked and not filled (Adobe #5176, Table 9, PaintType)"
  let g ← glyphSteps t glyph mostOperators random? mostBits
  let matrix? ← t.matrix? unitsPerEm glyph
  let device? ← match size? with
    | none => pure none
    | some (width, height) =>
      if unitsPerEm = 0 then throw "a font without units"
      let toPixels : FontMatrix := ⟨width / unitsPerEm, 0, 0, height / unitsPerEm, 0, 0⟩
      pure (some (toPixels.after (matrix?.getD ⟨1, 0, 0, 1, 0, 0⟩)))
  let o := g.parts.foldl (fun o steps => o.append (outlineOf device? steps)) {}
  return match matrix? with
    | none => o
    | some m => o.map m.apply

end Fonts.Cff
